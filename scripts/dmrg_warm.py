# Posed chain, one sector: DMRG with an exact MPO (no SVD compression) and warm starts in the bond dimension chi.
# Basis with X diagonal: X = sigma^z, Z = sigma^x; the sector is the parity of the number of down spins (p = 0: S = +1, p = 1: S = -1).
# Usage: dmrg_warm.py alpha lam L p [chi1,chi2,...]     delta = E(p=1) - E(p=0)
import numpy as np, sys, time, warnings, logging
warnings.filterwarnings('ignore'); logging.disable(logging.WARNING)
from tenpy.networks.site import SpinHalfSite
from tenpy.networks.mpo import MPO
from tenpy.networks.mps import MPS
from tenpy.models.model import MPOModel
from tenpy.models.lattice import Chain
from tenpy.algorithms import dmrg

def mpo(al, lam, L):
    J = np.zeros((L, L))
    for i in range(L):
        for j in range(i+1, L): J[i, j] = 2*lam*min(j-i, L-j+i)**(-al)
    site = SpinHalfSite(conserve='parity')
    def chans(b):
        if b == 0: return ['I']
        if b == L: return ['F']
        return ['I', 'zn', 'z0'] + ([('x', i) for i in range(b)] if b <= L//2 else [('y', j) for j in range(b, L)]) + ['F']
    grids = []
    for b in range(L):
        le, ri = chans(b), chans(b+1); W = [[None]*len(ri) for _ in le]
        def add(a, c, op, co):
            if a in le and c in ri:
                i, j = le.index(a), ri.index(c); W[i][j] = (W[i][j] or []) + [(op, co)]
        add('I', 'I', 'Id', 1.); add('F', 'F', 'Id', 1.)
        if b < L-1: add('I', 'zn', 'Sx', -2.)
        add('zn', 'F', 'Sx', 2.)
        if b == 0: add('I', 'z0', 'Sx', -2.)
        add('z0', 'z0', 'Id', 1.)
        if b == L-1: add('z0', 'F', 'Sx', 2.)
        if b+1 <= L//2:
            add('I', ('x', b), 'Sigmaz', 1.)
            for i in range(b): add(('x', i), ('x', i), 'Id', 1.); add(('x', i), 'F', 'Sigmaz', J[i, b])
        elif b <= L//2:
            for j in range(b+1, L):
                add('I', ('y', j), 'Sigmaz', J[b, j])
                for i in range(b): add(('x', i), ('y', j), 'Id', J[i, j])
            for i in range(b): add(('x', i), 'F', 'Sigmaz', J[i, b])
        else:
            for j in range(b+1, L): add(('y', j), ('y', j), 'Id', 1.); add('I', ('y', j), 'Sigmaz', J[b, j])
            add(('y', b), 'F', 'Sigmaz', 1.)
        for i in range(len(le)):
            if all(e is None for e in W[i]): W[i][-1] = [('Id', 0.)]
        for j in range(len(ri)):
            if all(W[i][j] is None for i in range(len(le))): W[0][j] = [('Id', 0.)]
        grids.append(W)
    return MPO.from_grids([site]*L, grids, bc='finite', IdL=0, IdR=-1), site

if __name__ == '__main__':
    al, lam, L, p = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    chis = [int(c) for c in (sys.argv[5] if len(sys.argv) > 5 else '64,128,192,256').split(',')]
    H, site = mpo(al, lam, L); model = MPOModel(Chain(L, site, bc='open', bc_MPS='finite'), H)
    st = ['up', 'down']*(L//2)
    if (L//2) % 2 != p: st[1] = 'up'
    psi = MPS.from_product_state([site]*L, st, bc='finite'); t = time.time()
    for k, chi in enumerate(chis):
        eng = dmrg.TwoSiteDMRGEngine(psi, model, dict(mixer=(k == 0), mixer_params=dict(amplitude=1e-4, decay=2., disable_after=6),
            max_E_err=1e-10, max_S_err=1e-6, min_sweeps=4 if k else 8, max_sweeps=10 if k else 14, N_sweeps_check=1,
            trunc_params=dict(chi_max=chi, svd_min=1e-11), lanczos_params=dict(N_max=10 if k else 20, P_tol=1e-13, E_tol=1e-13), combine=True))
        E, _ = eng.run()
        print(f'alpha={al} lam={lam} L={L} p={p} chi={chi} E={E:.10f} trunc={eng.sweep_stats["max_trunc_err"][-1]:.1e} sweeps={len(eng.sweep_stats["E"])} ({time.time()-t:.0f}s)', flush=True)
