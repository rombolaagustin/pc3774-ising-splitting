# All-to-all model beyond the sizes of esc.py: DMRG on the reduced pseudo-spin Hamiltonians h_+ and h_- of Section 1.
# Prints -ln|delta|, formula (P) with m = v = 1, and their difference.
# Usage: esc_large.py chi alpha,lam,L [alpha,lam,L ...]
# Example (about 2 minutes): esc_large.py 80 0,4,36 0,4,64 0,4,100 0,4,144
import numpy as np, sys, time, warnings, logging
warnings.filterwarnings('ignore'); logging.disable(logging.WARNING)
from tenpy.networks.site import SpinHalfSite
from tenpy.networks.mpo import MPO
from tenpy.networks.mps import MPS
from tenpy.models.model import MPOModel
from tenpy.models.lattice import Chain
from tenpy.algorithms import dmrg
def E0(L,kap,s,chi):
    K=np.pi/L*np.arange(1,L,2) if s==1 else 2*np.pi/L*np.arange(1,L//2)
    n=len(K); g=4*kap/L; site=SpinHalfSite(conserve=None); grids=[]
    for k in K:
        ons=[('Id',2+g),('Sigmaz',-2*np.cos(k)),('Sigmax',-2*np.sin(k))]
        W=[[[('Id',1.)],[('Sigmaz',1.)],ons],[None,[('Id',1.)],[('Sigmaz',2*g)]],[None,None,[('Id',1.)]]]
        grids.append(W)
    grids[0]=[grids[0][0]]; grids[-1]=[[r[-1]] for r in grids[-1]]
    H=MPO.from_grids([site]*n,grids,bc='finite',IdL=0,IdR=-1)
    model=MPOModel(Chain(n,site,bc='open',bc_MPS='finite'),H)
    psi=MPS.from_product_state([site]*n,['up','down']*(n//2)+['up']*(n%2),bc='finite')
    e,_=dmrg.TwoSiteDMRGEngine(psi,model,dict(mixer=True,mixer_params=dict(amplitude=1e-3,decay=2.,disable_after=6),max_E_err=1e-12,max_S_err=1e-7,min_sweeps=8,max_sweeps=30,trunc_params=dict(chi_max=chi,svd_min=1e-10),lanczos_params=dict(N_max=30,P_tol=1e-14,E_tol=1e-14),combine=True)).run()
    return e,max(psi.chi)
def formula(L,kap):
    Ec=4*kap/L; return L/np.sqrt(kap)-L/(8*kap)-np.log(32*np.sqrt(2/np.pi)*Ec*(L/2/2/Ec)**.75)
chi=int(sys.argv[1])
for al,lam,L in [tuple(map(float,a.split(','))) for a in sys.argv[2:]]:
    L=int(L); kap=lam*L**(1-al)/4; t=time.time()
    ep,c1=E0(L,kap,1,chi); em,c2=E0(L,kap,-1,chi); y=-np.log(abs(em-ep))
    print(f'alpha={al} lam={lam} L={L} kappa={kap:.2f} chi={c1},{c2} E+={ep:.10f} exact={y:.4f} formula={formula(L,kap):.4f} exact-formula={y-formula(L,kap):+.4f} L/kappa^1.5={L/kap**1.5:.3f} ({time.time()-t:.0f}s)',flush=True)
