# DMRG on the ring, with f(d) = min(r,L-r)^-alpha exact (MPO compressed by SVD). X basis: X = 2Sz, Z = 2Sx. The sector is S = (-1)^(number of down spins).
# Usage: dmrg_kappa.py alpha lam L chi kappa [p].   H' + (kappa/L) M^2, where H' is the chain without its uniform mode; kappa = lam*F gives the posed chain.
# p = 0: S = +1, p = 1: S = -1; without p both sectors are run and delta = E(p=1) - E(p=0) is printed.
import numpy as np, sys, time, warnings, logging
warnings.filterwarnings('ignore'); logging.disable(logging.WARNING)
from tenpy.networks.site import SpinHalfSite
from tenpy.networks.mpo import MPO
from tenpy.networks.mps import MPS
from tenpy.models.model import MPOModel
from tenpy.models.lattice import Chain
from tenpy.algorithms import dmrg
al,lam,L,chi=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); t0=time.time(); kap=float(sys.argv[5])
site=SpinHalfSite(conserve='parity')
F=np.array([[0 if i==j else min(abs(i-j),L-abs(i-j))**-al for j in range(L)] for i in range(L)]); f0=F[0].sum(); F=F+(kap/lam-f0)/L*(1-np.eye(L)); f0=kap/lam
U=[None]*(L+1); 
for b in range(1,L):
    u,s,_=np.linalg.svd(F[:b,b:],full_matrices=False); r=max(1,(s>1e-13*s[0]).sum()); U[b]=u[:,:r]
# states: 0 = IdL, 1 = pending Z (neighbour), 2 = Z of site 0 (ring), 3.. = XX channels, last = IdR
dim=[1]+[4+U[b].shape[1] for b in range(1,L)]+[1]
grids=[]
for b in range(L):
    A=[[None]*(4+(U[b+1].shape[1] if b<L-1 else 0)) for _ in range(4+(U[b].shape[1] if b>0 else 0))]
    nl,nr=len(A),len(A[0]); A[0][0]=[('Id',1.)]; A[nl-1][nr-1]=[('Id',1.)]
    if b<L-1: A[0][1]=[('Sx',-4.)]
    if b>0: A[1][nr-1]=[('Sx',1.)]
    if b==0: A[0][2]=[('Sx',-4.)]
    elif b<L-1: A[2][2]=[('Id',1.)]
    else: A[2][nr-1]=[('Sx',1.)]
    if b<L-1:
        for t in range(U[b+1].shape[1]):
            A[0][3+t]=[('Sz',2*U[b+1][b,t])]
            if b>0:
                M=U[b].T@U[b+1][:b,t]
                for s in range(U[b].shape[1]): A[3+s][3+t]=[('Id',M[s])]
    if b>0:
        V=U[b].T@F[:b,b]
        for s in range(U[b].shape[1]): A[3+s][nr-1]=[('Sz',2*2*lam*V[s])]
    if b==0: A=[A[0]]; A[0][nr-1]=[('Id',0.)]
    if b==L-1:
        A=[[row[-1]] for row in A]
        if A[0][0] is None: A[0][0]=[('Id',0.)]
    grids.append(A)
H=MPO.from_grids([site]*L,grids,bc='finite',IdL=0,IdR=-1)
model=MPOModel(Chain(L,site,bc='open',bc_MPS='finite'),H)
E=[]
for p in ((int(sys.argv[6]),) if len(sys.argv)>6 else (0,1)):
    st=['up','down']*(L//2)
    nd=L//2
    if nd%2!=p: st[1]='up'
    psi=MPS.from_product_state([site]*L,st,bc='finite')
    r=dmrg.TwoSiteDMRGEngine(psi,model,dict(mixer=True,mixer_params=dict(amplitude=1e-3,decay=2.,disable_after=8),max_E_err=1e-10,max_S_err=1e-5,min_sweeps=10,max_sweeps=30,
        trunc_params=dict(chi_max=chi,svd_min=1e-9),lanczos_params=dict(N_max=30,P_tol=1e-14,E_tol=1e-15),combine=True))
    e,_=r.run(); E.append(e); st=r.sweep_stats
    print(f'kappa={kap:g} alpha={al} L={L} chi={chi} p={p} E={e:.9f} sweeps={len(st["E"])} last E={[round(float(q),8) for q in st["E"][-3:]]} trunc={float(st["max_trunc_err"][-1]):.1e} ({time.time()-t0:.0f}s)',flush=True)
if len(E)==2: print(f'delta={E[1]-E[0]:+.6e}  -ln|delta|={-np.log(abs(E[1]-E[0])):.4f}')
