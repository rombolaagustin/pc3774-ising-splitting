# Bulk gap (third minus second eigenvalue) of the posed chain and the weak-coupling condition lam*b*(4/g+1/2) < 1. Usage: gaps.py alpha
import numpy as np, sys
from scipy.sparse.linalg import LinearOperator, eigsh
def tr(L,al,lam):
    D=1<<L; s=np.arange(D); x=1-2*((s[:,None]>>np.arange(L))&1).astype(np.int8); V=np.zeros(D)
    for r in range(1,L//2+1):
        c=(x*np.roll(x,-r,1)).sum(1); V+=lam*(2 if r<L/2 else 1)*c*r**-al
    fl=[(1<<i)|(1<<((i+1)%L)) for i in range(L)]
    def mv(v):
        v=v.ravel(); w=V*v
        for m in fl: w=w-v[s^m]
        return w
    w=np.sort(eigsh(LinearOperator((D,D),matvec=mv,dtype=float),k=4,which='SA',tol=1e-9)[0]); return w
al=float(sys.argv[1])
for lam in (.1,.3):
    for L in (12,16,18):
        w=tr(L,al,lam); g=w[2]-w[1]; b=2-2**-al; print(f'alpha={al} lam={lam} L={L} gap={g:.3f} cond={lam*b*(4/g+.5):.3f}',flush=True)
