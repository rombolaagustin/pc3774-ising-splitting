# Posed chain, exact diagonalization of both sectors, L = 6 to Lmax. X basis: XX is diagonal, ZZ flips two neighbours. Usage: ed.py alpha lam Lmax
# gap: inside the sector S = +1. m: <Z Z - Y Y> on a bond in the ground states of H itself. S_pred = L sqrt(m/x), the leading term only.
import numpy as np, sys, time
from scipy.sparse.linalg import LinearOperator, eigsh
al,lam,Lmax=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
def run(L):
    N=1<<L; s=np.arange(N,dtype=np.int64); par=np.zeros(N,int)
    for j in range(L): par^=(s>>j)&1
    f0=sum(min(r,L-r)**-al for r in range(1,L)); out={}
    for p in (0,1):
        st=s[par==p]; idx=np.empty(N,np.int32); idx[st]=np.arange(len(st))
        D=np.zeros(len(st)); sg=[1-2*((st>>j)&1).astype(np.int8) for j in range(L)]
        for i in range(L):
            for j in range(i+1,L): D+=2*lam*min(j-i,L-j+i)**-al*(sg[i]*sg[j])
        fl=[idx[st^((1<<j)|(1<<((j+1)%L)))] for j in range(L)]
        def mv(v):
            v=v.ravel(); w=D*v
            for a in fl: w-=v[a]
            return w
        E,V=eigsh(LinearOperator((len(st),)*2,matvec=mv,dtype=float),k=2,which='SA',tol=1e-14,ncv=40)
        o=np.argsort(E); v=V[:,o[0]]
        zz=np.dot(v,v[fl[0]]); yy=-np.dot(v*sg[0]*sg[1],v[fl[0]])   # Y1Y2 = -(X1X2)(Z1Z2)
        out[p]=(E[o[0]],E[o[1]]-E[o[0]],zz-yy)
    d=out[1][0]-out[0][0]; m=(out[0][2]+out[1][2])/2; S=L*np.sqrt(m/(lam*f0))
    return d,m,f0,S,out[0][1]
prev=None
for L in range(6,Lmax+1,2):
    t=time.time(); d,m,f0,S,g=run(L); y=-np.log(abs(d))
    sl='' if prev is None else f'slope={ (y-prev[0])/(S-prev[1]):.3f}'
    print(f'alpha={al} lam={lam} L={L:2d} delta={d:+.3e} gap={g:.2f} m={m:.3f} tau~{1/np.sqrt(lam*f0*m):.2f} -ln|d|={y:.3f} S_pred={S:.3f} {sl} ({time.time()-t:.0f}s)',flush=True); prev=(y,S)
