# Section 1: lowest energies of the full chain (2^L) in each sector against h_+ (L/2 pseudo-spins) and h_- (L/2-1). Exit status 1 if they differ by more than 1e-8.
import numpy as np, sys, scipy.sparse as sp, scipy.sparse.linalg as sl
def full(L,kap):
    n=1<<L; idx=np.arange(n); bits=((idx[:,None]>>np.arange(L))&1)*2-1  # X basis
    M=bits.sum(1); S=bits.prod(1); H=sp.diags(kap/L*M.astype(float)**2+L).tocsr()
    for j in range(L):
        f=(1<<j)|(1<<((j+1)%L)); H=H-sp.csr_matrix((np.ones(n),(idx,idx^f)),shape=(n,n))
    out=[]
    for s in (1,-1):
        w=np.where(S==s)[0]; h=H[w][:,w]; v=sl.eigsh(h,k=2,which='SA')[0]; out.append(np.sort(v))
    return out
def pseudo(L,kap,s,k=2):
    K=np.pi/L*np.arange(1,L,2) if s==1 else 2*np.pi/L*np.arange(1,L//2)
    m=len(K); n=1<<m; idx=np.arange(n); bits=((idx[:,None]>>np.arange(m))&1)*2-1
    d=2*m-2*bits@np.cos(K)+4*kap/L*bits.sum(1).astype(float)**2
    sn=2*np.sin(K)
    def mv(v):
        v=v.ravel(); o=d*v
        for j in range(m): o-=sn[j]*v[idx^(1<<j)]
        return o
    A=sl.LinearOperator((n,n),matvec=mv,dtype=float)
    return np.sort(sl.eigsh(A,k=k,which='SA',tol=1e-13)[0])
if __name__=='__main__':
    fail=0
    for L in (6,8,10,12):
        for kap in (0.7,3.0):
            a,b=full(L,kap); p,m=pseudo(L,kap,1,1),pseudo(L,kap,-1,1)
            fail+=max(abs(a[0]-p[0]),abs(b[0]-m[0]))>1e-8; print(L,kap,'E+ %.10f %.10f  E- %.10f %.10f  delta %.3e'%(a[0],p[0],b[0],m[0],b[0]-a[0]))
    sys.exit(1 if fail else 0)
