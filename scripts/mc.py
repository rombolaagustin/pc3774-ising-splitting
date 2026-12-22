# e^{-h} = E[W] with variance 2 kappa/L, by Monte Carlo, for L = 6 and 8. Usage: mc.py n (time steps). The discretization error is of order 1/n.
# Exit status 1 if the difference exceeds 0.8/n plus five statistical errors. A wrong variance is detected only for large n (400).
import numpy as np, sys; NS=int(sys.argv[1])
from lem2 import Wbatch
from functools import reduce
rng=np.random.default_rng(3); fail=0
def dense(K,L,kap):
    m=len(K); n=1<<m; T=np.zeros(n); H=np.zeros((n,n))
    sx=np.array([[0,1],[1,0.]]); sz=np.diag([1.,-1]); I=np.eye(2)
    def op(o,j): return reduce(np.kron,[o if i==j else I for i in range(m)])
    Tz=sum(op(sz,j) for j in range(m))
    return sum(2*np.eye(n)-2*np.sin(k)*op(sx,j)-2*np.cos(k)*op(sz,j) for j,k in enumerate(K))+4*kap/L*Tz@Tz
import scipy.linalg as sl
for L,kap in ((6,2.),(8,3.)):
  for K in (np.pi/L*np.arange(1,L,2),2*np.pi/L*np.arange(1,L//2)):
    ex=sl.expm(-dense(K,L,kap)); acc=[]
    for b in range(20):
        B=4000; n=NS; inc=rng.normal(size=(B,n))*np.sqrt(2*kap/L/n); th=np.cumsum(inc,1); mid=th-inc/2
        Ms=[Wbatch(k,mid,th[:,-1]) for k in K]
        R=Ms[0]
        for M in Ms[1:]: R=np.einsum('bij,bkl->bikjl',R,M).reshape(B,R.shape[1]*2,-1)
        acc.append(R.mean(0))
    acc=np.array(acc); m=acc.mean(0); e=acc.std(0)/np.sqrt(20)
    ok=abs(m-ex).max()<=.8/n+5*abs(e).max(); fail+=not ok; print(f'n={n} L={L} modes={len(K)}: max|MC-exact|={abs(m-ex).max():.1e}  statistical error={abs(e).max():.1e}  ||e^-h||={np.linalg.norm(ex,2):.3f}  {"OK" if ok else "FAIL"}')
sys.exit(1 if fail else 0)
