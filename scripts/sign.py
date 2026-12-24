# Sign of delta in the all-to-all model for every even L, from the reduction of proof-all-to-all.md, Section 1.
# Usage: sign.py alpha lam [Lmax]     (default Lmax = 40, under a minute). Exits with status 1 if (-1)^(L/2) delta > 0 fails.
import numpy as np, sys
from scipy.sparse.linalg import LinearOperator, eigsh

def E0(L, kap, s):
    K = np.pi/L*np.arange(1, L, 2) if s == 1 else 2*np.pi/L*np.arange(1, L//2)
    n = len(K); N = 1 << n; st = np.arange(N)
    z = [1 - 2*((st >> i) & 1) for i in range(n)]
    diag = 2*n + 4*kap/L*sum(z).astype(float)**2 - sum(2*np.cos(k)*zz for k, zz in zip(K, z))
    def mv(v):
        v = v.ravel(); o = diag*v; w = v.reshape((2,)*n)
        for i, k in enumerate(K):
            o = o - 2*np.sin(k)*np.flip(w, axis=n-1-i).ravel()
        return o
    if n <= 9:
        return np.linalg.eigvalsh(np.array([mv(c) for c in np.eye(N)]))[0]
    return eigsh(LinearOperator((N, N), matvec=mv, dtype=float), k=1, which='SA', tol=1e-13, v0=np.ones(N))[0][0]

al, lam = float(sys.argv[1]), float(sys.argv[2]); Lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 40
bad = 0
for L in range(6, Lmax + 1, 2):
    kap = lam*L**(1 - al)/4; d = E0(L, kap, -1) - E0(L, kap, 1); ok = d*(-1)**(L//2) > 1e-12; bad += not ok
    print(f'alpha={al} lam={lam} L={L} delta={d:+.4e} -ln|d|={-np.log(abs(d)):.4f} {"ok" if ok else "FAIL"}', flush=True)
sys.exit(1 if bad else 0)
