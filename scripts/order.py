# Proposition 1 (order from the gap) on exact spectra. Full 2^L Hamiltonian in the X basis (V is diagonal), sectors S = +1, -1; no other symmetry is used.
# Usage: order.py SEED.   Tests Steps A to D, (G) and (O) for random convex profiles and random lambda; then Step D, case t_+ t_- = -1, in the model with +sum Z_j Z_{j+1}.
import numpy as np, scipy.sparse as sp, sys
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(int(sys.argv[1]))

def spectrum(L, f, lam, J=-1.):
    D = 1 << L; s = np.arange(D); x = 1 - 2*((s[:, None] >> np.arange(L)) & 1); V = np.zeros(D)
    for i in range(L):
        for j in range(i+1, L): V += 2*f[min(j-i, L-j+i)]*x[:, i]*x[:, j]
    H = sp.diags(lam*V).tocsr()
    for i in range(L): H = H + J*sp.csr_matrix((np.ones(D), (s, s ^ (1 << i) ^ (1 << ((i+1) % L)))), shape=(D, D))   # Z_i Z_{i+1} flips two spins
    par = x.prod(1); out = {}
    for S in (1, -1):
        q = np.where(par == S)[0]; w, u = eigsh(H[q][:, q], k=3, which='SA', tol=1e-11); o = np.argsort(w)
        p = np.zeros(D); p[q] = u[:, o[0]]; out[S] = (w[o], p)
    m = np.array([out[-1][1] @ out[1][1][s ^ (1 << a)] for a in range(L)])           # m_a = <psi_-, Z_a psi_+>
    zz = [out[S][1] @ out[S][1][s ^ 3] for S in (1, -1)]                             # <Z_0 Z_1>
    return s, V, out, m, zz

def case(L, f, lam):
    s, V, out, m, zz = spectrum(L, f, lam); b = 2*f[1] - f[2]
    gs = min(out[S][0][1] - out[S][0][0] for S in out)                               # smaller gap inside a sector
    lev = np.sort(np.r_[out[1][0], out[-1][0]]); g = lev[2] - lev[1]                 # bulk gap: third minus second eigenvalue of H
    v = [out[S][1]**2 @ V for S in (1, -1)]
    M2 = min(sum(out[S][1] @ out[S][1][s ^ (1 << a) ^ (1 << c)] for a in range(L) for c in range(L))/L**2 for S in (1, -1))
    r = [V.min()/L + b,                                    # Step A
         4*lam*b - abs(out[-1][0][0] - out[1][0][0]),      # Step B
         -2*lam*sum(v)/L - gs*np.mean(1 - m**2),           # Step C
         min(zz) - (1 - lam*b), 1e-9 - np.ptp(m**2)]       # Step D
    if 4*lam*b < g: r += [1e-9 - abs(lev[0] - min(out[S][0][0] for S in out)), 1e-9 - abs(lev[1] - max(out[S][0][0] for S in out)), gs - g + 1e-9]   # (G)
    weak = g > 1e-9 and lam*b*(4/g + .5) < 1; ex = M2 - (1 - 4*lam*b/g) if weak else 0.
    if weak: r += [ex, m.min()*m.max()]                    # (O), and all m_a of the same sign
    return r, weak, ex

def profile(n, t):
    if t % 2: f = np.r_[0, np.arange(1, n+1.)**-rng.uniform(.05, 1.3)]
    else:
        a = rng.exponential(size=n)*(rng.random(n) < .6); k = np.arange(1, n+1); c0 = rng.random()*.3
        f = np.r_[0, [c0 + sum(a*np.clip(k-d, 0, None)) for d in k]]; f /= max(f[1], 1e-9)
    d = np.diff(f[1:]); assert (d <= 1e-12).all() and (np.diff(d) >= -1e-12).all(); return f

sizes = {4: 60, 6: 50, 8: 30, 10: 12}; n = nw = bad = 0; failed = 0; low = worst = 9.
for L in sizes:
    for t in range(sizes[L]):
        f = profile(L//2, t); lam = 10**rng.uniform(-2, .5); r, weak, ex = case(L, f, lam); n += 1; nw += weak; low = min(low, min(r))
        if weak: worst = min(worst, ex)
        if min(r) < -1e-7: bad += 1; print('VIOLATION', L, lam, f, r)
print(f'cases {n}, weak coupling {nw}, violations {bad}, smallest margin {low:.1e}, smallest excess of the order over the bound {worst:.3f}')

failed += bad; n = bad = 0
for L in (4, 6, 8, 10):
    for t in range(10):
        f = profile(L//2, 1); s, V, out, m, zz = spectrum(L, f, 10**rng.uniform(-2, .3), J=1.)
        T = ((s << 1) | (s >> (L-1))) & ((1 << L) - 1); tt = np.prod([out[S][1] @ out[S][1][T] for S in (1, -1)])
        if tt > -.5: continue
        n += 1; e = max(abs(m - m[0]*(-1.)**np.arange(L)).max(), max(zz) - (1 - 2*m[0]**2))
        if e > 1e-7: bad += 1; print('VIOLATION (case -1)', L, f, e)
print(f'model with +sum ZZ: cases with t_+ t_- = -1: {n} of 40, violations of m_a = (-1)^a m_0 and <Z_0 Z_1> <= 1 - 2 m_0^2: {bad}')
sys.exit(1 if failed + bad or n == 0 else 0)
