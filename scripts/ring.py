"""Checks for proof-ring.md on small rings, by exact diagonalization in the X basis.

  python ring.py L [seed]      L = 4, 6 (seconds), 8 (about half a minute)

For the chord profile and the posed profile min(r, L-r)^(-alpha) it tests
  (2.1) as stated: random rotations and fields, different at each site, all cuts,
  (2.2) and the positivity it needs: random uniform rotations eta_k and fields h_k,
  (3c)  Psi(1)/Z >= (1-4T)^L at T = 1/20,
  (4.1) s <S>_N >= (1-4T)^(2L) exp(-pi^2 L/(8xT)) at T = 1/20,
and, for the chord profile at couplings large enough to have x >= 57,
  Theorems 1 and 2 as stated, with g = E_2 - E_0.
Exits with 1 if a test fails for the chord profile. The posed profile is only reported.
"""
import sys
import numpy as np
from scipy.linalg import eigh, expm


def setup(L, kind, alpha, lam):
    D = 2 ** L
    X = 1.0 - 2 * ((np.arange(D)[:, None] >> np.arange(L)) & 1)
    r = np.arange(1, L)
    f = (L / np.pi * np.sin(np.pi * r / L) if kind == "chord" else np.minimum(r, L - r) * 1.0) ** (-alpha)
    F = np.concatenate([[0.0], f])[(np.arange(L)[:, None] - np.arange(L)) % L]
    H = lam * np.diag(np.einsum("ai,ij,aj->a", X, F, X))
    for j in range(L):
        H[np.arange(D) ^ (1 << j) ^ (1 << ((j + 1) % L)), np.arange(D)] -= 1
    H -= np.linalg.eigvalsh(H)[0] * np.eye(D)
    K = [[f[i + k] for k in range(L // 2)] for i in range(L // 2)]
    return H, X.sum(1), 2 * lam * f[::2].sum(), np.linalg.eigvalsh(K)[0]


def heat(t, H):
    w, U = eigh(H)
    return (U * np.exp(-t * w)) @ U.T


def log_trace(ts, Hs, etas, M):
    """(ln|Tr prod exp(-t H) exp(i eta M)|, sign of its real part), rescaled at every step to avoid overflow."""
    A, logs = np.eye(len(M), dtype=complex), 0.0
    for t, H, eta in zip(ts, Hs, etas):
        w, U = eigh(H)
        A = (A @ ((U * np.exp(-t * (w - w[0]))) @ U.T)) * np.exp(1j * eta * M)
        c = abs(A).max()
        A, logs = A / c, logs - t * w[0] + np.log(c)
    tr = np.trace(A)
    return logs + np.log(max(abs(tr), 1e-300)), tr.real


def reflection(L, kind, alpha, lam, rng, trials):
    """(2.1) with data that change from site to site, for every cut. Returns (violations, tests)."""
    D, n = 2 ** L, L // 2
    X = 1.0 - 2 * ((np.arange(D)[:, None] >> np.arange(L)) & 1)
    r, sg = np.arange(1, L), (-1.0) ** np.arange(L)
    f = (L / np.pi * np.sin(np.pi * r / L) if kind == "chord" else np.minimum(r, L - r) * 1.0) ** (-alpha)
    F = np.concatenate([[-(sg[1:] * f).sum()], f])[(np.arange(L)[:, None] - np.arange(L)) % L]
    B = np.zeros((D, D))
    for j in range(L):
        B[np.arange(D) ^ (1 << j) ^ (1 << ((j + 1) % L)), np.arange(D)] += 1

    def gen(h, eta):
        return B - np.diag(lam * np.einsum("ai,ij,aj->a", X + h, F, X + h) + 1j * X @ eta)

    bad = tests = 0
    for _ in range(trials):
        T, T2 = rng.uniform(0.02, 0.8, 2)
        tail = expm(T2 * gen(np.zeros(L), np.zeros(L)))
        d = np.array([rng.uniform(-3, 3, L) * rng.choice([0.3, 1]), rng.normal(size=L) * rng.choice([0.1, 0.5]),
                      rng.uniform(-3, 3, L) * rng.choice([0.3, 1])])

        def Z(d):
            return np.sum(np.exp(1j * X @ d[0])[:, None] * expm(T * gen(sg * d[1], d[2])) * tail.T)
        z = abs(Z(d))
        for c in range(n):
            left = (c + np.arange(n)) % L
            right, two = (c - 1 - np.arange(n)) % L, []
            for a, b in ((left, right), (right, left)):
                e = d.copy()
                e[:, b] = d[:, a]
                two.append(Z(e).real)
            tests += 1
            bad += min(two) < -1e-9 * max(two) or z ** 2 > two[0] * two[1] * (1 + 1e-7)
    return bad, tests


def theorems(L):
    """Theorems 1 and 2 as stated, chord profile, strong coupling so that x >= 57 on a small ring."""
    n, bad, worst1, worst2 = 0, 0, np.inf, np.inf
    for alpha in (0.2, 0.5, 0.8, 1.0):
        for lam in (20.0, 60.0, 400.0):
            H, M, x, _ = setup(L, "chord", alpha, lam)
            if x < 57:
                continue
            s, S = (-1) ** (L // 2), np.where((L - M) / 2 % 2 == 0, 1, -1)
            w, U = np.linalg.eigh(H)
            y = 6.67 * L / np.sqrt(x)
            for N in (0.05, 0.3, 1.0, 10.0):
                e = np.exp(-N * (w - w[0]))
                r = s * (S @ (U ** 2 @ e)) / e.sum() / np.exp(-y)
                n, bad, worst1 = n + 1, bad + (r < 1), min(worst1, r)
            even, odd = (np.linalg.eigvalsh(H[np.ix_(S == q, S == q)])[0] for q in (1, -1))
            g = w[2] - w[0]
            r = s * (odd - even) * 2 * max(1, (L * np.log(2) + np.log(2) + y) / g) / np.exp(-y)
            n, bad, worst2 = n + 1, bad + (r < 1), min(worst2, r)
    print(f"L={L} chord, x >= 57: Theorems 1 and 2, violations {bad}/{n}; smallest ratio of the two sides {worst1:.2f} and {worst2:.0f}")
    return n > 0 and bad == 0


def main():
    L, rng = int(sys.argv[1]), np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    trials = {4: 60, 6: 30}.get(L, 6)
    failed = False
    for kind in ("chord", "posed"):
        for alpha in (0.2, 0.5, 1.0):
            for lam in (0.1, 1.0, 5.0):
                H, M, x, kmin = setup(L, kind, alpha, lam)
                E = np.linalg.eigvalsh(H)
                bad = 0
                for _ in range(trials):
                    m = rng.integers(1, 4)
                    t = rng.uniform(0.02, 2.0, m) * rng.choice([0.2, 1.0])
                    eta, h = rng.uniform(-np.pi / 2, np.pi / 2, m), rng.normal(size=m) * rng.choice([0.1, 1.0])
                    p, re = log_trace(t, [H] * m, eta, M)
                    q, _ = log_trace(t, [H + 2 * x * hk * np.diag(M) for hk in h], eta, M)
                    small = p - np.log(np.exp(-t.sum() * E).sum()) < -20      # Psi/Z at rounding level: skip
                    bad += not small and (re < 0 or q > p + x * L * (h * h * t).sum() + 1e-7)
                b21, n21 = reflection(L, kind, alpha, lam, rng, {4: 20, 6: 8}.get(L, 1))
                T, N = 0.05, 4.0
                Z, tail, ph = np.exp(-N * E).sum(), heat(N - T, H), np.exp(0.5j * np.pi * M)
                P1 = np.sum(ph[:, None] * expm(-T * H - 0.5j * np.pi * np.diag(M)) * tail.T).real / Z
                P0 = np.sum(ph * np.diag(heat(N, H))).real / Z
                rhs = -2 * L * np.log(1 - 4 * T) + np.pi ** 2 * L / (8 * x * T)
                ok = bad == 0 and b21 == 0 and P1 >= (1 - 4 * T) ** L and P0 > 0 and -np.log(P0) <= rhs + 1e-9
                failed |= kind == "chord" and not ok
                print(f"L={L} {kind} alpha={alpha} lambda={lam}: min eig K={kmin:+.3f}  violations of (2.1) {b21}/{n21}, (2.2) {bad}/{trials}"
                      f"  Psi(1)/Z={P1:.4f}  -ln(s<S>)={-np.log(P0):.4f} <= {rhs:.3f}  {'ok' if ok else 'FAIL'}", flush=True)
    failed |= not theorems(L)
    sys.exit(int(failed))


if __name__ == "__main__":
    main()
