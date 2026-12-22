#!/usr/bin/env python3
"""Certify the numerical inequalities of proof-all-to-all.md and proof-chain.md.

Arithmetic: exact rationals (fmpq, fmpz) and Arb ball arithmetic (python-flint).
A comparison between Arb balls is True only if it holds for every point of the
balls, so no floating-point rounding enters any PASS line.

A statement "for all x in a range" is reduced to finitely many certified
evaluations by the elementary lemma written in the comment above the check.
The script checks constants; it does not check the analytic steps that lead to
them (Duhamel, reflection principle, Hoelder, ...).

Requires: python-flint.
Usage:    python certify.py [--set NAME=VALUE ...]
          (--set replaces a constant of the text, to verify that a false one fails)
Exit status: 0 if every line is PASS, 1 otherwise.
"""
import sys
from fractions import Fraction
from math import comb
from flint import arb, fmpq, fmpz, fmpz_poly, ctx

ctx.prec = 256

# Constants exactly as they appear in the two texts.
TEXT = {
    # proof-all-to-all.md, Section 3
    "w": "0.1", "eps": "1e-3", "a_up": "1.053", "gron3": "0.02", "vmax": "2.15",
    "duh": "0.060", "cond": "1.382", "entry": "1/12", "cone_lo": "0.875",
    "cone_hi": "1.125", "cone_y": "0.125", "det": "14/144", "q22": "0.38",
    "sinh_sum": "11", "p1": "5.5", "t0_term": "2",
    # Section 4
    "case1_pref": "4", "b_pref": "5", "c0_den": "1024", "chord": "2.9",
    "inc": "0.23", "inc4": "0.057",
    # Sections 5 and 6 (a_den: mu = sqrt(kappa)/a_den)
    "a_den": "7", "u32": "32", "u128": "128", "e_log": "11.6", "e_const": "2.7",
    "E_up": "28", "weyl": "20", "L_lo": "1e22", "L_hi": "1.3e22",
    # Section 7
    "epsp": "1.5e-5", "tau0": "2e-4", "iota": "4e-15", "int71": "0.0071",
    "gron71": "0.016", "m1": "0.032", "m2": "0.0193", "m3": "0.0006",
    "L_modes": "36", "C_num": "65", "C_round": "1.6e16",
    # proof-chain.md
    "cheb": "2", "ell": "8", "cm_quad": "1/8", "cm_drift": "1/2",
}

RESULTS = []


def q(x):
    f = Fraction(x)
    return fmpq(f.numerator, f.denominator)


def A(x):
    return arb(x)


def show(x):
    return (A(x)).str(8, radius=False)


def check(tag, statement, ok, note=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(f"{'PASS ' if ok else 'FAIL'} [{tag}] {statement}" + (f"  | {note}" if note else ""))


def le(tag, statement, lhs, rhs, strict=False, extra=""):
    """Certify lhs <= rhs (or <) and report the margin rhs - lhs."""
    # Two fmpq arguments are compared exactly (needed where the text has equality).
    ok = (lhs < rhs) if strict else (lhs <= rhs)
    note = f"lhs={show(lhs)} rhs={show(rhs)} margin={A(rhs - lhs).str(3, radius=False)}"
    check(tag, statement, ok, note + (f"; {extra}" if extra else ""))


def section3(C):
    w, eps = C["w"], C["eps"]
    a = (1 + A(w).exp()) / 2
    e4 = A(-4).exp()
    le("3.01", "a = (1+e^w)/2 < a_up", a, A(C["a_up"]), strict=True)
    # Gronwall: sup||v|| <= 2a exp(2a * 8 eps cosh w) on a block of length 1.
    dA = 8 * A(eps) * A(w).cosh()
    le("3.02", "Gronwall exponent 2a*8*eps*cosh w <= gron3", 2 * a * dA, A(C["gron3"]))
    le("3.03", "2a*e^gron3 <= vmax  (bound on ||v|| used in ||W-v||)",
       2 * a * A(C["gron3"]).exp(), A(C["vmax"]))
    total = a * e4 + (2 * a) ** 2 * dA * A(C["gron3"]).exp() + A(2 * eps * C["vmax"])
    le("3.04", "a e^-4 + (2a)^2 8eps cosh w e^gron3 + 2eps*vmax < duh", total, A(C["duh"]), strict=True)
    # 2x2 idempotent of norm p: unit eigenvectors have condition p+sqrt(p^2-1), increasing in p<=a.
    le("3.05", "a + sqrt(a^2-1) < cond", a + (a * a - 1).sqrt(), A(C["cond"]), strict=True)
    le("3.06", "cond*duh < entry  (every |E_i| entry)", C["cond"] * C["duh"], C["entry"], strict=True)

    d, lo, hi, y = C["entry"], C["cone_lo"], C["cone_hi"], C["cone_y"]
    le("3.07", "cone: cone_lo <= 1 - d - d/2", lo, 1 - d - d / 2, extra="d=entry, exact")
    le("3.08", "cone: 1 + d + d/2 <= cone_hi", 1 + d + d / 2, hi, extra="exact")
    le("3.09", "cone: |y'|/|x| <= d + d/2 <= cone_y", d + d / 2, y, extra="exact")
    le("3.10", "cone is invariant: cone_y <= cone_lo/2", y, lo / 2)
    det1 = (1 + d) * d + d * d
    le("3.11", "|det(diag(1,0)+E)| <= (1+d)d + d^2 <= det", det1, C["det"], extra="exact")
    # Q21,Q12 <= |Q11|/2 give |Q22| <= |Q11| ((det/lo^2)^N + 1/4); ratio < 1 so N = 1 is the worst.
    ratio = C["det"] / lo ** 2
    check("3.12", "(det/cone_lo^2)^N + 1/4 <= q22 for all N>=1",
          ratio < 1 and ratio + fmpq(1, 4) <= C["q22"],
          f"worst (N=1) lhs={show(ratio + fmpq(1, 4))} rhs={show(C['q22'])}")
    # ln|t| <= ln(1+q22) + N ln hi ; -ln|t| <= -ln(1-q22) - N ln lo. Slopes < 1, so N = 1 suffices.
    up, dn = A(hi).log(), -A(lo).log()
    le("3.13", "ln|t| <= N : ln(1+q22) + ln cone_hi <= 1 and ln cone_hi < 1",
       A(1 + C["q22"]).log() + up, A(1), extra="slope<1: " + str(bool(up < 1)))
    check("3.13b", "slope of the upper bound in N is < 1", up < 1)
    le("3.14", "-ln|t| <= N : -ln(1-q22) - ln cone_lo <= 1", -A(1 - C["q22"]).log() + dn, A(1))
    check("3.14b", "slope of the lower bound in N is < 1", dn < 1)

    # e^x/sinh(nx) = 2 e^{-(n-1)x}/(1-e^{-2nx}) decreases in x, so sup over x>=1 is at x=1.
    # Tail n>=M: 1/sinh n <= 2e^-n/(1-e^-2M), summed over odd n: 2e^-M/((1-e^-2M)(1-e^-2)).
    M = 201
    s = sum((1 / A(n).sinh() for n in range(1, M, 2)), A(0))
    tail = 2 * A(-M).exp() / ((1 - A(-2 * M).exp()) * (1 - A(-2).exp()))
    bound = 4 * A(1).exp() * (s + tail)
    le("3.15", "4 e^x sum_{n odd>0} 1/sinh(nx) <= sinh_sum for all x>=1", bound, A(C["sinh_sum"]))
    le("3.16", "x = w*L >= 1 for every L >= 10", fmpq(1), w * 10)
    le("3.17", "half of sinh_sum gives the constant of Prop. 1: sinh_sum/2 <= p1",
       C["sinh_sum"] / 2, C["p1"])
    # f(y) = T*y + ln(1-y) is concave with f(0)=0, so f >= 0 on [0,e^-4] iff f(e^-4) >= 0.
    T = A(C["t0_term"])
    le("3.18", "-ln(1-e^{-4N}) <= t0_term*e^{-4N} for all N>=1", -(1 - e4).log(), T * e4)


def section4(C):
    eps, c0den, chord, inc = C["eps"], C["c0_den"], C["chord"], C["inc"]
    # kappa in ((m-1)^2, m^2] gives n=m <= 2(m-1) < 2 sqrt(kappa) for m>=2; kappa=1 gives n=1.
    check("4.01", "n = ceil(sqrt kappa) <= 2 sqrt kappa for all kappa>=1",
          all(m <= 2 * (m - 1) for m in range(2, 5001)),
          "n-2(m-1) = 2-m <= 0 for m>=2")
    # (eps/16)^2 L/(4 kappa h) = eps^2 L n/(1024 kappa) >= eps^2 L/(1024 sqrt kappa).
    le("4.02", "Case 1: c0 = eps^2/c0_den <= (eps/16)^2/4", eps ** 2 / c0den, (eps / 16) ** 2 / 4,
       extra="exact")
    le("4.03", "2n <= case1_pref*sqrt(kappa) (from n<=2 sqrt kappa)", fmpq(4), C["case1_pref"])
    le("4.04", "case1_pref*sqrt(kappa) + 1 <= b_pref*sqrt(kappa), kappa>=1", C["case1_pref"] + 1,
       C["b_pref"], extra="needs b_pref>=case1_pref")
    # |theta_s - theta_s'| in [3eps/4, 5eps/4] and sin is increasing on [3eps/2, 5eps/2].
    check("4.05", "sin(2 dtheta) is increasing on the range of dtheta (5eps/2 < pi/2)", A(5 * eps / 2) < arb.pi() / 2)
    le("4.06", "2 sin(3eps/2) >= chord*eps", A(chord * eps), 2 * A(3 * eps / 2).sin())
    # Route of the text: n<=2sqrt(kappa), x=kappa^{1/4}>=1: chord^2 x^2/(2x+4)^2 increases in x.
    le("4.07", "text route: chord^2/36 >= inc  (value at kappa=1)", inc, chord ** 2 / 36)
    # Sharp form with the ceiling: on ((m-1)^2, m^2] the infimum is chord^2 (m-1)/(sqrt(2m)+4)^2.
    # d/dm of (m-1)/(sqrt(2m)+4)^2 has the sign of 4 sqrt(2m)+2 > 0, so m=2 is the minimum.
    v1 = A(chord ** 2) / (A(2).sqrt() + 4) ** 2
    v2 = A(chord ** 2) / (A(4).sqrt() + 4) ** 2
    check("4.08", "chord^2 sqrt(kappa)/(sqrt(2 ceil(sqrt kappa))+4)^2 >= inc, all kappa>=1",
          v1 >= A(inc) and v2 >= A(inc),
          f"kappa=1: {show(v1)}; inf (kappa->1+): {show(v2)}; margin={A(v2 - A(inc)).str(3, radius=False)}")
    ok = all(A(chord ** 2) * (m - 1) / (A(2 * m).sqrt() + 4) ** 2 >= A(inc) for m in range(2, 5001))
    check("4.09", "same, redundant direct check of every block m = 2..5000", ok)
    le("4.10", "inc/4 >= inc4  (sum sin^2 k = L/4)", C["inc4"], inc / 4, extra="exact")
    le("4.11", "inc4*eps^2 >= c0", eps ** 2 / c0den, C["inc4"] * eps ** 2)
    c0 = eps ** 2 / c0den
    check("4.12", "c0 is 'about 1e-9' (Scope)", q("0.9e-9") < c0 < q("1.1e-9"), f"c0={show(c0)}")


def section5(C):
    ad = C["a_den"]
    M = fmpz_poly([0, 1])
    check("5.01", "(M+-2)^2 <= 2(M^2+4) : the difference is a square",
          2 * (M * M + 4) - (M + 2) ** 2 == (M - 2) ** 2 and 2 * (M * M + 4) - (M - 2) ** 2 == (M + 2) ** 2)
    check("5.02", "16*2 <= u32 and 16*8 <= u128", 32 <= C["u32"] and 128 <= C["u128"])
    # c_n = binom(2n,n)/4^n: (c_{n+1} sqrt(n+1))/(c_n sqrt n) = (2n+1)/sqrt(4n(n+1)) > 1, c_1 = 1/2.
    check("5.03", "binom(2n,n)/4^n >= 1/(2 sqrt n) for all n>=1 (induction step and base)",
          (2 * M + 1) ** 2 - 4 * M * (M + 1) == fmpz_poly([1]) and fmpq(2, 4) == fmpq(1, 2))
    # P(M=0) = 2 c_n >= 1/sqrt(n) = sqrt(2/L) with L = 2n.
    le("5.04", "P(M=0) >= L^(-1/2), all even L>=2 (reduces to 1 <= sqrt 2)", A(1), A(2).sqrt())
    # P(|M|=2) = 4 c_n n/(n+1) >= 2 sqrt(n)/(n+1) >= 1/sqrt(2n)  iff  (2 sqrt2 - 1) n >= 1.
    le("5.05", "P(|M|=2) >= L^(-1/2), all even L>=4 (reduces to (2sqrt2-1)*2 >= 1)",
       A(1), (2 * A(2).sqrt() - 1) * 2)
    ok = True
    for L in range(4, 2001, 2):
        c_mid, c_side = fmpz(comb(L, L // 2)), fmpz(comb(L, L // 2 - 1))
        four = fmpz(4) ** (L - 1)
        ok = ok and c_mid * c_mid * L >= four and (2 * c_side) * (2 * c_side) * L >= four
    check("5.06", "same two bounds, exact integers, every even L = 4..2000", ok)
    le("5.07", "1/2 ln L + 4/a_den <= ln L for all L>=4  (iff ln L >= 8/a_den)", A(8 / ad), A(4).log())
    k1 = C["u32"] / ad + ad
    k2 = C["u128"] / ad ** 2
    le("5.08", "u32/a_den + a_den <= e_log", k1, C["e_log"], extra="exact")
    le("5.09", "u128/a_den^2 <= e_const  (uses sqrt(kappa) <= L)", k2, C["e_const"], extra="exact")
    l4 = A(4).log()
    le("5.10", "e_log ln L + e_const <= E_up ln L for all L>=4",
       A(C["e_log"]) * l4 + A(C["e_const"]), A(C["E_up"]) * l4, extra="needs E_up>=e_log")
    check("5.11", "E_up >= e_log, so 5.10 extends from L=4 to all L>=4", C["E_up"] >= C["e_log"])
    # LHS = sqrt(kappa)[k1 ln L + k2 sqrt(kappa)/L] with sqrt(kappa)/L in (0,1].
    le("5.12", "32mu lnL + 128mu^2/L + (kappa/mu)lnL <= E_up sqrt(kappa) lnL (L>=4, 0<kappa<=L^2)",
       A(k1) * l4 + A(k2), A(C["E_up"]) * l4, extra="divided by sqrt(kappa); E_up>=k1 by 5.08,5.11")


def section6(C):
    # -ln(1-x) <= 2x on [0,1/4] (concavity, endpoint), and |ln(1+x)| <= -ln(1-x).
    le("6.01", "Weyl step: |ln(1+t)| <= 2x for |t| <= x = b e^E <= 1/4",
       -A(fmpq(3, 4)).log(), A(fmpq(1, 2)))
    le("6.02", "2b(e^{E+}+e^{E-}) <= 4 b e^{E_up..}: 4*b_pref <= weyl", 4 * C["b_pref"], C["weyl"],
       extra="exact")
    # alpha=1/2, lambda=0.3, kappa = k sqrt(L), k = lambda/4.
    k = q("0.3") / 4
    c0 = C["eps"] ** 2 / C["c0_den"]
    Lo, Hi = C["L_lo"], C["L_hi"]

    def f(L):   # minus the logarithm of the first term of the final bound of Section 6
        L = A(L)
        sk = (A(k) * L.sqrt()).sqrt()
        return A(c0) * L / sk - A(C["E_up"]) * sk * L.log() - (A(C["weyl"]) * sk).log()

    check("6.03", "first term of the Section 6 bound exceeds 1 at L = L_lo", f(Lo) < 0, f"f={show(f(Lo))}")
    # c0 sqrt(L) - E_up k ln L is convex in ln L, so negative on [e, L_lo] if negative at both ends.
    g = lambda L: A(c0) * L.sqrt() - A(C["E_up"] * k) * L.log()
    check("6.04", "... and for every e <= L <= L_lo (convexity in ln L)",
          g(A(1).exp()) < 0 and g(A(Lo)) < 0)
    total = (-f(Hi)).exp() + A(C["p1"]) * A(Hi) * (-A(Hi) / 10).exp()
    le("6.05", "whole Section 6 bound is < 1 at L = L_hi", total, A(1), strict=True)
    # f(L)/L^{1/4} increases for L>=L_lo: needs c0 sqrt(L) >= 2 E_up k and ln L >= 4, ln(weyl sqrt k)>=0.
    check("6.06", "... and stays < 1 for all L >= L_hi (monotonicity)",
          A(c0) * A(Lo).sqrt() > A(2 * C["E_up"] * k) and A(Lo).log() > 4
          and (A(C["weyl"]) * A(k).sqrt()).log() > 0,
          "threshold lies in (L_lo, L_hi): 'L >~ 1e22'")


def section7(C):
    w, ep, tau, iota, I = C["w"], C["epsp"], C["tau0"], C["iota"], C["int71"]
    a = (1 + A(w).exp()) / 2
    ch = A(w).cosh()
    check("7.01", "overlap of consecutive windows exceeds two exceptional sets: 2 tau0 < 1", 2 * tau < 1)
    # eps' at a good time + 3 steps of 2eps' between 4 windows + eps'.
    check("7.02", "eps' + 3*2eps' + eps' <= 8eps' (4 windows), sine bound valid: 8eps' < pi/4",
          ep + 3 * 2 * ep + ep <= 8 * ep and A(8 * ep) < arb.pi() / 4)
    # cuts s_j in [2j+1/2, 2j+3/2]; the last block ends at s_0+N, N = 2J + r with r in {0,1}.
    h = fmpq(1, 2)
    lens = [(2 - 1, 2 + 1)] + [((r + 2 * h), (r + 6 * h)) for r in (0, 1)]
    check("7.03", "all block lengths lie in [1,4]", all(lo >= 1 and hi <= 4 for lo, hi in lens))
    val = 8 * ch * A(8 * ep) * 4 + 4 * ch * A(4 * tau)
    le("7.04", "8cosh w*8eps'*4 + 4cosh w*4tau0 <= int71", val, A(I))
    le("7.05", "Gronwall exponent 2a*int71 <= gron71", 2 * a * A(I), A(C["gron71"]))
    t1 = (2 * a) ** 2 * A(I) * A(C["gron71"]).exp()
    le("7.06", "(2a)^2 int71 e^gron71 <= m1", t1, A(C["m1"]))
    le("7.07", "a e^-4 <= m2", a * A(-4).exp(), A(C["m2"]))
    le("7.08", "2a e^gron71 <= vmax", 2 * a * A(C["gron71"]).exp(), A(C["vmax"]))
    le("7.09", "2*8eps'*vmax <= m3", 2 * 8 * ep * C["vmax"], C["m3"], extra="exact")
    le("7.10", "m1 + m2 + m3 < duh", C["m1"] + C["m2"] + C["m3"], C["duh"], strict=True, extra="exact")
    # e^x - 1 - 2x is convex, zero at 0: non-positive on [0,1] iff non-positive at 1.
    le("7.11", "e^eta <= 1+2eta for eta in [0,1]", A(1).exp(), A(3))
    # N<=iota L^2/(64 kappa), kappa>=1, N>=L/8, L>=36; L^3 e^{-L/10} is maximal at L=30.
    eta = A(C["p1"] * iota / 64) * 27000 * A(-3).exp() + 2 * A(-18).exp()
    le("7.12", "eta <= 1 whenever N <= iota L^2/(64 kappa), kappa>=1, N>=L/8, L>=36", eta, A(1))
    le("7.13", "iota (pi/eps')^2 < tau0", A(iota) * (arb.pi() / A(ep)) ** 2, A(tau), strict=True)
    x = 2 * A(ep) / arb.pi() + 4 * A(2 * iota).sqrt()
    check("7.14", "x = 2eps'/pi + 4 sqrt(2 iota) < 1", x < 1, f"x={show(x)}")
    # dist(dtheta, (pi/2)Z) <= asin(x)/2 <= (pi/4) x because asin x <= (pi/2) x on [0,1].
    le("7.15", "(pi/4)(2eps'/pi + 4 sqrt(2 iota)) < eps'", arb.pi() / 4 * x, A(ep), strict=True)

    # sin k >= 1/2 iff k/pi in [1/6,5/6]. K+: odd integers in [L/6,5L/6]; K-: integers in [L/12,5L/12].
    # Each set has at least floor(L/3) >= (L-2)/3 elements, and (L-2)/3 >= L/4+1 iff L >= 20.
    Lm = C["L_modes"]
    check("7.16", "at least L/4+1 modes with sin k>=1/2 in K+ and K-, ALL even L>=L_modes (counting lemma)",
          Lm >= 20, "lemma valid from L=20")
    ok, fail = True, []
    for L in range(int(Lm.p // Lm.q), 6001):
        if L % 2:
            continue
        for name, idx, num in (("K+", range(1, L // 2 + 1), lambda j: 2 * j - 1),
                               ("K-", range(1, L // 2), lambda j: 2 * j)):
            good = [num(j) for j in idx if L <= 6 * num(j) <= 5 * L]   # k = num*pi/L
            flat = len(good) - sum(1 for m in good if 2 * m == L)     # without pi/2
            if not (4 * len(good) >= L + 4 and 4 * flat >= L):
                ok = False
                fail.append((L, name, len(good)))
    check("7.17", "same, exact enumeration L_modes..6000, also >= L/4 without pi/2", ok,
          "" if ok else f"first failures {fail[:3]}")
    le("7.18", "|t_{pi/2}| <= 1+e^{-4N} <= 2 for N>=1", 1 + A(-4).exp(), A(2))
    # N >= L/8, L>=260, kappa <= iota L/16  ==>  N = max(ceil(L/gap), ceil(L/8)) <= iota L^2/(64 kappa).
    cn = C["C_num"]
    check("7.19", "ceil(L/8) <= L/4 <= iota L^2/(64 kappa) if L>=8 and kappa <= iota L/16",
          fmpq(8, 8) + 1 <= fmpq(8, 4) and fmpq(16, 64) >= fmpq(1, 4))
    check("7.20", "L^2/(C kappa)+1 <= iota L^2/(64 kappa), C=C_num/iota, L>=260, kappa<=iota L/16",
          cn > 64 and 16 * 260 * (cn - 64) >= 64 * cn,
          "iota L^2/kappa >= 16*260 >= 64 C_num/(C_num-64)")
    Cval = cn / iota
    check("7.21", "C = C_num/iota is 'about C_round'", abs(Cval / C["C_round"] - 1) < fmpq(5, 100),
          f"C={show(Cval)}")
    check("7.22", "4 kappa N/L <= iota L/16 given N <= iota L^2/(64 kappa)", fmpq(4, 64) == fmpq(1, 16))
    # rho' = (pi/2)/h = pi sqrt(kappa); (L/4kappa) rho'^2 h = pi^2 L/(8 sqrt kappa);
    # drift (L/2kappa) rho' eps = (pi eps/2) L/sqrt(kappa).
    check("7.23", "Cameron-Martin exponent is at most (pi^2/8 + pi eps/2) L/sqrt(kappa)",
          fmpq(1, 4) * fmpq(1, 2) <= C["cm_quad"] and fmpq(1, 2) <= C["cm_drift"],
          f"coefficient={show(arb.pi() ** 2 * A(C['cm_quad']) + arb.pi() * A(C['cm_drift'] * C['eps']))}")
    # ||Q'||_1 <= (2+q22)|Q'_11| and |t - Q'_11| <= (2+q22) entry |Q'_11|; then |t' + t| <= ||Q'||_1 * 4 l'.
    s, d = 2 + C["q22"], C["entry"]
    le("7.24", "7.3: ||Q'||_1 <= 3 |t_k|, hence |t' + t| <= 12 l' |t|", s / (1 - s * d), fmpq(3), extra="exact")
    le("7.27", "7.4: pi^2/8 + pi eps/2 + 3 < 4.3 (hence below C_5 = 5)",
       arb.pi() ** 2 / 8 + arb.pi() * A(C["eps"]) / 2 + 3, A(q("4.3")), strict=True)
    check("7.25", "7.6: 2^{L/2} e^{-N gap} <= e^{-(1-ln2/2)L} with a positive rate", 1 - A(2).log() / 2 > 0)
    check("7.26", "7.2: -1/4 + 1/16 < -1/8 (room to absorb 2N e^{O(sqrt(kappa) ln L)})",
          fmpq(1, 4) - fmpq(1, 16) > fmpq(1, 8))


def theoremA(C):
    ch, ell = C["cheb"], C["ell"]
    le("A.01", "Chebyshev: Var/(cheb^2 lambda F L/g) <= 2/cheb^2 <= 1/2", 2 / ch ** 2, fmpq(1, 2), extra="exact")
    le("A.02", "4 lambda F L/(g l^2) <= 4/ell <= 1/2, l = ceil(sqrt(ell lambda F L/g))", 4 / ell,
       fmpq(1, 2), extra="exact")
    le("A.03", "Step 4: 2*(2 lambda F L/2^2) <= lambda F L", 2 * fmpq(2, 4), fmpq(1), extra="exact")


def main(argv):
    values = dict(TEXT)
    args = iter(argv)
    for arg in args:
        if arg == "--set":
            name, value = next(args).split("=", 1)
            if name not in values:
                sys.exit(f"unknown constant {name}")
            values[name] = value
            print(f"# MUTATED: {name} = {value} (text: {TEXT[name]})")
        else:
            sys.exit(__doc__)
    C = {k: q(v) for k, v in values.items()}
    for part in (section3, section4, section5, section6, section7, theoremA):
        part(C)
    bad = RESULTS.count(False)
    print(f"{len(RESULTS)} checks, {len(RESULTS) - bad} PASS, {bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
