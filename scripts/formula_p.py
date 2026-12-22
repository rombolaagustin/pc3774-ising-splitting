# Column (P) of the README table: L sqrt(m/x) - v L/(8 m x) - ln K, with K = 32 sqrt(2/pi) Ec (Ej/2Ec)^(3/4), Ec = 4x/L, Ej = mL/2.
# m and v are outputs of dmrg_m_v.py (alpha lam L 60 0). For alpha = 0: x = lam L and m = v = 1.
from math import sqrt, log, pi
def P(L, x, m, v):
    Ec, Ej = 4*x/L, m*L/2
    return L*sqrt(m/x) - v*L/(8*m*x) - log(32*sqrt(2/pi)*Ec*(Ej/(2*Ec))**.75)
def F(L, al): return sum(min(r, L-r)**-al for r in range(1, L))
lam = .3
print(f'alpha=0 L=64 x={lam*64:.2f} (P)={P(64, lam*64, 1, 1):.2f}')
for al, L, m, v in ((.25, 48, .86944, 1.6485), (.25, 64, .86073, 1.7077), (.5, 32, .81517, 1.8314), (.5, 64, .78722, 1.9919), (1, 48, .72586, 2.0852)):
    x = lam*F(L, al); print(f'alpha={al} L={L} x={x:.2f} (P)={P(L, x, m, v):.2f}')
print('indirect test, alpha=1, x replaced by kappa')
q = {(16, 48): (.72586, 2.0852), (16, 64): (.71670, 2.1252), (64, 64): (.71670, 2.1252), (64, 128): (.70100, 2.1939)}
r = {k: P(k[1], k[0], *mv) for k, mv in q.items()}
for k in r: print(f'kappa={k[0]} L={k[1]} (P)={r[k]:.2f}')
print(f'slopes: kappa=16 {(r[16,64]-r[16,48])/16:.3f}  kappa=64 {(r[64,128]-r[64,64])/64:.3f}')
