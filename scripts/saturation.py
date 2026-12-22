# (1) Example of proof-chain.md, "The exponent alpha/2 is optimal for this method": H = g0(1-|up><up|-|dn><dn|) + a M^2, a = lam L^-alpha, with g0 chosen so that the gap is g.
# delta from the secular equations with 200 digits; the order is exact, in the symmetric subspace.
import mpmath as mp, numpy as np
from math import lgamma,log,pi,sqrt
mp.mp.dps=200
def run(L,al,lam,g):
    a=mp.mpf(lam)*mp.mpf(L)**(-mp.mpf(al)); lb=[mp.binomial(L,j)*mp.mpf(2)**(1-L) for j in range(L+1)]
    cls={+1:[(L-2*j,lb[j]) for j in range(0,L+1,2)],-1:[(L-2*j,lb[j]) for j in range(1,L+1,2)]}   # S=+: j even
    G=lambda s,w: mp.fsum(p/(w+a*M*M) for M,p in cls[s])
    g0=1/G(1,mp.mpf(g))                                          # g0 - E_+ = g
    w=mp.findroot(lambda w: G(-1,w)*g0-1,mp.mpf(g))              # g0 - E_- = w
    d=g-w                                                        # E_- - E_+
    # order <(sum Z)^2>/L^2 for S=+; sum Z is tridiagonal in the symmetric X basis
    v=np.array([float(mp.sqrt(lb[j]/2)/(mp.mpf(g)+a*(L-2*j)**2)) if j%2==0 else 0. for j in range(L+1)]); v/=np.linalg.norm(v)
    j=np.arange(L); c=np.sqrt((j+1.)*(L-j)); Zv=np.zeros(L+1); Zv[1:]+=c*v[:-1]; Zv[:-1]+=c*v[1:]
    seg=min(g, float(w)+0)                                       # the second level is >= g0 + min(a M^2)
    return float(g0),float(-mp.log(abs(d))),pi/2*sqrt(g*L**al/lam),(Zv@Zv)/L**2,seg
for al,lam in ((.5,.3),(.8,.3),(1,.3)):
    prev=None
    for L in (160,640,2560):
        g0,m,p,o,s=run(L,al,lam,2.); print(f'alpha={al} L={L:5d} g0={g0:7.3f} -ln|d|={m:8.3f} (pi/2)sqrt(gL^a/lam)={p:8.3f} diff={m-p:7.3f} diff/lnL={(m-p)/log(L):6.3f} order={o:.3f} gap>={s:.3f}',flush=True)
# (2) smallest L for which the explicit bound of theoremA_finite is < 1, with c0 = 1 - 4 lam b/g
def F(L,al):
    m=2000; s=sum(r**-al for r in range(1,m)); n=L/2
    return 2*(s+((n**(1-al)-(m-.5)**(1-al))/(1-al) if al<1 else log(n/(m-.5))))
def ln(L,al,lam,g,c0): f=F(L,al); return log(lam*f*L)-log(2)/20*sqrt(c0)*sqrt(g*L/(lam*f))
for al,lam,g in ((.5,.1,3.),(1,.1,3.)):
    b=2-2**-al; c0=1-4*lam*b/g; lo,hi=1e4,1e18
    for _ in range(200):
        m=sqrt(lo*hi); lo,hi=(m,hi) if ln(m,al,lam,g,c0)>0 else (lo,m)
    print(f'alpha={al} lam={lam} g={g}: weak coupling {lam*b*(4/g+.5):.3f} < 1, c0={c0:.3f}, explicit bound < 1 from L = {hi:.2e}, condition 1600 lam F <= c0 g L: {1600*lam*F(hi,al)<=c0*g*hi}')
