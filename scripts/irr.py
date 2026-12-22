# Section 7: (d) an irregular window costs I_k >= iota (larger eps', tau0, iota than in the proof); (e) one slip of duration h: size of A+ and sign of A-; (f) Berezin inequality.
# Exit status 1 if (d), the sign in (e) or (f) fails.
import numpy as np, sys
from lem import W,good,A,slip
from red import pseudo
rng=np.random.default_rng(5)
eps,tau=.02,.02; g=eps/4; iota=min(tau*g*g,(eps/24)**2); n=400; viol=0; nirr=0; fail=0; mn=9
for t in range(1500):
    typ=t%3; s=(np.arange(n)+.5)/n*2
    if typ==0: th=np.cumsum(rng.normal(size=n))*rng.uniform(.0005,.02)
    elif typ==1: d=rng.uniform(.01,1.5); th=np.pi/2*np.clip((s-rng.uniform(0,2))/d+.5,0,1)
    else: th=rng.uniform(.01,.8)*(s>rng.uniform(.1,1.9))
    x=th[:,None]-th[None,:]; d=np.abs((x+np.pi/4)%(np.pi/2)-np.pi/4); far=(d>eps).mean(0).min()*2
    if far>tau:
        nirr+=1; k=np.array([np.pi/6,1.,np.pi/2,2.3]); c=-np.log(np.linalg.norm(W(k.astype(complex),(th,th[-1]),2.0),2,axis=(1,2))); viol+=(c<iota).sum(); mn=min(mn,c.min())
fail+=int(viol)+(nirr==0); print(f'(d) irregular windows={nirr} violations={viol} smallest cost={mn:.2e} iota={iota:.1e}')
for L in (16,32):
  for h in (.1,.05,.025):
    gs=[good(400,1e-3) for _ in range(4)]; ap,am,_=A(L,gs); s=(np.arange(400)+.5)/400; psi=np.pi/2*np.clip((s-.5)/h+.5,0,1)
    g2=[(gs[0][0]+psi,gs[0][1]+np.pi/2)]+gs[1:]; bp,bm,_=A(L,g2)
    fail+=not((bp/ap).real>0 and (bm/am).real<0); print(f'(e) L={L} h={h}: A+ with slip/without={(bp/ap).real:.4f}  -ln/(L h)={-np.log((bp/ap).real)/(L*h):.3f}  A-={(bm/am).real:.4f}')
for L in (8,12,16,20):
  for kap in (1.,3.,8.):
    K=[k for k in 2*np.pi/L*np.arange(1,L//2) if abs(k-np.pi/2)>1e-9]; m=len(K); idx=np.arange(1<<m); bits=((idx[:,None]>>np.arange(m))&1)*2-1
    H=np.diag(2*m-2*bits@np.cos(K)+4*kap/L*bits.sum(1)**2.)
    for j in range(m): H[idx,idx^(1<<j)]-=2*np.sin(K[j])
    Eb=np.linalg.eigvalsh(H); Em=pseudo(L,kap,-1,1)[0]; ok=Em<=Eb[0]+4*kap/L+1e-9; fail+=not ok; print(f'(f) L={L} kappa={kap}: E-={Em:.4f} <= E_flat+4 kappa/L={Eb[0]+4*kap/L:.4f}  {ok}')
sys.exit(1 if fail else 0)
