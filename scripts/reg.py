# Step 7.1: random regular paths with cyclic windows, and the counterexample with non-cyclic windows. Exit status 1 if a sign or the bound (7.1) fails.
# theta is piecewise constant: [(duration, angle)], theta_0 = 0, final angle given apart. Exact propagator on each piece.
import numpy as np, sys
rng=np.random.default_rng(7)
I=np.eye(2); X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]).astype(complex)
def logt(k,seg,fin):
    # returns (phase, ln|t|), rescaling along the way
    M=I.astype(complex); lg=0
    for d,th in seg:
        n=np.sin(k)*(np.cos(4*th)*X+SG*np.sin(4*th)*Y)+np.cos(k)*Z
        M=((I+n)/2+np.exp(-4*d)*(I-n)/2)@M
        s=np.abs(M).max(); M/=s; lg+=np.log(s)
    t=np.trace(np.diag(np.exp([2j*fin,-2j*fin]))@M)
    return t/abs(t) if abs(t)>0 else 0, lg+np.log(abs(t)+1e-300)
def A(L,seg,fin,sec):
    ks=[(2*j-1)*np.pi/L for j in range(1,L//2+1)] if sec>0 else [2*np.pi*j/L for j in range(1,L//2)]
    ph=1;lg=0
    for k in ks:
        p,l=logt(k,seg,fin); ph*=p; lg+=l
    return ph,lg
# sense of rotation e^{-2i th Z} n e^{2i th Z}: fixed by comparison with W_t built from the increments
def comp(k,seg,fin):
    n=np.sin(k)*X+np.cos(k)*Z; M=I.astype(complex); prev=0
    R=lambda a: np.diag(np.exp([2j*a,-2j*a]))
    for d,th in seg:
        M=((I+n)/2+np.exp(-4*d)*(I-n)/2)@R(th-prev)@M; prev=th
    return np.trace(R(fin-prev)@M)
seg=[(.3,.2),(.5,-.4),(.7,1.1)]
for SG in (1,-1):
    p,l=logt(.7,seg,.35)
    if abs(p*np.exp(l)-comp(.7,seg,.35))<1e-12: break
else: raise SystemExit('sense of rotation?')
fail=0
print('counterexample: theta jumps to pi/4 at t=0 and stays there (N=6)')
for L in (8,12,16):
    s=[(6.,np.pi/4)]; p,q=(np.exp(A(L,s,np.pi/4,k)[1]) for k in (1,-1)); fail+=not(p>1e-6 and q<1e-9*p); print(f'L={L} A+={p:.4g} |A-|={q:.1e}')
print('cyclic regular paths: plateaus at theta* + n pi/2 with drift, jumps with short excursions')
for L in (32,48,64):
    worst=0; bad=0; tot=0
    for _ in range(60):
        # All cyclic windows [m,m+2] are regular: total duration N, all excursions together last <= tau0 = 2e-4,
        # and the drift (up to 1.4e-5 when the cycle closes) stays within eps' = 1.5e-5 of theta* + (pi/2)Z.
        N=int(rng.integers(8,16)); seg=[];n=0;drift=0;t=0
        while t<N:
            d=min(rng.uniform(.3,2.5),N-t); t+=d; last=t>=N
            e=0 if last else min(2e-4/60*rng.random(),d/2)              # fewer than 60 pieces (shortest .3, N < 16)
            seg.append((d-e,n*np.pi/2+drift))
            if not last:
                seg.append((e,rng.uniform(-3,3)))                       # arbitrary excursion
                n+=int(rng.integers(-2,3)); drift=.7e-5*rng.uniform(-1,1)
        assert abs(sum(a for a,_ in seg)-N)<1e-9 and sum(a for a,_ in seg[1::2])<=2e-4
        j=int(rng.integers(-1,2)); n+=j; fin=n*np.pi/2+drift
        pp,lp=A(L,seg,fin,1); pm,lm=A(L,seg,fin,-1); tot+=1
        S=(pp,pm) if (L//2)%2==0 else (pm,pp)
        if abs(S[0]-1)>1e-6 or abs(S[1]-(-1)**n)>1e-6: bad+=1
        worst=max(worst,abs(lp-lm)/(5.5*L*N*np.exp(-L/10)+2*np.exp(-4*N)))
    fail+=bad+(worst>1); print(f'L={L} paths={tot} wrong signs={bad} max |ln A+/|A-||/bound={worst:.1e}')
sys.exit(1 if fail else 0)
