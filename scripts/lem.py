# Path lemmas of Sections 3 and 4 (eps = 1e-3, blocks of length 1, w = 0.1, as in the proof). Run as a script it exits with status 1 if a check fails.
import numpy as np, sys
rng=np.random.default_rng(1)
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex); I=np.eye(2)
def expm2(nz,ds,th):   # exp(-2 ds (1 - n_z(th).tau)), closed form because n.n = 1; nz: array of z
    # n(th).tau = e^{-2i th sz}(sin z sx+cos z sz)e^{2i th sz}
    ph=np.exp(-4j*th); s,c=np.sin(nz),np.cos(nz)
    nt=np.empty(nz.shape+(2,2),complex); nt[...,0,0]=c; nt[...,1,1]=-c; nt[...,0,1]=s*ph; nt[...,1,0]=s/ph
    return np.exp(-2*ds)*(np.cosh(2*ds)*I+np.sinh(2*ds)*nt)
def W(z,path,t0):      # path: th at the midpoints of the grid, initial angle 0; thf: final angle
    th,thf=path; ds=t0/len(th); v=np.broadcast_to(I,z.shape+(2,2)).astype(complex)
    for t in th: v=expm2(z,ds,t)@v
    R=np.diag([np.exp(2j*thf),np.exp(-2j*thf)]); return R@v
def good(n,eps):       # Brownian path rescaled to oscillation eps
    b=np.concatenate([[0],np.cumsum(rng.normal(size=n))]); b*=eps/(b.max()-b.min()); return b[:-1],b[-1]
def A(L,paths,t0=1.0):
    Kp=np.pi/L*np.arange(1,L,2); Km=2*np.pi/L*np.arange(1,L//2); r=[]
    for K in (Kp,Km,np.array([0.])):
        z=K.astype(complex); M=np.broadcast_to(I,z.shape+(2,2)).astype(complex)
        for p in paths: M=W(z,p,t0)@M
        r.append(np.prod(np.trace(M,axis1=1,axis2=2)))
    return r
n=400
def slip(d): # ramp of pi/2 and duration d in the middle of a block
    s=(np.arange(n)+.5)/n; x=np.clip((s-.5)/d+.5,0,1); return np.pi/2*x,np.pi/2
if __name__=='__main__':
    # (a) distance to the projector in the complex strip
    fail=0
    k=np.linspace(-np.pi,np.pi,41); worst=0
    for t in range(60):
        p=good(400,1e-3)
        for w in (-.1,0,.1):
            z=k+1j*w; M=W(z,p,1.0); s,c=np.sin(z),np.cos(z)
            P=np.empty(z.shape+(2,2),complex);P[:,0,0]=(1+c)/2;P[:,1,1]=(1-c)/2;P[:,0,1]=P[:,1,0]=s/2
            worst=max(worst,np.linalg.norm(M-P,2,axis=(1,2)).max())
    fail+=worst>.060; print(f'(a) max ||W(z)-P_z|| = {worst:.4f}, bound 0.060')
    # (b) A+ and A- for products of good blocks, and with one slip
    for eps in (1e-3,0.1):
      for L in (8,16,32,64):
        m=0;neg=0;im=0
        for t in range(20):
            ap,am,t0_=A(L,[good(200,eps) for _ in range(6)]); m=max(m,abs((ap/am/abs(t0_)).real-1)); neg+=(ap.real<=0)+(am.real<=0); im=max(im,abs(ap.imag/ap),abs(am.imag/am))
        fail+=(neg if eps<.01 else 0)+(m>1e-6); print(f'(b) eps={eps} L={L}: max|A+/(A-|t_0|)-1|={m:.2e}  non-positive={neg}  relative imaginary part={im:.1e}')
    for L in (16,18):
        ap,am,t=A(L,[good(200,1e-3),slip(.05),good(200,1e-3)]); pos,neg=(ap,am) if (L//2)%2==0 else (am,ap); fail+=not(neg.real<0<pos.real); print(f'(b) one slip, L={L}: A+={ap.real:.3e} A-={am.real:.3e} ratio={(ap/am).real:.6f}')
    # (c) norm bound of Section 4: ||W^(k)|| <= exp(-I), I >= chord^2/(sqrt(2/h)+4)^2
    bad=0;tight=0
    for t in range(400):
        kap=10**rng.uniform(0,3); nn=int(np.ceil(np.sqrt(kap))); h=1/nn; m=40; N=nn*m
        if nn<2: continue
        i1,i2=sorted(rng.choice(nn,2,replace=False)); e=rng.uniform(.01,.3)
        th=np.interp(np.arange(N)+.5,[0,(i1+1)*m,max(i2*m,(i1+1)*m+1e-9),N],[0,0,e,e]); kk=rng.uniform(.05,np.pi-.05,5)
        M=W(kk.astype(complex),(th,th[-1]),1.0); lhs=np.linalg.norm(M,2,axis=(1,2)); ch=2*np.sin(kk)*np.sin(2*e)
        cost=-np.log(lhs); lb=ch**2/(np.sqrt(2/h)+4)**2; bad+=(cost<lb).sum(); tight=max(tight,(lb/cost).max())
    fail+=int(bad); print(f'(c) violations of the norm bound: {bad}, largest bound/cost: {tight:.3f}')
    sys.exit(1 if fail else 0)
