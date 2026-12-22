# Proposition 2 on exact ground states of the posed chain. (a) Step 1: |q| <= bound, q = <h psi,(H-E) h psi>.  (b) Step 2: q >= g(|h psi|^2 - <psi,h psi>^2).
# (c) Step 4: the variational inequality for the odd trial state eta psi, and its bound.  Usage: prop2.py alpha lam L.   Exit status 1 if an inequality fails.
import numpy as np, sys
al,lam,L=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); N=1<<L; s=np.arange(N)
z=np.array([1-2*((s>>j)&1) for j in range(L)]); nd=(1-z).sum(0)//2; f=lambda r:min(r,L-r)**-al
D=-sum(z[j]*z[(j+1)%L] for j in range(L)).astype(float); ev=s[(nd%2==0)&(s<(N-1-s))]; n=len(ev)
idx=np.zeros(N,int); idx[ev]=np.arange(n); idx[N-1-ev]=np.arange(n); H={}
for S in (1,-1):
    A=np.diag(D[ev])
    for i in range(L):
        for j in range(i+1,L):
            t=ev^((1<<i)|(1<<j)); np.add.at(A,(idx[t],np.arange(n)),2*lam*f(j-i)*np.where(t<(N-1-t),1,S))
    H[S]=A
E={S:np.linalg.eigh(H[S]) for S in H}; g={S:E[S][0][1]-E[S][0][0] for S in H}; e0={S:E[S][0][0] for S in H}
d=e0[-1]-e0[1]; f0=2*sum(f(r) for r in range(1,L//2))+f(L//2); k0=nd[ev]; k=np.minimum(k0,L-k0); ra=rb=0; tr=[]
for S in (1,-1):
    p=E[S][1][:,0]
    for n0 in range(0,L//2,2):
        for l in (2,4,6):
            h=np.clip((k-n0)/l,0,1); u=h*p; q=u@(H[S]@u)-e0[S]*(u@u); zo=(k>=n0-1)&(k<=n0+l+1)
            ra=max(ra,abs(q)/(2*lam*f0*L/l**2*(p[zo]@p[zo]))); lo=g[S]*(u@u-(p@u)**2); rb=max(rb,lo/q if q>1e-14 else 0)
    for w in (2,3,4,L/2):
        eta=np.clip((L/2-k0)/w,-1,1); u=eta*p                      # odd in N -> L-N: moves to the other sector
        q=u@(H[-S]@u)-e0[S]*(u@u); zo=abs(L/2-k0)<=w+2; tr.append((S*d<=q/(u@u)+1e-12, q<=2*lam*f0*L/w**2*(p[zo]@p[zo])+1e-12))
    z2=(p**2)@((L-2*k0)**2)/L**2
# gap of each sector, states with odd N included, and order in both sectors
od=s[(nd%2==1)&(s<(N-1-s))]; io=np.zeros(N,int); io[od]=np.arange(len(od)); io[N-1-od]=np.arange(len(od))
gs=[]
for S in (1,-1):
    A=np.diag(D[od])
    for i in range(L):
        for j in range(i+1,L):
            t=od^((1<<i)|(1<<j)); np.add.at(A,(io[t],np.arange(len(od))),2*lam*f(j-i)*np.where(t<(N-1-t),1,S))
    gs.append(min(g[S],np.linalg.eigvalsh(A)[0]-e0[S]))
zz=[(E[S][1][:,0]**2)@((L-2*nd[ev])**2)/L**2 for S in (1,-1)]
ok=ra<=1+1e-9 and rb<=1+1e-9 and all(a and b for a,b in tr)
print(f'alpha={al} lam={lam} L={L} (a) max |q|/bound={ra:.3f}  (b) max ratio={rb:.3f}  (c) {all(a and b for a,b in tr)}  order <(sum Z)^2>/L^2={min(zz):.3f} to {max(zz):.3f}  sector gap={min(gs):.2f} to {max(gs):.2f}  {"OK" if ok else "VIOLATION"}')
sys.exit(0 if ok else 1)
