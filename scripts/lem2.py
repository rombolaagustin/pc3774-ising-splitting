# Batched propagator W for mc.py: k is the momentum, mid the angles at the midpoints, thf the final angle.
import numpy as np
def Wbatch(k,mid,thf,t0=1.0):
    B,n=mid.shape; ds=t0/n; v=np.broadcast_to(np.eye(2),(B,2,2)).astype(complex); s,c=np.sin(k),np.cos(k)
    ch,sh,e=np.cosh(2*ds),np.sinh(2*ds),np.exp(-2*ds)
    for j in range(n):
        ph=np.exp(-4j*mid[:,j]); nt=np.empty((B,2,2),complex); nt[:,0,0]=c;nt[:,1,1]=-c;nt[:,0,1]=s*ph;nt[:,1,0]=s/ph
        v=e*(ch*v+sh*(nt@v))
    R=np.zeros((B,2,2),complex); R[:,0,0]=np.exp(2j*thf); R[:,1,1]=np.exp(-2j*thf); return R@v
