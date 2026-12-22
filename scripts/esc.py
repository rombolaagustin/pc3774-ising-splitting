# Exact splitting of the all-to-all model from the reduction, and formula (P) with m = v = 1. Usage: esc.py alpha lam
import numpy as np, sys
from red import pseudo
al=float(sys.argv[1]); lam=float(sys.argv[2])
for L in range(12,41,4):
    kap=lam*L**(1-al)/4
    Ep,Em=pseudo(L,kap,1,2),pseudo(L,kap,-1,1); d=abs(Em[0]-Ep[0])
    S=L/np.sqrt(kap); Ec=4*kap/L; Ej=L/2; lnK=np.log(32*np.sqrt(2/np.pi)*Ec*(Ej/2/Ec)**.75)
    print(f'alpha={al} lam={lam} L={L} kappa={kap:.2f} -ln|d|={-np.log(d):.4f}  L/sqrt(k)={S:.3f}  formula={S-L/(8*kap)-lnK:.3f} gap={Ep[1]-Ep[0]:.3f} sign={np.sign(Em[0]-Ep[0]):.0f} E+={Ep[0]:.3f} 28sqrt(k)lnL={28*np.sqrt(kap)*np.log(L):.0f}',flush=True)
