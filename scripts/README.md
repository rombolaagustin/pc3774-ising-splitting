# Scripts

Python 3 with numpy and scipy. `certify.py` also needs python-flint, `saturation.py` needs mpmath, and `esc_large.py` and the `dmrg_*` scripts need physics-tenpy 1.1.1:

```
pip install numpy scipy mpmath python-flint physics-tenpy==1.1.1
cd scripts
```

Theorem A. The scripts marked (*) exit with status 1 if a check fails.

```
python order.py 1                         # (*) Proposition 1 on exact spectra, random profiles; the text uses seeds 1, 2, 3
python prop2.py 0.5 0.3 12                # (*) inequalities of Proposition 2 on exact ground states: alpha lambda L; the text lists five cases
python gaps.py 0.5                        # bulk gap and weak-coupling condition up to L = 18; the text uses α = 0.25, 0.5, 0.75, 1
python saturation.py                      # example (sketched in proof-chain.md) showing that α/2 is optimal for the method of Proposition 2; size thresholds
python certify.py                         # (*) numerical constants of proof-chain.md and proof-all-to-all.md, interval arithmetic
```

Theorem R (`proof-ring.md`).

```
python ring.py 6                          # (*) inequalities (2.1), (2.2), (3c), (4.1) and Theorems 1 and 2 for the chord profile, L = 4, 6 or 8; the inequalities are also reported for the posed profile
```

Theorem S (`proof-all-to-all.md` and `proof-sharp.md`).

```
python sign.py 0.5 20                     # (*) sign of δ for every even L from 6 to 40 (also 0.2 6, 0.8 40 and 0.5 1)
python red.py                             # (*) exact reduction against the full chain
python lem.py; python reg.py; python irr.py   # (*) path lemmas
python mc.py 25                           # (*) e^{-h} = E[W]; the text also uses n = 50, 100, 200, 400
python esc.py 0.5 20                      # exact splittings of the all-to-all model (also 0.2 6 and 0.8 40; about two minutes each)
```

These are sanity checks. Several bounds of the proofs are far from sharp, so the scripts would not detect a moderate error in every constant; the constants are what `certify.py` covers, except those of `proof-ring.md`, which Lean covers, and those of `proof-sharp.md`, which are not certified.

Formula (P) of `prediction.md`. Most DMRG runs take from a minute to about half an hour each; χ = 200 at L = 64 takes about an hour per sector.

```
python ed.py 0.5 0.3 16                   # exact diagonalization of the posed chain
python formula_p.py                       # column (P) and the predicted slopes, from the values of m and v
python dmrg_m_v.py 0.5 0.3 64 60 0        # m and v: alpha lambda L chi 0
python dmrg_warm.py 0.5 0.3 64 0          # lowest energy for S = +1 (last argument 1: S = -1), chi = 64 to 256; δ is the difference
python dmrg_kappa.py 0 0.3 64 100 18.9    # both sectors: alpha lambda L chi kappa, with kappa = λF for the posed chain
python dmrg_kappa.py 1 0.3 64 100 16      # indirect test at α = 1: kappa set by hand
python dmrg_kappa.py 1 0.3 128 100 64 0   # one sector only (last argument)
python esc_large.py 80 0,4,36 0,4,64 0,4,100 0,4,144   # O(1) term in the all-to-all model: chi, then alpha,lambda,L
```
