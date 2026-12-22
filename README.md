# PC-3774: partial results on the ground-state splitting of the power-law Ising chain

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-3774. Source: E. Granet and M. Levin, arXiv:2512.02809v2, Phys. Rev. B 113, 155118 (2026).

Submitted by Agustin Mariano Rombolá ([rombolaagustin](https://github.com/rombolaagustin)). Contact: the issues of this repository, or [@rombola_agustin](https://x.com/rombola_agustin) on X. The derivations, proofs, code and texts were produced with Claude Code (Claude Opus 5.6, with Claude Sonnet 5.6 agents for review, the derivation of Proposition 1 and most of the Lean files) under the author's direction.

**The problem is not solved here.** For the posed chain, neither −ln|δ| ~ C·L^((1+α)/2) nor the law at α = 1 is proved, and no lower bound on |δ| is given.

## Setup

On a ring of even length L, H = −Σ_j Z_jZ_{j+1} + λ Σ_{i≠j} f(d_ij) X_iX_j with λ > 0 and f(r) ~ r^(−α), where X_j, Y_j, Z_j are Pauli matrices and d_ij is the ring distance. S = ∏_j X_j commutes with H, E_± is the lowest energy in the sector S = ±1, and δ = E_− − E_+. The *bulk gap* is the distance from the second to the third eigenvalue of H.

The source also studies an **all-to-all variant**, Eq. (2.1), with interaction (κ/L)(Σ_j X_j)², κ = λL^(1−α)/4. It is not an instance of the problem: its coupling is λ/(4L^α) between every pair, independent of distance and dependent on L.

## What is proved

| | Model | Assumptions | Result for large even L | File |
|---|---|---|---|---|
| Theorem A | Posed chain, f(r) = r^(−α) | λ > 0, bulk gap at least g > 0 for all L, and weak coupling, λb(4/g + 1/2) < 1 with b = 2 − 2^(−α) | \|δ\| ≤ exp(−c·L^(α/2)) for 0 < α < 1; \|δ\| ≤ exp(−c·√(L/ln L)) at α = 1 | [proof-chain.md](proof-chain.md), [Lean 4](lean/TheoremA.lean) |
| Theorem B | All-to-all variant | λ > 0 only | \|δ\| ≤ exp(−c·L^((1+α)/2)/√λ) for 0 < α < 1 | [proof-all-to-all.md](proof-all-to-all.md) |
| Proposition C | All-to-all variant, 0 < α < 1 | Gap of the reduced Hamiltonian in the sector S = (−1)^(L/2) at least A·λ·L^(−α), A ≈ 4·10¹⁵ | (−1)^(L/2)δ > 0 and \|δ\| ≥ exp(−C'·L^((1+α)/2)/√λ) | [proof-all-to-all.md](proof-all-to-all.md) |

- **Theorem A.** The exponent α/2 is smaller than the conjectured (1+α)/2, so the bound is compatible with the conjecture and does not decide it. The gap is assumed, as in the problem statement, and is not proved. Ferromagnetic order is not assumed: Proposition 1 derives it from the gap and
  weak coupling. The profile r^(−α) is exact, not only asymptotic, and "weak coupling" is our explicit form of the regime in the statement; both are discussed in the proof. The whole proof is checked in Lean 4. The concentration argument in its second half is a known technique (see "Relation to known results" in [proof-chain.md](proof-chain.md)). With the
  explicit constants, λ = 0.1 and g = 3, the bound is below 1 from L ≈ 1.1·10¹⁰ at α = 0.5 and from L ≈ 1.3·10⁵ at α = 1.
- **Theorem B.** The path integral is that of the source, and the idea that a transition costs action in every mode is in its Appendix B as a heuristic argument. The theorem gives the exponent (1+α)/2 as an upper bound on |δ| only, for the variant, and with a very poor constant (c ≈ 10⁻⁹ against 2 in the instanton formula). The explicit bound is below 1 only for L ≳ 10²² at α = 0.5, λ = 0.3.
- **Proposition C.** The gap hypothesis is not proved. With the constants of the proof the statement applies only at astronomically large L (beyond 10⁶⁰ at α = 0.5, λ = 0.3).
- The method of Theorem B does not extend directly to the posed chain. There one path per spin is needed, as Section III of the source points out, and we expect the non-uniform modes to contribute to the action at order L. This is not proved.

## What is only derived (not rigorous)

Decouple only the uniform part of the interaction. Let F = Σ_{r=1}^{L−1} f(min(r, L−r)), x = λF, M = Σ_j X_j, and let H' = H − (x/L)·M². For x ≫ 1 the slip of the uniform angle (the rotation angle about X common to all spins) is fast and H' does not react, which gives

**−ln|δ| = L√(m/x) − vL/(8mx) − ln K + O(1) + O(L/x^(3/2))**  (P)

with m = ⟨B⟩/L, v = Var(B)/L in the ground state of H' (both depend on L), B = Σ_j(Z_jZ_{j+1} − Y_jY_{j+1}), and K = 32√(2/π)·E_c·(E_j/2E_c)^(3/4), E_c = 4x/L, E_j = mL/2. For f(r) = r^(−α) this predicts, with m now denoting its limit as L → ∞ (assumed to exist),

- 0 < α < 1: −ln|δ| ≃ C·L^((1+α)/2) with **C = √(m(1−α)/(2^α λ))**, the conjectured exponent;
- α = 1: **−ln|δ| ≃ L·√(m/(2λ ln L))**, a logarithmic correction to the exponential;
- the sign of δ alternates as (−1)^(L/2).

What is not new in (P):

- The leading term L√(m/x) and the prefactor K are the charge dispersion of the transmon: J. Koch et al., Phys. Rev. A 76, 042319 (2007), Eq. (2.5) with m = 0, for H = 4E_C(n − n_g)² − E_J cos φ (n is the charge, φ its conjugate phase, n_g the offset charge) at E_C = 4x/L, E_J = mL/2. What is derived here is the identification of these effective parameters
  for the chain and the correction −vL/(8mx).
- In the all-to-all case the leading term equals Eq. (2.55) of the source. The source notes the alternating sign (footnote 20) and expects exponential scaling at α = 1, possibly with logarithmic corrections (Section V).

The errors of (P) are not controlled. The O(1) term does not vanish in general: in the all-to-all model with κ = L the exact value minus (P) is 0.10, 0.01, −0.04, −0.07 at L = 36, 64, 100, 144 (`esc_large.py`), which extrapolates to about −1/4 if the next term is of order L/κ^(3/2). (P) also keeps only the uniform path. Processes local in space, such as pairs of domain walls, cost an action of order L; heuristically they are subleading for large L when
α ≤ 1, but at α = 1 only for very long chains.

### Numerical evidence for (P)

Posed chain, λ = 0.3, no fitted parameters. For α > 0, DMRG with warm starts up to χ = 256 (`dmrg_warm.py`, which agrees with exact diagonalization at L = 16); the last change, from χ = 192 to 256, is about 0.01 in −ln|δ|. At L = 64 this understates the error, because δ is much smaller than the truncation error of each energy and relies on its cancellation between the sectors. A second program with cold starts (`dmrg_kappa.py`) gives 13.69 at χ = 200 for α = 0.5, L = 64,
against 13.77 here, and 11.60 at χ = 140 for α = 0.25, L = 64, against 11.50. We therefore quote the L = 64 values for α > 0 with an uncertainty of about 0.1. Cold starts at χ = 64 to 128 are not reliable there: at α = 0.5 they scatter between 13.2 and 15.1.
At α = 0, `dmrg_kappa.py` at χ = 100.

| α | L | x | −ln\|δ\| measured | (P) | (P) − measured |
|---|---|---|---|---|---|
| 0 | 64 | 19.2 | 8.90 | 8.82 | −0.08 |
| 0.25 | 48 | 8.2 | 9.04 | 9.35 | 0.31 |
| 0.25 | 64 | 10.3 | 11.5 ± 0.1 | 11.88 | 0.4 |
| 0.5 | 32 | 3.9 | 7.22 | 7.83 | 0.61 |
| 0.5 | 64 | 5.9 | 13.8 ± 0.1 | 15.04 | 1.3 |
| 1 | 48 | 2.3 | 12.72 | 15.15 | 2.43 |

At α = 0 the whole interaction is uniform; there x = λL (this includes the diagonal terms of M², a constant shift) and m = v = 1.

**This table does not test the asymptotic law.** The differences grow with L at fixed α. This is compatible with the uncontrolled term O(L/x^(3/2)), which grows with L for α > 1/3, but it is not evidence for its size. At α = 0.5 and α = 1, x is too small for (P); at α = 1 and these sizes the local processes just mentioned are probably cheaper than the uniform one, which would explain why (P) overestimates. No chain that can be
simulated tests α = 1 directly: x = 10 at λ = 0.3 needs L ~ 10⁷. As an indirect test, H' was kept fixed at α = 1 and the strength of the uniform mode was set by hand to κ in place of x. At κ = 16 the measured slope between L = 48 and 64 is 0.165 per spin, against 0.174 from (P).
At κ = 64, between L = 64 and 128, it is 0.088 against 0.092. The L = 128 point is not converged in bond dimension (5.79 at χ = 60, 5.99 at χ = 100).

## Verification status

- The problem has a Lean checker for the 0 < α < 1 asymptotic of the posed chain, conditional on a uniform bulk gap. **It was not run: nothing here proves that statement.**
- Our own Lean files check Theorem A completely, with the bulk gap and weak coupling as hypotheses, and separate lemmas of Theorem B and Proposition C. Theorem B and Proposition C as a whole are not formalized. See [lean/README.md](lean/README.md).
- AI review: more than 30 agent tasks (Claude Sonnet 5.6) in several rounds: step-by-step review with their own calculations and code, attempts to refute the statements, reproduction of the numbers, literature search, wording, and the Lean files. They found errors in earlier versions, which were fixed; the main ones are in [log.md](log.md). In the last versions they reviewed, no error affecting
  Theorem A, Theorem B or Proposition C was found. The fixes they asked for (wording, symbols, numbers and check scripts) were applied afterwards. These reviewers are the same kind of system that wrote the proofs, so this is weaker than independent review.
- **No human expert has reviewed the proofs.**

## Reproduce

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
python certify.py                         # (*) numerical constants of both proofs, interval arithmetic
```

Theorem B and Proposition C.

```
python red.py                             # (*) exact reduction against the full chain
python lem.py; python reg.py; python irr.py   # (*) path lemmas
python mc.py 25                           # (*) e^{-h} = E[W]; the text also uses n = 50, 100, 200, 400
python esc.py 0.5 20                      # exact splittings of the all-to-all model (also 0.2 6 and 0.8 40; about two minutes each)
```

These are sanity checks. Several bounds of the proofs are far from sharp, so the scripts would not detect a moderate error in every constant; the constants are what `certify.py` covers.

Formula (P). Most DMRG runs take from a minute to about half an hour each; χ = 200 at L = 64 takes about an hour per sector.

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

## Sources

- E. Granet, M. Levin, *Effect of slowly decaying long-range interactions on topological qubits*, https://arxiv.org/abs/2512.02809
- T. Kuwahara, I. Arad, L. Amico, V. Vedral, *Local reversibility and entanglement structure of many-body ground states*, https://arxiv.org/abs/1502.05330 (concentration in gapped ground states)
- H. Tasaki, *Long-range order, "tower" of states, and symmetry breaking in lattice quantum systems*, https://arxiv.org/abs/1807.05847 (trial states of Horsch and von der Linden)
- J. Koch et al., *Charge insensitive qubit design derived from the Cooper pair box*, https://arxiv.org/abs/cond-mat/0703002 (charge dispersion)
- T. Koma, H. Tasaki, *Symmetry breaking and finite size effects in quantum many-body systems*, https://arxiv.org/abs/cond-mat/9708132 (gap and double commutator)
- T. Gneiting, *Strictly and non-strictly positive definite functions on spheres*, https://arxiv.org/abs/1111.7077 (Pólya's criterion on the circle)
- C. Yin, A. Lucas, *Robust symmetry breaking in gapless quantum magnets*, https://arxiv.org/abs/2603.13212 (layer-by-layer decay for bounded local strength)
- M. F. Lapa, M. Levin, *Stability of ground state degeneracy to long-range interactions*, https://arxiv.org/abs/2107.11396 (exponential bound for summable interactions; instability for λ < 0)
- M. F. Lapa, M. Levin, *Stability of topological superconducting qubits with number conservation*, https://arxiv.org/abs/2308.12995 (context only)

Prior work was searched on 22 December 2026 (arXiv, citation indexes, web, issues and accepted results of Physics Commons). No earlier submission for PC-3774 and no published proof of these statements was found. The search is not exhaustive.
