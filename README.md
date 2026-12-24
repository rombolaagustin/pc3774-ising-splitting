# PC-3774: partial results on the ground-state splitting of long-range Ising chains

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-3774. Source: E. Granet and M. Levin, arXiv:2512.02809v2, Phys. Rev. B 113, 155118 (2026).

On a ring of even length L, H = −Σ_j Z_jZ_{j+1} + λ Σ_{i≠j} f(d_ij) X_iX_j, with λ > 0, f(r) ~ r^(−α) and d_ij the ring distance. S = ∏_j X_j commutes with H, E_± is the lowest energy in the sector S = ±1, and δ = E_− − E_+. The problem asks whether −ln|δ| ~ C·L^((1+α)/2) for 0 < α < 1, and what the law is at α = 1.

**Neither question is answered here.** There are three theorems.

| | Model | Assumptions | Result, large even L | Proof |
|---|---|---|---|---|
| **A** | The posed chain, f(r) = r^(−α) | Bulk gap at least g > 0 for all L; weak coupling, λ(2 − 2^(−α))(4/g + 1/2) < 1 | \|δ\| ≤ exp(−c·L^(α/2)) for 0 < α < 1, and \|δ\| ≤ exp(−c·√(L/ln L)) at α = 1 | [proof-chain.md](proof-chain.md), checked in [Lean 4](lean/TheoremA.lean) |
| **R** | Ring with chord distance, f(r) = ((L/π) sin(πr/L))^(−α) | Third eigenvalue at least g > 0 above the lowest for all L, which a bulk gap implies | \|δ\| ≥ exp(−7·L^((1+α)/2)/√λ) for 0 < α < 1, \|δ\| ≥ exp(−7·L/√(λ ln L)) at α = 1, and (−1)^(L/2) δ > 0 | [proof-ring.md](proof-ring.md), checked in [Lean 4](lean/TheoremR.lean) |
| **S** | All-to-all variant of the source, interaction (λ/4L^α)(Σ_j X_j)² | None: every λ > 0, 0 < α < 1 | (−1)^(L/2) δ > 0 and −ln\|δ\| ≃ 2L^((1+α)/2)/√λ | [proof-sharp.md](proof-sharp.md), based on [proof-all-to-all.md](proof-all-to-all.md) |

- **Theorem A** is an upper bound with a smaller exponent than the conjectured one. The bulk gap is the third eigenvalue minus the second; it is assumed, as in the problem. The proof first derives ferromagnetic order from the gap and weak coupling, which we have not found in the literature; the second half is a known concentration technique.
- **Theorem R** is a lower bound with the conjectured exponent. At α = 1 it has the form L/√(ln L), the one given by the non-rigorous formula of prediction.md. It is for the chord distance, not for min(r, L−r): the proof uses reflection positivity, which fails in general for the posed profile. No upper limit on λ is needed, but the bound is informative only at weak coupling, where the two lowest levels lie in different sectors. The bound of Theorem A also holds for the chord distance, under its own hypotheses, so there both sides are available, with different exponents.
- **Theorem S** proves Eq. (2.55) of the source, which was obtained there with an instanton calculation. The variant is not an instance of the problem, because its coupling does not depend on distance and depends on L. The proof does not extend directly to the posed chain, where each spin needs its own path.
- None says anything at accessible sizes. The explicit bound of Theorem A is below 1 only from L ≈ 1.3·10⁵ (α = 1) or 1.1·10¹⁰ (α = 0.5), for λ = 0.1 and g = 3. Theorem R needs x = 2λΣ_{r odd} f(r) ≥ 57, which for λ = 0.1 means L of about 4·10⁴ at α = 0.5 and 10^123 at α = 1. Theorem S gives no explicit size.

[prediction.md](prediction.md) derives, without rigor, a formula for the posed chain, including the constant C and the law at α = 1, and compares it with DMRG at sizes that do not test the asymptotic law.

## Verification

- Theorems A and R are checked completely in Lean 4, with the gap as a hypothesis, and weak coupling in Theorem A. That the gap is uniform in L is not proved for any λ > 0. These are our own statements, not the registered checker of the problem, which this repository does not pass.
- Theorem S is not formalized. Each of its two halves was re-derived from scratch by three separate AI agents asked to find errors.
- **No human expert has reviewed the proofs.** The derivations, proofs, code and texts were produced with Claude Code (Claude Opus 5.6 and Claude Sonnet 5.6 agents) under the direction of the author. [log.md](log.md) has the history, including the errors found.

## Files

| Path | Content |
|---|---|
| `proof-chain.md`, `lean/TheoremA.lean` | Theorem A |
| `proof-ring.md`, `lean/TheoremR.lean` | Theorem R |
| `proof-sharp.md` | Theorem S |
| `proof-all-to-all.md` | Path integral and estimates used by Theorem S, and the weaker results of the first version |
| `prediction.md` | Non-rigorous formula for the posed chain and numerics |
| `scripts/` | Checks and numerics; commands in [scripts/README.md](scripts/README.md) |
| `lean/L1` to `L8` | Separate lemmas of `proof-all-to-all.md` |

The version submitted on 22 December 2026 is commit [abd2844](https://github.com/rombolaagustin/pc3774-ising-splitting/tree/abd2844c700d0fe23e625b6c22cb8fe85c2d3502).

## Author

Agustin Mariano Rombolá ([rombolaagustin](https://github.com/rombolaagustin)). Contact: the issues of this repository, or [@rombola_agustin](https://x.com/rombola_agustin) on X.

## Sources

- E. Granet, M. Levin, *Effect of slowly decaying long-range interactions on topological qubits*, https://arxiv.org/abs/2512.02809
- T. Kuwahara, I. Arad, L. Amico, V. Vedral, *Local reversibility and entanglement structure of many-body ground states*, https://arxiv.org/abs/1502.05330
- H. Tasaki, *Long-range order, "tower" of states, and symmetry breaking in lattice quantum systems*, https://arxiv.org/abs/1807.05847
- T. Koma, H. Tasaki, *Symmetry breaking and finite size effects in quantum many-body systems*, https://arxiv.org/abs/cond-mat/9708132
- M. Biskup, *Reflection positivity and phase transitions in lattice spin models*, https://arxiv.org/abs/math-ph/0610025
- T. Gneiting, *Strictly and non-strictly positive definite functions on spheres*, https://arxiv.org/abs/1111.7077
- C. Yin, A. Lucas, *Robust symmetry breaking in gapless quantum magnets*, https://arxiv.org/abs/2603.13212
- J. Koch et al., *Charge insensitive qubit design derived from the Cooper pair box*, https://arxiv.org/abs/cond-mat/0703002
- M. F. Lapa, M. Levin, *Stability of ground state degeneracy to long-range interactions*, https://arxiv.org/abs/2107.11396

Prior work was searched from 22 to 24 December 2026. No published proof of these statements was found. The search is not exhaustive.
