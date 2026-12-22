# Lean files

Lean 4.33.1, Mathlib v4.33.1 (commit 0df444a360eaa60ab8c11dca51a86af692955474). In any Lake project that depends on that Mathlib version:

```
lake env lean TheoremA.lean
```

Every file compiles without `sorry`, added axioms, `native_decide` or `set_option`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

| File | Content | Covers |
|---|---|---|
| `TheoremA.lean` | Theorem A for the posed chain: `theoremA_powerLaw` (0 < α < 1), `theoremA_alphaOne` (α = 1), `theoremA_finite` (explicit constants), `proposition1` (order from the gap), `chain_theoremA` and `chain_theoremA_littleO` (Proposition 2) | Theorem A, Propositions 1 and 2 and the explicit bound of `proof-chain.md`, not the numerical values, checks or remarks quoted there. In Theorem A and Proposition 1 the bulk gap (`SpectralGap`) and weak coupling are hypotheses; Proposition 2 assumes (G) and (O). **That the gap is uniform in L is not proved** |
| `L1_cone.lean` | Cone argument for products of 2×2 matrices | `proof-all-to-all.md`, Section 3(b) |
| `L2_closing.lean` | From e^{−h} = G + B to the ground-state energy | Section 6 |
| `L3_trace.lean` | \|Tr(RX)\| ≤ ‖R‖·Tr X for X ≥ 0 | Sections 7.2, 7.4 |
| `L4_energy.lean` | Inequalities of the energy bound | Section 5 |
| `L5_badblocks.lean` | Averaging and constants of Case 2, Σ sin²k = L/4 | Section 4 |
| `L6_slip.lean` | Hölder step, sum over paths, traces to energies | Sections 7.2, 7.5, 7.6 |
| `L7_fourier.lean` | Fourier decay in a strip and momentum sums | Section 3(c) |
| `L8_constants.lean` | Some numerical constants | Sections 3(a), 4 (case 1), 7.1 |

**Theorem B and Proposition C are not formalized.** The files L1–L8 check separate lemmas. The exact reduction, the path integral, the Brownian estimates, the differential equations of Section 4 and the assembly of the proof are not covered.
