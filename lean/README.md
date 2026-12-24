# Lean files

Lean 4.33.1, Mathlib v4.33.1 (commit 0df444a360eaa60ab8c11dca51a86af692955474). In any Lake project that depends on that Mathlib version:

```
lake env lean TheoremA.lean
lake env lean TheoremR.lean
```

Every file compiles without `sorry`, added axioms or `native_decide`. The only `set_option` is `linter.unusedSectionVars false` in `TheoremR.lean`, which hides a style warning. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

| File | Content | Covers |
|---|---|---|
| `TheoremA.lean` | Theorem A for the posed chain: `theoremA_powerLaw` (0 < α < 1), `theoremA_alphaOne` (α = 1), `theoremA_finite` (explicit constants), `proposition1` (order from the gap), `chain_theoremA` and `chain_theoremA_littleO` (Proposition 2) | Theorem A, Propositions 1 and 2 and the explicit bound of `proof-chain.md`, and "The other side" of `proof-ring.md` (`chord_upper_powerLaw`, `chord_upper_alphaOne`), not the numerical values, checks or remarks quoted there. In Theorem A and Proposition 1 the bulk gap (`SpectralGap`) and weak coupling are hypotheses; Proposition 2 assumes (G) and (O). **That the gap is uniform in L is not proved** |
| `TheoremR.lean` | Theorem R for the ring with chord distance: `theoremR_powerLaw` (0 < α < 1), `theoremR_alphaOne` (α = 1), `theoremR_finite` and `theoremR_trace` (any profile with (K), explicit constants), `chord_psd` ((K) for the chord distance), `exists_sector_states` (E_+ and E_− exist) | Theorems 1 and 2 and the Corollary of `proof-ring.md`, not its remarks. The gap is a hypothesis: `level H 0 + g ≤ level H 2`. **That it is uniform in L is not proved.** The definitions are copied from `TheoremA.lean` |
| `L1_cone.lean` | Cone argument for products of 2×2 matrices | `proof-all-to-all.md`, Section 3(b) |
| `L2_closing.lean` | From e^{−h} = G + B to the ground-state energy | Section 6 |
| `L3_trace.lean` | \|Tr(RX)\| ≤ ‖R‖·Tr X for X ≥ 0 | One standard inequality used in Sections 7.2 and 7.4 |
| `L4_energy.lean` | Inequalities of the energy bound | Section 5 |
| `L5_badblocks.lean` | Averaging and constants of Case 2, Σ sin²k = L/4 | Section 4 |
| `L6_slip.lean` | Hölder step, sum over paths, traces to energies | Sections 7.2, 7.5, 7.6 |
| `L7_fourier.lean` | Fourier decay in a strip and momentum sums | Section 3(c) |
| `L8_constants.lean` | Some numerical constants | Only the arithmetic of some constants of Sections 3(a), 4 (case 1) and 7.1 |

**Theorem B, Proposition C and Theorem S (`proof-sharp.md`) are not formalized.** The files L1–L8 check separate lemmas. The exact reduction, the path integral, the Brownian estimates, the differential equations of Section 4 and the assembly of the proof are not covered.
