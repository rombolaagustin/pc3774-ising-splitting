# Work log

- 21 Dec 2026. Problem chosen. Uniform-mode argument gives Eq. (P). Exact diagonalization up to L = 20, then DMRG on the ring.
- 21–22 Dec. First version of Theorem A, with order as an extra assumption. An intermediate version claimed exp(−c√L); one step did not close and it was discarded.
- 21–22 Dec. Test at α = 1 with the uniform mode set by hand (κ = 16, 64). L = 128 at κ = 64 not converged in bond dimension.
- 22 Dec. All-to-all variant: exact reduction, path integral, Theorem B, Proposition C.
- 22 Dec. Six AI reviewers, one per step and one for the whole argument. Theorem B: missing justifications and small constants, no error affecting it. Proposition C: the regular-path step was false with non-cyclic
  windows, and the passage from norms to traces was missing. Both fixed. A seventh reviewer re-derived the corrected Section 7 from scratch: five wording fixes.
- 22 Dec. Pre-publication round, 17 AI reviewers on a frozen copy. Main findings:
  - the gap and order values quoted for the exact ground states were wrong, because the script left out the states with an odd number of down spins; script and text corrected;
  - the text overstated Proposition C, and the title could be misread; both rewritten;
  - missing credit to known results (concentration in gapped ground states, transmon charge dispersion, footnote 20 and Section V of the source);
  - Theorem A with the order assumption, and separate lemmas of Theorem B and Proposition C, checked in Lean 4; numerical constants certified with interval arithmetic;
  - one reviewer, asked whether the order assumption could be removed, derived it from the gap at weak coupling. This is Proposition 1.
- 22 Dec. Proposition 1 re-derived, tested on random profiles, given to a new AI referee who tried to refute it, checked for prior work, and formalized. Theorem A as stated now is checked in Lean 4 from the gap and weak coupling.
- 22 Dec. Formula (P) re-derived by a reviewer. The measured splittings at L = 64 were not converged in bond dimension; they were recomputed with warm starts up to χ = 256 and compared with a second program; the remaining uncertainty is about 0.1. The text no longer says that the numerics support the asymptotic constant C.
- 22 Dec. Final round on the complete package: both proofs, the Lean statements, the texts and a clean installation. No error affecting Theorem A, Theorem B or Proposition C. Fixed: λ > 0 was missing in the README and the submission; one sentence drew
  a wrong conclusion from the example on the exponent α/2; clashing symbols in the all-to-all proof. Several check scripts printed that a bound held without testing it; they now exit with an error, and this was tested with planted faults.
