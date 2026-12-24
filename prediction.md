# A prediction for the posed chain (not a proof)

This file derives formula (P) without rigor and compares it with numerics. Nothing in the theorems depends on it.

## Result

H = −Σ_j Z_jZ_{j+1} + λ Σ_{i≠j} f(d_ij) X_iX_j on a ring of even length L, with d_ij the ring distance. S = ∏_j X_j, and δ = E_− − E_+, where E_± is the lowest energy in the sector S = ±1. Let F = Σ_{r=1}^{L−1} f(min(r, L−r)), x = λF, M = Σ_j X_j and H' = H − (x/L)M². For 1 ≪ x ≪ L²,

**−ln|δ| = L√(m/x) − vL/(8mx) − ln K + O(1) + O(L/x^(3/2))**  (P)

with B = Σ_j(Z_jZ_{j+1} − Y_jY_{j+1}), m = ⟨B⟩/L and v = Var(B)/L in the ground state of H', K = 32√(2/π)·E_c·(E_j/2E_c)^(3/4), E_c = 4x/L, E_j = mL/2. For f(r) = r^(−α), if m has a positive limit as L → ∞ (also called m below) and v stays bounded, this predicts

- 0 < α < 1: −ln|δ| ≃ C·L^((1+α)/2) with C = √(m(1−α)/(2^α λ));
- α = 1: −ln|δ| ≃ L·√(m/(2λ ln L));
- the sign of δ is (−1)^(L/2).

## Derivation

1. **One angle.** In a time step dt, exp(−dt·(x/L)M²) = E[exp(i·M·dθ)] with dθ Gaussian of variance 2x·dt/L. So exp(−TH) is an average over paths θ(t) with weight exp(−(L/4x)∫θ̇²dt) of the evolution with H'(θ) = e^{−iθM}H'e^{iθM}, followed by a rotation by the final angle. The interaction commutes with M; only the bonds rotate.
2. **Which paths see S.** e^{iπM/2} = (−1)^(L/2)·S. The trace with S inserted therefore selects paths in which θ slips by π/2 (mod π), with the factor (−1)^(L/2).
3. **Potential.** Assume the slip is so fast that the state of H' does not react. Rotating Z → cos 2θ·Z − sin 2θ·Y in the bonds gives ⟨H'(θ) − H'(0)⟩ = sin²(2θ)·⟨B⟩ = mL·sin²2θ. The term in ZY + YZ has zero mean because the ground state of H' is real.
4. **Action.** Minimize ∫[(L/4x)θ̇² + mL·sin²2θ]dt from 0 to π/2. The minimum is 2√(L/4x)·√(mL)·∫sin 2θ dθ = L√(m/x), on the path θ̇ = 2√(mx)·sin 2θ. Its duration is of order (mx)^(−1/2), which is small when x ≫ 1, as assumed in step 3.
5. **Second order.** On that path ∫sin²2θ dt = 1/(2√(mx)). The second cumulant of B lowers the action by ½Var(B)/(4mx) = vL/(8mx). The term in ZY + YZ does not contribute at this order, because ∫sin 2θ cos 2θ dt = 0 on the path.
6. **Prefactor.** The effective Hamiltonian of the angle is (x/L)M² − (mL/2)cos 4θ + const. With n = M/4 and φ = 4θ it is the transmon 4E_c(n − n_g)² − E_j cos φ, with n_g = 0 in the sector S = (−1)^(L/2) and n_g = 1/2 in the other. Its charge dispersion is K·e^{−√(8E_j/E_c)}, Eq. (2.5) of J. Koch et al., arXiv:cond-mat/0703002, and √(8E_j/E_c) = L√(m/x).
7. **Asymptotics.** For f(r) = r^(−α), F ≃ 2^α·L^(1−α)/(1−α) for α < 1 and F ≃ 2 ln L for α = 1. This gives C and the law at α = 1.

**What is not controlled.** The reaction of H' during the slip, which is of order L/x^(3/2) and grows with L for α > 1/3; paths in which different sites have different angles; and the behaviour of m and v as L → ∞. The O(1) term is not zero in general: in the all-to-all model −Σ_j Z_jZ_{j+1} + (κ/L)M² with κ = L, where x = κ and m = v = 1, the exact value minus (P) is 0.10, 0.01, −0.04, −0.07 at L = 36, 64, 100, 144 and still decreases, to −0.14 at L = 400 (`esc_large.py`).

**What is not new.** Steps 1 to 4 and the sign follow Granet and Levin (Section II and footnote 20), who treat the all-to-all model this way. Their leading term is Eq. (2.55), proved in [proof-sharp.md](proof-sharp.md). They also estimate the size of the corrections, O(L^α), and the scaling of the prefactor, Eq. (2.51). The exponent (1+α)/2 for the posed chain is their conjecture, and they expect exponential scaling at α = 1, possibly with logarithmic corrections. Step 6 is the known charge dispersion. What is added here is the use of m and v of H' for the posed chain, step 5 and the explicit prefactor.

## Comparison with numerics

Posed chain, λ = 0.3, no fitted parameter. The values of −ln|δ| come from DMRG, with an uncertainty of about 0.01 at L = 32, 0.03 at L = 48 and 0.1 at L = 64. Column (P) omits the O(1) and O(L/x^(3/2)) terms. For α = 0 the interaction is λM² up to a constant, so that row uses x = λL and m = v = 1.

| α | L | x | −ln\|δ\| | (P) | difference |
|---|---|---|---|---|---|
| 0 | 64 | 19.2 | 8.90 | 8.82 | −0.08 |
| 0.25 | 48 | 8.2 | 9.04 | 9.35 | 0.31 |
| 0.25 | 64 | 10.3 | 11.50 | 11.88 | 0.38 |
| 0.5 | 32 | 3.9 | 7.22 | 7.83 | 0.61 |
| 0.5 | 64 | 5.9 | 13.77 | 15.04 | 1.27 |
| 1 | 48 | 2.3 | 12.72 | 15.15 | 2.43 |

(P) is within a few percent where x is large and 8–19% too high at α = 0.5 and 1, where x is not large. **The table does not test the asymptotic law**, neither C nor the case α = 1: at α = 1 and λ = 0.3, x = 10 already needs L ~ 10⁷.

Indirect test at α = 1 and λ = 0.3, with H' fixed and the strength of the uniform mode set by hand to κ in place of x: the slope of −ln|δ| per spin is 0.165 at κ = 16 (L = 48 to 64), against 0.174 from (P), and 0.088 at κ = 64 (L = 64 to 128), against 0.092. The point L = 128 is not converged in bond dimension (5.79 at χ = 60, 5.99 at χ = 100), so the slope 0.088 is uncertain by at least 0.003.
