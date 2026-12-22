import Mathlib

/-!
Closing step of Section 6. `G + B = exp(-h)`, `E` the smallest eigenvalue of `h`,
`‖B‖ ≤ b ≤ exp(-E)/4`. Then `|E + ln ρ(G)| ≤ 2 b exp E`.
The norm is the `ℓ²` operator norm; `ρ` is Mathlib's `spectralRadius`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Scalar core: `g` within `b` of `exp(-E)`. -/
lemma log_estimate (E b g : ℝ) (hg : |g - Real.exp (-E)| ≤ b) (hb : b ≤ Real.exp (-E) / 4) :
    |E + Real.log g| ≤ 2 * b * Real.exp E := by
  set x := Real.exp (-E) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hinv : Real.exp E = x⁻¹ := by rw [hx, Real.exp_neg, inv_inv]
  obtain ⟨h1, h2⟩ := abs_le.mp hg
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hg
  have hg0 : 0 < g := by linarith
  have hE : E = -Real.log x := by rw [hx, Real.log_exp]; ring
  have e : E + Real.log g = Real.log (g / x) := by
    rw [hE, Real.log_div hg0.ne' hx0.ne']; ring
  have ht : 0 < g / x := div_pos hg0 hx0
  have up := Real.log_le_sub_one_of_pos ht
  have lo := Real.one_sub_inv_le_log_of_pos ht
  rw [e, hinv, abs_le]
  rw [inv_div] at lo
  have u1 : g / x - 1 ≤ 2 * b * x⁻¹ := by
    rw [div_sub_one hx0.ne', ← div_eq_mul_inv]
    gcongr
    linarith
  have l1 : -(2 * b * x⁻¹) ≤ 1 - x / g := by
    have h3 : (x - g) * x ≤ 2 * b * g := by
      nlinarith [mul_le_mul_of_nonneg_right (show x - g ≤ b by linarith) hx0.le]
    have h4 : x / g - 1 ≤ 2 * b * x⁻¹ := by
      rw [div_sub_one hg0.ne', ← div_eq_mul_inv, div_le_div_iff₀ hg0 hx0]
      exact h3
    linarith
  exact ⟨l1.trans lo, up.trans u1⟩

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

noncomputable instance : CStarAlgebra (Matrix n n ℂ) where

/-- `‖exp(-h)‖ = exp(-E)` with `E` the smallest eigenvalue of the Hermitian matrix `h`. -/
lemma norm_exp_neg (h : Matrix n n ℂ) (hh : h.IsHermitian) :
    ‖NormedSpace.exp (-h)‖ = Real.exp (-(⨅ i, hh.eigenvalues i)) := by
  have hsa : IsSelfAdjoint h := hh.isSelfAdjoint
  have e1 : NormedSpace.exp (-h) = cfc (fun x : ℝ => Real.exp (-x)) h := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := -h) hsa.neg, ← cfc_comp_neg Real.exp h]
  have g := IsGreatest.norm_cfc (𝕜 := ℝ) (fun x : ℝ => Real.exp (-x)) h (by fun_prop) hsa
  rw [← e1] at g
  have hs : spectrum ℝ h = Set.range hh.eigenvalues := hh.spectrum_real_eq_range_eigenvalues
  obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := hh.eigenvalues)
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxn⟩ := g.1
    rw [hs] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [← hxn]
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (neg_le_neg (ciInf_le (Finite.bddBelow_range _) i))
  · refine g.2 ⟨hh.eigenvalues i0, by rw [hs]; exact ⟨i0, rfl⟩, ?_⟩
    simp only [Real.norm_eq_abs, Real.abs_exp, hi0]

/-- Section 6: `|E + ln ρ(G)| ≤ 2 b e^E`. -/
theorem closing_bound (h G B : Matrix n n ℂ) (hh : h.IsHermitian) (hG : G.IsHermitian)
    (hdec : NormedSpace.exp (-h) = G + B) (b : ℝ) (hB : ‖B‖ ≤ b)
    (hb : b ≤ Real.exp (-(⨅ i, hh.eigenvalues i)) / 4) :
    |(⨅ i, hh.eigenvalues i) + Real.log ((spectralRadius ℂ G).toReal)|
      ≤ 2 * b * Real.exp (⨅ i, hh.eigenvalues i) := by
  have hρ : (spectralRadius ℂ G).toReal = ‖G‖ := by
    have hsa : IsSelfAdjoint G := hG.isSelfAdjoint
    rw [hsa.spectralRadius_eq_nnnorm]
    simp
  rw [hρ]
  refine log_estimate _ b _ ?_ hb
  rw [← norm_exp_neg h hh, hdec]
  refine (abs_norm_sub_norm_le G (G + B)).trans ?_
  simpa using hB

/-- Combination with Proposition 1: `|E₊ - E₋| ≤ 2b(e^{E₊} + e^{E₋}) + p`. -/
lemma delta_bound (Ep Em rp rm b p : ℝ) (hp : |Ep + Real.log rp| ≤ 2 * b * Real.exp Ep)
    (hm : |Em + Real.log rm| ≤ 2 * b * Real.exp Em) (h1 : |Real.log rp - Real.log rm| ≤ p) :
    |Em - Ep| ≤ 2 * b * (Real.exp Ep + Real.exp Em) + p := by
  obtain ⟨a1, a2⟩ := abs_le.mp hp
  obtain ⟨c1, c2⟩ := abs_le.mp hm
  obtain ⟨d1, d2⟩ := abs_le.mp h1
  rw [abs_le]
  constructor <;> nlinarith

#print axioms closing_bound
#print axioms delta_bound
