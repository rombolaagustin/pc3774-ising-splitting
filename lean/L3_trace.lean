import Mathlib

/-!
Trace bound used in 7.2 and 7.4: `|Tr(R X)| ≤ ‖R‖ · Tr X` for positive semidefinite `X`.
`‖·‖` is the `ℓ²` operator norm; `R` is arbitrary.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma entry_le_norm (M : Matrix n n ℂ) (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1:ℂ))
  have hn : ‖EuclideanSpace.single j (1:ℂ)‖ = 1 := by simp
  rw [hn, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp [Matrix.col]

theorem trace_mul_le (R X : Matrix n n ℂ) (hX : X.PosSemidef) :
    ‖(R * X).trace‖ ≤ ‖R‖ * (X.trace).re ∧ (X.trace).im = 0 := by
  have hh := hX.isHermitian
  set U : Matrix n n ℂ := (hh.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) with hD
  have hspec : X = U * D * star U := by
    conv_lhs => rw [hh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have htrX : X.trace = ∑ i, ((hh.eigenvalues i : ℝ) : ℂ) := by
    simpa using hh.trace_eq_sum_eigenvalues
  have htrRX : (R * X).trace = (star U * R * U * D).trace := by
    rw [hspec]
    have : R * (U * D * star U) = (R * U * D) * star U := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hnorm : ‖star U * R * U‖ = ‖R‖ := by
    have h1 : star U = ((star hh.eigenvectorUnitary : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := rfl
    rw [h1, hU, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  refine ⟨?_, ?_⟩
  · rw [htrRX, htrX, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [diag_apply, hD, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hX.eigenvalues_nonneg i)]
    exact mul_le_mul_of_nonneg_right ((entry_le_norm _ i i).trans hnorm.le)
      (hX.eigenvalues_nonneg i)
  · rw [htrX, ← Complex.ofReal_sum, Complex.ofReal_im]

#print axioms trace_mul_le
