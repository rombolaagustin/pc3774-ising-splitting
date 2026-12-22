import Mathlib

/-!
Numerical constants of Sections 3(a), 4 (case 1) and 7.1.
-/

open Real

/-- Cubic Taylor upper bound with remainder. -/
lemma exp_le_quad (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have h := Real.exp_bound' h0 h1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_neg_four : exp (-4) ≤ 0.018316 := by
  have h : exp (-4) = exp (-1) ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le 4).trans (by norm_num)

lemma cosh_tenth : cosh (1/10) ≤ 1.005013 := by
  have h := cosh_le_exp_half_sq (1/10)
  have := exp_le_quad ((1/10)^2/2) (by norm_num) (by norm_num)
  norm_num at h this ⊢
  linarith

/-- `a = (1+e^w)/2 < 1.053` and the basis condition number `a + √(a²-1) < 1.382`, `w = 0.1`. -/
theorem basis_constants :
    (1 + exp (1/10)) / 2 < 1.053 ∧
    (1 + exp (1/10)) / 2 + √(((1 + exp (1/10)) / 2) ^ 2 - 1) < 1.382 ∧
    (1.382 : ℝ) * 0.060 < 1 / 12 := by
  have h1 := exp_le_quad (1/10) (by norm_num) (by norm_num)
  have h0 := add_one_le_exp (1/10 : ℝ)
  set a := (1 + exp (1/10)) / 2 with ha
  have a1 : a ≤ 1.0529 := by rw [ha]; norm_num at h1 ⊢; linarith
  have a0 : 1 ≤ a := by rw [ha]; linarith
  have s : √(a ^ 2 - 1) ≤ 0.329 := by
    rw [sqrt_le_left (by norm_num)]; nlinarith
  refine ⟨by linarith [show (1.0529:ℝ) < 1.053 by norm_num], ?_, by norm_num⟩
  refine lt_of_le_of_lt (add_le_add a1 s) (by norm_num)

/-- Section 3(a): the Duhamel–Gronwall total is below `0.060`. -/
theorem block_constant (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1.053) :
    a * exp (-4) + (2 * a) ^ 2 * (8 * (1/1000) * cosh (1/10)) * exp 0.02
      + 2 * (1/1000) * 2.15 < 0.060 := by
  have e1 := exp_neg_four
  have e2 : exp 0.02 ≤ 1.0204 := (exp_le_quad 0.02 (by norm_num) (by norm_num)).trans (by norm_num)
  have c := cosh_tenth
  have t1 : a * exp (-4) ≤ 1.053 * 0.018316 :=
    mul_le_mul ha e1 (exp_pos _).le (by norm_num)
  have t2 : (2 * a) ^ 2 * (8 * (1/1000) * cosh (1/10)) * exp 0.02
      ≤ (2 * 1.053) ^ 2 * (8 * (1/1000) * 1.005013) * 1.0204 := by
    have p : (2 * a) ^ 2 ≤ (2 * 1.053) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have q : 8 * (1/1000) * cosh (1/10) ≤ 8 * (1/1000) * 1.005013 :=
      mul_le_mul_of_nonneg_left c (by norm_num)
    have q0 : 0 ≤ 8 * (1/1000) * cosh (1/10) := mul_nonneg (by norm_num) (cosh_pos _).le
    exact mul_le_mul (mul_le_mul p q q0 (by positivity)) e2 (exp_pos _).le (by positivity)
  refine lt_of_le_of_lt (add_le_add (add_le_add t1 t2) le_rfl) (by norm_num)

/-- Section 7.1: `ε' = 1.5e-5`, `τ₀ = 2e-4`. -/
theorem slip_constants (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1.053) :
    8 * cosh (1/10) * (8 * 1.5e-5) * 4 + 4 * cosh (1/10) * (4 * 2e-4) ≤ 0.0071 ∧
    (2 * a) ^ 2 * 0.0071 * exp 0.016 + a * exp (-4) + 2 * (8 * 1.5e-5) * 2.15 < 0.060 := by
  have c := cosh_tenth
  have e1 := exp_neg_four
  have e2 : exp 0.016 ≤ 1.0163 := (exp_le_quad 0.016 (by norm_num) (by norm_num)).trans (by norm_num)
  refine ⟨by norm_num at c ⊢; linarith, ?_⟩
  have t1 : a * exp (-4) ≤ 1.053 * 0.018316 :=
    mul_le_mul ha e1 (exp_pos _).le (by norm_num)
  have t2 : (2 * a) ^ 2 * 0.0071 * exp 0.016 ≤ (2 * 1.053) ^ 2 * 0.0071 * 1.0163 := by
    have p : (2 * a) ^ 2 ≤ (2 * 1.053) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_right p (by norm_num)) e2 (exp_pos _).le (by positivity)
  refine lt_of_le_of_lt (add_le_add (add_le_add t2 t1) le_rfl) (by norm_num)

/-- Section 4, case 1: exponent and prefactor with `n = ⌈√κ⌉`, `h = 1/n`. -/
theorem case_one_constants (κ L ε : ℝ) (hκ : 1 ≤ κ) (hL : 0 ≤ L) :
    ε ^ 2 / 1024 * L / √κ ≤ (ε / 16) ^ 2 * L / (4 * κ * (1 / (⌈√κ⌉₊ : ℝ))) ∧
    2 * (⌈√κ⌉₊ : ℝ) ≤ 4 * √κ := by
  have h1 : 1 ≤ √κ := by
    have := sqrt_le_sqrt hκ
    rwa [sqrt_one] at this
  have hn : √κ ≤ (⌈√κ⌉₊ : ℝ) := Nat.le_ceil _
  have hn2 : (⌈√κ⌉₊ : ℝ) ≤ 2 * √κ := by
    have := Nat.ceil_lt_add_one (sqrt_nonneg κ)
    linarith
  refine ⟨?_, by linarith⟩
  have hsq : √κ * √κ = κ := mul_self_sqrt (by linarith)
  have e : (ε / 16) ^ 2 * L / (4 * κ * (1 / (⌈√κ⌉₊ : ℝ)))
      = ε ^ 2 / 1024 * L * ((⌈√κ⌉₊ : ℝ) / κ) := by field_simp; ring
  rw [e, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hn (sqrt_nonneg κ)]

#print axioms basis_constants
#print axioms block_constant
#print axioms slip_constants
#print axioms case_one_constants
