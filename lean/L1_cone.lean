import Mathlib

/-!
Section 3(b) cone lemma. `W = diag(1,0) + E` with entries of `E` bounded by `1/12`.
The product `W_N ⋯ W_1` is `l.prod` for an arbitrary list `l` of such matrices, `N = l.length`.
-/

open Matrix

variable {𝕜 : Type*} [NormedField 𝕜]

/-- `W = diag(1,0) + E` with `‖E a b‖ ≤ 1/12`. -/
def NearProj (W : Matrix (Fin 2) (Fin 2) 𝕜) : Prop :=
  ∀ a b, ‖W a b - (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) 𝕜) a b‖ ≤ 1 / 12

lemma NearProj.bounds {W : Matrix (Fin 2) (Fin 2) 𝕜} (h : NearProj W) :
    ‖W 0 0 - 1‖ ≤ 1 / 12 ∧ ‖W 0 1‖ ≤ 1 / 12 ∧ ‖W 1 0‖ ≤ 1 / 12 ∧ ‖W 1 1‖ ≤ 1 / 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h 0 0
  · simpa using h 0 1
  · simpa using h 1 0
  · simpa using h 1 1

lemma NearProj.transpose {W : Matrix (Fin 2) (Fin 2) 𝕜} (h : NearProj W) : NearProj Wᵀ := by
  intro a b
  have := h b a
  fin_cases a <;> fin_cases b <;> simpa using this

/-- One step of the cone argument. -/
lemma cone_step {W : Matrix (Fin 2) (Fin 2) 𝕜} (h : NearProj W) {x y : 𝕜} (hy : ‖y‖ ≤ ‖x‖ / 2) :
    (7/8) * ‖x‖ ≤ ‖W 0 0 * x + W 0 1 * y‖ ∧ ‖W 0 0 * x + W 0 1 * y‖ ≤ (9/8) * ‖x‖ ∧
      ‖W 1 0 * x + W 1 1 * y‖ ≤ (1/8) * ‖x‖ := by
  obtain ⟨h00, h01, h10, h11⟩ := h.bounds
  have hx := norm_nonneg x
  have e : W 0 0 * x + W 0 1 * y = x + ((W 0 0 - 1) * x + W 0 1 * y) := by ring
  have herr : ‖(W 0 0 - 1) * x + W 0 1 * y‖ ≤ (1/8) * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul_of_nonneg_right h00 hx
    have a2 := mul_le_mul h01 hy (norm_nonneg y) (by norm_num : (0:ℝ) ≤ 1/12)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have := norm_sub_norm_le x (-((W 0 0 - 1) * x + W 0 1 * y))
    rw [sub_neg_eq_add, norm_neg, ← e] at this
    linarith
  · rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul_of_nonneg_right h10 hx
    have a2 := mul_le_mul h11 hy (norm_nonneg y) (by norm_num : (0:ℝ) ≤ 1/12)
    linarith

/-- First column of the product stays in the cone. -/
lemma cone_column (l : List (Matrix (Fin 2) (Fin 2) 𝕜)) (hl : ∀ W ∈ l, NearProj W) :
    (7/8 : ℝ) ^ l.length ≤ ‖l.prod 0 0‖ ∧ ‖l.prod 0 0‖ ≤ (9/8 : ℝ) ^ l.length ∧
      ‖l.prod 1 0‖ ≤ ‖l.prod 0 0‖ / 2 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun V hV => hl V (List.mem_cons_of_mem _ hV))
    have hW : NearProj W := hl W (List.mem_cons_self ..)
    obtain ⟨s1, s2, s3⟩ := cone_step hW h3
    have e0 : (W :: l).prod 0 0 = W 0 0 * l.prod 0 0 + W 0 1 * l.prod 1 0 := by
      rw [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have e1 : (W :: l).prod 1 0 = W 1 0 * l.prod 0 0 + W 1 1 * l.prod 1 0 := by
      rw [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e0, e1, List.length_cons, pow_succ', pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans s1
    · exact s2.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    · linarith [norm_nonneg (l.prod 0 0)]

lemma cone_row (l : List (Matrix (Fin 2) (Fin 2) 𝕜)) (hl : ∀ W ∈ l, NearProj W) :
    ‖l.prod 0 1‖ ≤ ‖l.prod 0 0‖ / 2 := by
  have h := cone_column ((l.map Matrix.transpose).reverse) (by
    intro W hW
    rw [List.mem_reverse, List.mem_map] at hW
    obtain ⟨V, hV, rfl⟩ := hW
    exact (hl V hV).transpose)
  rw [← Matrix.transpose_list_prod] at h
  exact h.2.2

lemma cone_det (l : List (Matrix (Fin 2) (Fin 2) 𝕜)) (hl : ∀ W ∈ l, NearProj W) :
    ‖l.prod.det‖ ≤ (14/144 : ℝ) ^ l.length := by
  induction l with
  | nil => simp
  | cons W l ih =>
    have h1 := ih (fun V hV => hl V (List.mem_cons_of_mem _ hV))
    obtain ⟨h00, h01, h10, h11⟩ := (hl W (List.mem_cons_self ..)).bounds
    have hW : ‖W.det‖ ≤ 14/144 := by
      rw [Matrix.det_fin_two]
      have hn : ‖W 0 0‖ ≤ 13/12 := by
        have := norm_add_le (W 0 0 - 1) (1 : 𝕜)
        rw [sub_add_cancel, norm_one] at this
        linarith
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a1 := mul_le_mul hn h11 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 13/12)
      have a2 := mul_le_mul h01 h10 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/12)
      linarith
    rw [List.prod_cons, Matrix.det_mul, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul hW h1 (norm_nonneg _) (by norm_num)

/-- `|Q₂₂| ≤ 0.38 |Q₁₁|`, needs at least one block. -/
lemma cone_Q22 (l : List (Matrix (Fin 2) (Fin 2) 𝕜)) (hl : ∀ W ∈ l, NearProj W)
    (hN : 1 ≤ l.length) : ‖l.prod 1 1‖ ≤ (38/100) * ‖l.prod 0 0‖ := by
  obtain ⟨h1, _, h3⟩ := cone_column l hl
  have h4 := cone_row l hl
  have h5 := cone_det l hl
  set Q := l.prod with hQ
  have hq : (0:ℝ) < ‖Q 0 0‖ := lt_of_lt_of_le (by positivity) h1
  have key : Q 1 1 * Q 0 0 = Q.det + Q 0 1 * Q 1 0 := by
    rw [Matrix.det_fin_two]; ring
  have hdet : ‖Q.det‖ ≤ (13/100) * ‖Q 0 0‖ ^ 2 := by
    have hr : (14/144 : ℝ) ^ l.length ≤ (13/100) * ((7/8 : ℝ) ^ l.length) ^ 2 := by
      have e : (14/144 : ℝ) = (14/144 / (7/8)^2) * (7/8)^2 := by norm_num
      rw [e, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (14/144 / (7/8)^2 : ℝ) ^ l.length ≤ (14/144 / (7/8)^2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
        _ ≤ 13/100 := by norm_num
    refine h5.trans (hr.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by norm_num)
  have : ‖Q 1 1‖ * ‖Q 0 0‖ ≤ (38/100) * ‖Q 0 0‖ * ‖Q 0 0‖ := by
    rw [← norm_mul, key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
    nlinarith
  exact le_of_mul_le_mul_right this hq

/-- All conclusions of Section 3(b). -/
theorem cone_lemma (l : List (Matrix (Fin 2) (Fin 2) 𝕜)) (hl : ∀ W ∈ l, NearProj W)
    (hN : 1 ≤ l.length) :
    (0.875 : ℝ) ^ l.length ≤ ‖l.prod 0 0‖ ∧ ‖l.prod 0 0‖ ≤ (1.125 : ℝ) ^ l.length ∧
    ‖l.prod 1 0‖ ≤ ‖l.prod 0 0‖ / 2 ∧ ‖l.prod 0 1‖ ≤ ‖l.prod 0 0‖ / 2 ∧
    ‖l.prod.det‖ ≤ (14/144 : ℝ) ^ l.length ∧ ‖l.prod 1 1‖ ≤ 0.38 * ‖l.prod 0 0‖ ∧
    l.prod.trace ≠ 0 ∧ |Real.log ‖l.prod.trace‖| ≤ (l.length : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := cone_column l hl
  have h4 := cone_row l hl
  have h5 := cone_det l hl
  have h6 := cone_Q22 l hl hN
  have e875 : (0.875 : ℝ) = 7/8 := by norm_num
  have e1125 : (1.125 : ℝ) = 9/8 := by norm_num
  have e38 : (0.38 : ℝ) = 38/100 := by norm_num
  rw [e875, e1125, e38]
  have hq : (0:ℝ) < ‖l.prod 0 0‖ := lt_of_lt_of_le (by positivity) h1
  have htr : l.prod.trace = l.prod 0 0 + l.prod 1 1 := Matrix.trace_fin_two _
  have hlow : (62/100) * ‖l.prod 0 0‖ ≤ ‖l.prod.trace‖ := by
    have := norm_sub_norm_le (l.prod 0 0) (-(l.prod 1 1))
    rw [sub_neg_eq_add, norm_neg, ← htr] at this
    linarith
  have hup : ‖l.prod.trace‖ ≤ (138/100) * ‖l.prod 0 0‖ := by
    rw [htr]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hpos : 0 < ‖l.prod.trace‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨h1, h2, h3, h4, h5, h6, norm_pos_iff.mp hpos, ?_⟩
  -- exponential bounds used for the logarithm
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hpow : ∀ c : ℝ, 0 ≤ c → ∀ d : ℝ, 0 ≤ d → d ≤ 1 → c ≤ Real.exp 1 → d * c ≤ Real.exp 1 →
      d * c ^ l.length ≤ Real.exp (l.length : ℝ) := by
    intro c hc d hd0 hd1 hce hdc
    have hex : Real.exp (l.length : ℝ) = Real.exp 1 ^ l.length := by
      rw [← Real.exp_nat_mul, mul_one]
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    rw [hex, hn, pow_succ, pow_succ]
    have := mul_le_mul (pow_le_pow_left₀ hc hce n) hdc (mul_nonneg hd0 hc) (by positivity)
    nlinarith
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le hpos, Real.exp_neg]
    have h7 : (62/100 : ℝ) * (7/8) ^ l.length ≤ ‖l.prod.trace‖ :=
      (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hlow
    refine le_trans ?_ h7
    have h8 := hpow (8/7) (by norm_num) (100/62 * (62/100)) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
    -- (8/7)^n * (100/62) <= e^n
    have h9 : (100/62 : ℝ) * (8/7) ^ l.length ≤ Real.exp (l.length : ℝ) := by
      have hex : Real.exp (l.length : ℝ) = Real.exp 1 ^ l.length := by
        rw [← Real.exp_nat_mul, mul_one]
      obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
      rw [hex, hn, pow_succ, pow_succ]
      have := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/7) (by linarith : (8/7:ℝ) ≤ Real.exp 1) n)
        (by linarith : (100/62 * (8/7) : ℝ) ≤ Real.exp 1) (by norm_num) (by positivity)
      nlinarith
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h10 : (62/100 : ℝ) * (7/8) ^ l.length * ((100/62) * (8/7) ^ l.length) = 1 := by
      have : (7/8 : ℝ) ^ l.length * (8/7) ^ l.length = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination this
    calc (1:ℝ) = (62/100 : ℝ) * (7/8) ^ l.length * ((100/62) * (8/7) ^ l.length) := h10.symm
      _ ≤ (62/100 : ℝ) * (7/8) ^ l.length * Real.exp (l.length : ℝ) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
  · rw [Real.log_le_iff_le_exp hpos]
    have h7 : ‖l.prod.trace‖ ≤ (138/100 : ℝ) * (9/8) ^ l.length :=
      hup.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    refine h7.trans ?_
    have hex : Real.exp (l.length : ℝ) = Real.exp 1 ^ l.length := by
      rw [← Real.exp_nat_mul, mul_one]
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    rw [hex, hn, pow_succ, pow_succ]
    have := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) (by linarith : (9/8:ℝ) ≤ Real.exp 1) n)
      (by linarith : (138/100 * (9/8) : ℝ) ≤ Real.exp 1) (by norm_num) (by positivity)
    nlinarith

/-- Real case (used in 7.1): `Q₁₁ > 0` and `tr Q > 0`. -/
theorem cone_real_positive (l : List (Matrix (Fin 2) (Fin 2) ℝ)) (hl : ∀ W ∈ l, NearProj W)
    (hN : 1 ≤ l.length) : 0 < l.prod 0 0 ∧ 0 < l.prod.trace := by
  have h00 : ∀ m : List (Matrix (Fin 2) (Fin 2) ℝ), (∀ W ∈ m, NearProj W) → 0 < m.prod 0 0 := by
    intro m
    induction m with
    | nil => simp
    | cons W m ih =>
      intro hm
      have hm' : ∀ V ∈ m, NearProj V := fun V hV => hm V (List.mem_cons_of_mem _ hV)
      have hx := ih hm'
      have hy := (cone_column m hm').2.2
      obtain ⟨b00, b01, _, _⟩ := (hm W (List.mem_cons_self ..)).bounds
      rw [Real.norm_eq_abs] at b00 b01
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx] at hy
      have e0 : (W :: m).prod 0 0 = W 0 0 * m.prod 0 0 + W 0 1 * m.prod 1 0 := by
        rw [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e0]
      have c1 : 11/12 ≤ W 0 0 := by have := (abs_le.mp b00).1; linarith
      have c2 : |W 0 1 * m.prod 1 0| ≤ (1/12) * (m.prod 0 0 / 2) := by
        rw [abs_mul]
        exact mul_le_mul b01 hy (abs_nonneg _) (by norm_num)
      have c3 := (abs_le.mp c2).1
      have c4 := mul_le_mul_of_nonneg_right c1 hx.le
      linarith
  have hx := h00 l hl
  refine ⟨hx, ?_⟩
  have h6 := cone_Q22 l hl hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx] at h6
  have := (abs_le.mp h6).1
  rw [Matrix.trace_fin_two]
  linarith

#print axioms cone_lemma
#print axioms cone_real_positive
