import Mathlib

/-!
Section 4, case 2: the averaging / Cauchy–Schwarz step and the constants.
-/

open Real Finset intervalIntegral MeasureTheory

/-- Cauchy–Schwarz on an interval: `(∫ g)² ≤ (b - a) ∫ g²`. -/
lemma sq_integral_le (g : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  have i1 : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have i2 : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  set I := ∫ x in a..b, g x with hI
  set J := ∫ x in a..b, g x ^ 2 with hJ
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ x in a..b, (g x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have e : ∫ x in a..b, (g x - m) ^ 2 = J - 2 * m * I + (b - a) * m ^ 2 := by
    have : (fun x => (g x - m) ^ 2) = fun x => (g x ^ 2 - (2 * m) * g x) + m ^ 2 := by
      funext x; ring
    rw [this, intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hba : 0 < b - a := sub_pos.mpr hab
  have e2 : (b - a) * (J - 2 * m * I + (b - a) * m ^ 2) = (b - a) * J - I ^ 2 := by
    rw [hm]; field_simp; ring
  have := mul_nonneg hba.le (e ▸ h0)
  linarith

/-- Averaging step. `I₁ = [p, p+h]`, `I₂ = [q, q+h]`, `p + h ≤ q`, `h = 1/n`, inside `[0,1]`. -/
theorem average_bound (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (_hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ g x)
    (n : ℕ) (hn : 1 ≤ n) (p q C : ℝ) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hpq : p + 1 / n ≤ q) (hq : q + 1 / n ≤ 1)
    (h : ∀ x ∈ Set.Icc p (p + 1 / n), ∀ y ∈ Set.Icc q (q + 1 / n),
      C ≤ g x + g y + 4 * ∫ t in (0:ℝ)..1, g t) :
    C ^ 2 / (√(2 * n) + 4) ^ 2 ≤ ∫ t in (0:ℝ)..1, g t ^ 2 := by
  set H : ℝ := 1 / n with hH
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hH0 : 0 < H := by positivity
  set G := ∫ t in (0:ℝ)..1, g t with hG
  set I := ∫ t in (0:ℝ)..1, g t ^ 2 with hI
  have sub1 : Set.Icc p (p + H) ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc hp (by linarith)
  have sub2 : Set.Icc q (q + H) ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc (by linarith) hq
  have ig1 : IntervalIntegrable g volume p (p + H) :=
    (hg.mono sub1).intervalIntegrable_of_Icc (by linarith)
  have ig2 : IntervalIntegrable g volume q (q + H) :=
    (hg.mono sub2).intervalIntegrable_of_Icc (by linarith)
  set A := ∫ t in p..(p + H), g t with hA
  set B := ∫ t in q..(q + H), g t with hB
  -- average over x
  have step1 : ∀ y ∈ Set.Icc q (q + H), H * C ≤ A + H * (g y + 4 * G) := by
    intro y hy
    have m := intervalIntegral.integral_mono_on (μ := volume) (a := p) (b := p + H)
      (by linarith) intervalIntegrable_const (ig1.add (intervalIntegrable_const (c := g y + 4 * G)))
      (fun x hx => by
        have := h x hx y hy
        linarith : ∀ x ∈ Set.Icc p (p + H), C ≤ g x + (g y + 4 * G))
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add ig1 intervalIntegrable_const,
      intervalIntegral.integral_const] at m
    simpa using m
  -- average over y
  have step2 : H * C ≤ A + B + 4 * H * G := by
    have m := intervalIntegral.integral_mono_on (μ := volume) (a := q) (b := q + H)
      (f := fun _ => H * C) (g := fun y => (A + 4 * H * G) + H * g y)
      (by linarith) intervalIntegrable_const
      (intervalIntegrable_const.add (ig2.const_mul H))
      (fun y hy => by
        have := step1 y hy
        linarith)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add intervalIntegrable_const
      (ig2.const_mul H), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      ← hB] at m
    simp only [add_sub_cancel_left, smul_eq_mul] at m
    refine le_of_mul_le_mul_left ?_ hH0
    linarith
  -- Cauchy–Schwarz
  set A2 := ∫ t in p..(p + H), g t ^ 2 with hA2
  set B2 := ∫ t in q..(q + H), g t ^ 2 with hB2
  have cs1 : A ^ 2 ≤ H * A2 := by
    have := sq_integral_le g p (p + H) (by linarith) (hg.mono sub1)
    simpa using this
  have cs2 : B ^ 2 ≤ H * B2 := by
    have := sq_integral_le g q (q + H) (by linarith) (hg.mono sub2)
    simpa using this
  have cs0 : G ^ 2 ≤ I := by
    have := sq_integral_le g 0 1 (by norm_num) hg
    simpa using this
  have i2 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun t => g t ^ 2) volume a b :=
    fun a b ha hab hb =>
      ((hg.mono (Set.Icc_subset_Icc ha hb)).pow 2).intervalIntegrable_of_Icc hab
  have nn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ ∫ t in a..b, g t ^ 2 :=
    fun a b _ hab _ => intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have split : A2 + B2 ≤ I := by
    have e : I = (∫ t in (0:ℝ)..p, g t ^ 2) + A2 + (∫ t in (p + H)..q, g t ^ 2) + B2
        + ∫ t in (q + H)..1, g t ^ 2 := by
      rw [hI, hA2, hB2,
        intervalIntegral.integral_add_adjacent_intervals (i2 0 p le_rfl hp (by linarith))
          (i2 p (p + H) hp (by linarith) (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (i2 0 (p + H) le_rfl (by linarith) (by linarith))
          (i2 (p + H) q (by linarith) hpq (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (i2 0 q le_rfl (by linarith) (by linarith))
          (i2 q (q + H) (by linarith) (by linarith) hq),
        intervalIntegral.integral_add_adjacent_intervals
          (i2 0 (q + H) le_rfl (by linarith) hq)
          (i2 (q + H) 1 (by linarith) hq le_rfl)]
    have z1 := nn 0 p le_rfl hp (by linarith)
    have z2 := nn (p + H) q (by linarith) hpq (by linarith)
    have z3 := nn (q + H) 1 (by linarith) hq le_rfl
    linarith
  have hI0 : 0 ≤ I := nn 0 1 le_rfl zero_le_one le_rfl
  have hAB : A + B ≤ H * (√(2 * n) * √I) := by
    have h1 : (A + B) ^ 2 ≤ 2 * H * I := by
      have := mul_le_mul_of_nonneg_left split hH0.le
      nlinarith [sq_nonneg (A - B)]
    have h2 : (H * (√(2 * n) * √I)) ^ 2 = 2 * H * I := by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hI0, hH]
      field_simp
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (h2 ▸ h1) (by positivity))
  have hGI : G ≤ √I := (le_abs_self _).trans (abs_le_sqrt cs0)
  have main : C ≤ (√(2 * n) + 4) * √I := by
    refine le_of_mul_le_mul_left ?_ hH0
    have := mul_le_mul_of_nonneg_left hGI (show (0:ℝ) ≤ 4 * H by positivity)
    linarith
  have hD : 0 < √(2 * (n:ℝ)) + 4 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have := pow_le_pow_left₀ hC main 2
  rw [mul_pow, sq_sqrt hI0] at this
  linarith

/-- `(2.9)² / (√(2⌈√κ⌉) + 4)² ≥ 0.23/√κ` for `κ ≥ 1`. -/
theorem constant_bound (κ : ℝ) (hκ : 1 ≤ κ) :
    0.23 / √κ ≤ (2.9:ℝ) ^ 2 / (√(2 * (⌈√κ⌉₊ : ℝ)) + 4) ^ 2 := by
  have h1 : 1 ≤ √κ := by
    have := sqrt_le_sqrt hκ
    rwa [sqrt_one] at this
  set r := √(√κ) with hr
  have hr2 : r ^ 2 = √κ := sq_sqrt (sqrt_nonneg _)
  have hr1 : 1 ≤ r := by
    have := sqrt_le_sqrt h1
    rwa [sqrt_one] at this
  have hn : (⌈√κ⌉₊ : ℝ) ≤ 2 * √κ := by
    have := Nat.ceil_lt_add_one (sqrt_nonneg κ)
    linarith
  have h2 : √(2 * (⌈√κ⌉₊ : ℝ)) ≤ 2 * r := by
    rw [sqrt_le_left (by positivity), mul_pow, hr2]
    linarith
  have h3 : (√(2 * (⌈√κ⌉₊ : ℝ)) + 4) ^ 2 ≤ 36 * √κ := by
    have := pow_le_pow_left₀ (by positivity)
      (show √(2 * (⌈√κ⌉₊ : ℝ)) + 4 ≤ 6 * r by linarith) 2
    rw [mul_pow, hr2] at this
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sqrt_nonneg κ]

/-- Combined: `I_k ≥ 0.23 ε² s² / √κ`. -/
theorem case_two (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (_hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ g x)
    (κ ε s p q : ℝ) (hκ : 1 ≤ κ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hpq : p + 1 / (⌈√κ⌉₊ : ℝ) ≤ q) (hq : q + 1 / (⌈√κ⌉₊ : ℝ) ≤ 1)
    (h : ∀ x ∈ Set.Icc p (p + 1 / (⌈√κ⌉₊ : ℝ)), ∀ y ∈ Set.Icc q (q + 1 / (⌈√κ⌉₊ : ℝ)),
      2.9 * ε * s ≤ g x + g y + 4 * ∫ t in (0:ℝ)..1, g t) :
    0.23 * ε ^ 2 * s ^ 2 / √κ ≤ ∫ t in (0:ℝ)..1, g t ^ 2 := by
  have hn : 1 ≤ ⌈√κ⌉₊ := by
    rw [Nat.one_le_ceil_iff]
    exact sqrt_pos.mpr (by linarith)
  have a := average_bound g hg _hpos _ hn p q (2.9 * ε * s) (by positivity) hp hpq hq h
  refine le_trans ?_ a
  have b := mul_le_mul_of_nonneg_left (constant_bound κ hκ) (sq_nonneg (ε * s))
  have e1 : 0.23 * ε ^ 2 * s ^ 2 / √κ = (ε * s) ^ 2 * (0.23 / √κ) := by ring
  have e2 : (2.9 * ε * s) ^ 2 / (√(2 * (⌈√κ⌉₊ : ℝ)) + 4) ^ 2
      = (ε * s) ^ 2 * ((2.9:ℝ) ^ 2 / (√(2 * (⌈√κ⌉₊ : ℝ)) + 4) ^ 2) := by ring
  rw [e1, e2]; exact b

/-- `0.23 (L/4) ≥ 0.057 L` and `0.057 ε² > ε²/1024`. -/
theorem final_constants (κ L ε : ℝ) (hL : 0 ≤ L) :
    0.057 * ε ^ 2 * L / √κ ≤ 0.23 * ε ^ 2 * (L / 4) / √κ ∧
    ε ^ 2 / 1024 * L / √κ ≤ 0.057 * ε ^ 2 * L / √κ := by
  have h : 0 ≤ ε ^ 2 * L := mul_nonneg (sq_nonneg _) hL
  constructor <;> refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _) <;> nlinarith

/-- `2 sin(2|Δθ|) ≥ 2.9 ε` for `|Δθ| ∈ [3ε/4, 5ε/4]`, `ε = 10⁻³`. -/
theorem sine_step (d : ℝ) (h1 : 3 / 4 * (1/1000 : ℝ) ≤ d) (h2 : d ≤ 5 / 4 * (1/1000)) :
    2.9 * (1/1000 : ℝ) ≤ 2 * sin (2 * d) := by
  have hx : 0 < 2 * d := by linarith
  have h3 := sin_gt_sub_cube hx
  have h4 : (2 * d) ^ 3 ≤ (1/100 : ℝ) ^ 3 := pow_le_pow_left₀ hx.le (by linarith) 3
  norm_num at h4 ⊢
  linarith

/-! ### `Σ_{K±} sin² k = L/4`, with `L = 2m` -/

lemma sum_cos_zero (m : ℕ) (hm : 2 ≤ m) (a : ℝ) :
    ∑ j ∈ range m, cos (a + 2 * π * j / m) = 0 := by
  have hz : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m (by omega)
  have h := hz.geom_sum_eq_zero (by omega)
  have e : ∀ j : ℕ, cos (a + 2 * π * j / m)
      = (Complex.exp (a * Complex.I) * Complex.exp (2 * π * Complex.I / m) ^ j).re := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (a:ℂ) * Complex.I + j * (2 * π * Complex.I / m)
        = ((a + 2 * π * j / m : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp only [e]
  rw [← Complex.re_sum, ← Finset.mul_sum, h, mul_zero, Complex.zero_re]

/-- `K₊ = {(2j+1)π/L : j < L/2}`. -/
theorem sum_sin_sq_plus (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ range m, sin ((2 * j + 1) * π / (2 * m)) ^ 2 = (2 * m : ℝ) / 4 := by
  have e : ∀ j : ℕ, sin ((2 * j + 1) * π / (2 * m)) ^ 2 = 1 / 2 - cos (π / m + 2 * π * j / m) / 2 := by
    intro j
    rw [sin_sq_eq_half_sub]
    congr 3; ring
  simp only [e]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.sum_div, sum_cos_zero m hm]
  ring

/-- `K₋ = {2πj/L : 1 ≤ j < L/2}`; the `j = 0` term vanishes. -/
theorem sum_sin_sq_minus (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ range m, sin (2 * π * j / (2 * m)) ^ 2 = (2 * m : ℝ) / 4 := by
  have e : ∀ j : ℕ, sin (2 * π * j / (2 * m)) ^ 2 = 1 / 2 - cos (0 + 2 * π * j / m) / 2 := by
    intro j
    rw [sin_sq_eq_half_sub]
    congr 3; ring
  simp only [e]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.sum_div, sum_cos_zero m hm]
  ring

#print axioms average_bound
#print axioms constant_bound
#print axioms case_two
#print axioms final_constants
#print axioms sine_step
#print axioms sum_sin_sq_plus
#print axioms sum_sin_sq_minus
