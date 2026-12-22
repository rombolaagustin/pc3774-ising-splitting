import Mathlib

/-!
Section 3(c): Fourier coefficients of an even, `2π`-periodic function analytic in a strip,
with `|Re F| ≤ N` there, and the resulting momentum-sum comparison.
-/

open Complex Real Finset intervalIntegral MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- Hypotheses of Section 3(c). -/
structure StripData (F : ℂ → ℂ) (w N : ℝ) : Prop where
  diff : ∀ z : ℂ, |z.im| ≤ w → DifferentiableAt ℂ F z
  per : ∀ z : ℂ, |z.im| ≤ w → F (z + 2 * π) = F z
  even : ∀ z : ℂ, |z.im| ≤ w → F (-z) = F z
  bound : ∀ z : ℂ, |z.im| ≤ w → |(F z).re| ≤ N

/-- `m`-th Fourier coefficient on the real line. -/
def coef (F : ℂ → ℂ) (m : ℤ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ x in (0:ℝ)..2 * π, F x * cexp (-(I * m * x))

variable {F : ℂ → ℂ} {w N : ℝ}

lemma cont_line (h : StripData F w N) (y : ℝ) (hy : |y| ≤ w) :
    Continuous fun x : ℝ => F (x + y * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hd := h.diff (x + y * I) (by simpa using hy)
  exact ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + y * I) hd.continuousAt (by fun_prop)

/-- Contour shift. -/
lemma shift (h : StripData F w N) (y : ℝ) (hy : |y| ≤ w) (m : ℤ) :
    ∫ x in (0:ℝ)..2 * π, F (x + y * I) * cexp (-(I * m * x))
      = cexp (-(m * y)) * ∫ x in (0:ℝ)..2 * π, F x * cexp (-(I * m * x)) := by
  set G : ℂ → ℂ := fun z => F z * cexp (-(I * m * z)) with hG
  have hw : 0 ≤ w := (abs_nonneg _).trans hy
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G 0 (2 * π + y * I)
    (by
      intro z hz
      have hz2 := hz.2
      simp only [Set.mem_preimage, Complex.zero_im, add_im, mul_im, I_im, ofReal_re, mul_one, I_re,
        mul_zero, add_zero, ofReal_im] at hz2
      have : |z.im| ≤ w := by
        have hmem : z.im ∈ Set.uIcc 0 y := by simpa using hz2
        have := Set.abs_sub_left_of_mem_uIcc hmem
        simp only [sub_zero] at this
        exact this.trans hy
      exact ((h.diff z this).mul (by fun_prop)).differentiableWithinAt)
  have hre : (2 * (π:ℂ) + y * I).re = 2 * π := by simp
  have him : (2 * (π:ℂ) + y * I).im = y := by simp
  rw [hre, him] at rect
  simp only [Complex.zero_re, Complex.zero_im, ofReal_zero, zero_mul, add_zero, zero_add] at rect
  have vert : ∫ t in (0:ℝ)..y, G (((2 * π : ℝ) : ℂ) + t * I) = ∫ t in (0:ℝ)..y, G (t * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : |t| ≤ w := by
      have := Set.abs_sub_left_of_mem_uIcc ht
      simp only [sub_zero] at this
      exact this.trans hy
    have p := h.per (t * I) (by simpa using ht')
    simp only [hG]
    rw [add_comm, show ((2 * π : ℝ) : ℂ) = 2 * π by push_cast; ring, p]
    congr 1
    rw [show -(I * m * (t * I + 2 * π)) = -(I * m * (t * I)) + ((-m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [vert, add_sub_cancel_right, sub_eq_zero] at rect
  have e : ∀ x : ℝ, G (x + y * I) = cexp (m * y) * (F (x + y * I) * cexp (-(I * m * x))) := by
    intro x
    simp only [hG]
    rw [show -(I * m * (x + y * I)) = -(I * m * x) + m * y by
      linear_combination (-(m:ℂ) * y) * Complex.I_sq, Complex.exp_add]
    ring
  simp only [e] at rect
  rw [intervalIntegral.integral_const_mul] at rect
  change (∫ x in (0:ℝ)..2 * π, G x) = _ at rect
  change _ = cexp (-(m * y)) * ∫ x in (0:ℝ)..2 * π, G x
  rw [rect, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- `F̂_{-m} = F̂_m`. -/
lemma coef_neg (h : StripData F w N) (hw : 0 ≤ w) (m : ℤ) : coef F (-m) = coef F m := by
  unfold coef
  congr 1
  set g : ℝ → ℂ := fun x => F x * cexp (-(I * m * x)) with hg
  have real_im : ∀ x : ℝ, |(x:ℂ).im| ≤ w := fun x => by simpa using hw
  have per : Function.Periodic g (2 * π) := by
    intro x
    simp only [hg]
    push_cast
    rw [h.per x (real_im x), show -(I * m * (x + 2 * π)) = -(I * m * x) + ((-m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e : ∀ x : ℝ, F x * cexp (-(I * ((-m : ℤ) : ℂ) * x)) = g (-x) := by
    intro x
    simp only [hg]
    push_cast
    rw [h.even x (real_im x)]
    congr 2
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_neg]
  have := per.intervalIntegral_add_eq (-(2 * π)) 0
  simpa using this

/-- `|F̂_m| ≤ N / sinh(|m| w)`. -/
theorem coef_bound (h : StripData F w N) (hw : 0 < w) (m : ℤ) (hm : m ≠ 0) :
    ‖coef F m‖ ≤ N / Real.sinh (|(m:ℝ)| * w) := by
  set c := coef F m with hc
  have h2π : (0:ℝ) < 2 * π := by positivity
  -- the Fourier coefficient of `Re F(· + iy)`
  have key : ∀ y : ℝ, |y| ≤ w → ‖c * cexp (-(m * y)) + conj c * cexp (m * y)‖ ≤ 2 * N := by
    intro y hy
    set A := ∫ x in (0:ℝ)..2 * π, F (x + y * I) * cexp (-(I * m * x)) with hA
    set B := ∫ x in (0:ℝ)..2 * π, F (x + y * I) * cexp (-(I * ((-m : ℤ) : ℂ) * x)) with hB
    have cl := cont_line h y hy
    have hAc : A = (2 * π) * (c * cexp (-(m * y))) := by
      rw [hA, shift h y hy m, hc]
      unfold coef
      field_simp
    have hBc : B = (2 * π) * (c * cexp (m * y)) := by
      rw [hB, shift h y hy (-m), hc, ← coef_neg h hw.le m]
      unfold coef
      have : -(((-m : ℤ) : ℂ) * (y:ℂ)) = m * y := by push_cast; ring
      rw [this]
      field_simp
    have hsum : A + conj B
        = ∫ x in (0:ℝ)..2 * π, ((2 * (F (x + y * I)).re : ℝ) : ℂ) * cexp (-(I * m * x)) := by
      have i1 : IntervalIntegrable (fun x : ℝ => F (x + y * I) * cexp (-(I * m * x)))
          volume 0 (2 * π) := (cl.mul (by fun_prop)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x : ℝ => conj (F (x + y * I) * cexp (-(I * ((-m : ℤ) : ℂ) * x))))
          volume 0 (2 * π) := (continuous_conj.comp (cl.mul (by fun_prop))).intervalIntegrable _ _
      have cj : conj B = ∫ x in (0:ℝ)..2 * π, conj (F (x + y * I) * cexp (-(I * ((-m : ℤ) : ℂ) * x))) := by
        rw [hB, intervalIntegral.integral_of_le h2π.le, intervalIntegral.integral_of_le h2π.le,
          integral_conj]
      rw [cj, hA, ← intervalIntegral.integral_add i1 i2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have ex : conj (cexp (-(I * ((-m : ℤ) : ℂ) * x))) = cexp (-(I * m * x)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, conj_I, conj_ofReal]
      simp only [map_mul, ex]
      rw [← add_mul, add_conj]
    have hbound : ‖A + conj B‖ ≤ (2 * N) * (2 * π) := by
      rw [hsum]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 2 * N)
        (f := fun x : ℝ => ((2 * (F (x + y * I)).re : ℝ) : ℂ) * cexp (-(I * m * x)))
        (fun x _ => by
          rw [norm_mul, show -(I * m * x) = ((-(m * x) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_two]
          have := h.bound (x + y * I) (by simpa using hy)
          linarith)
      rwa [sub_zero, abs_of_pos h2π] at this
    have e : A + conj B = (2 * π) * (c * cexp (-(m * y)) + conj c * cexp (m * y)) := by
      rw [hAc, hBc]
      have ex : conj (cexp (m * y)) = cexp (m * y) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_mul, conj_ofReal]
      simp only [map_mul, ex, conj_ofReal, map_ofNat]
      ring
    rw [e, norm_mul] at hbound
    have n2π : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg h2π.le]
    rw [n2π, mul_comm (2 * N)] at hbound
    exact le_of_mul_le_mul_left hbound h2π
  -- combine `y = w` and `y = -w`
  set a : ℝ := m * w with ha
  have p := key w (by rw [abs_of_pos hw])
  have q := key (-w) (by rw [abs_neg, abs_of_pos hw])
  have ea : ((m:ℂ) * (w:ℂ)) = (a:ℂ) := by rw [ha]; push_cast; ring
  have eb : ((m:ℂ) * ((-w : ℝ):ℂ)) = -(a:ℂ) := by rw [ha]; push_cast; ring
  rw [ea] at p
  rw [eb, neg_neg] at q
  set P := c * cexp (-(a:ℂ)) + conj c * cexp a with hP
  set Q := c * cexp a + conj c * cexp (-(a:ℂ)) with hQ
  have id : c * ((Real.exp (2 * a) - Real.exp (-(2 * a)) : ℝ) : ℂ)
      = (Real.exp a : ℂ) * Q - (Real.exp (-a) : ℂ) * P := by
    rw [hP, hQ]
    push_cast
    have h1 : cexp (2 * a) = cexp a * cexp a := by rw [← Complex.exp_add]; ring_nf
    have h2 : cexp (-(2 * a)) = cexp (-(a:ℂ)) * cexp (-(a:ℂ)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [h1, h2]
    ring
  have hn := congrArg norm id
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
  have rhs : ‖(Real.exp a : ℂ) * Q - (Real.exp (-a) : ℂ) * P‖
      ≤ (Real.exp a + Real.exp (-a)) * (2 * N) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left p (Real.exp_pos _).le)
  rw [← hn] at rhs
  have s2 : Real.exp (2 * a) - Real.exp (-(2 * a)) = 2 * Real.sinh (2 * a) := by
    rw [Real.sinh_eq]; ring
  have c1 : Real.exp a + Real.exp (-a) = 2 * Real.cosh a := by rw [Real.cosh_eq]; ring
  rw [s2, c1, abs_mul, abs_two, Real.abs_sinh] at rhs
  have ab : |2 * a| = 2 * |a| := by rw [abs_mul, abs_two]
  have aa : |a| = |(m:ℝ)| * w := by rw [ha, abs_mul, abs_of_pos hw]
  have sa : Real.sinh |2 * a| = 2 * Real.sinh |a| * Real.cosh a := by
    rw [ab, Real.sinh_two_mul, Real.cosh_abs]
  have rhs' : ‖c‖ * (2 * (2 * Real.sinh |a| * Real.cosh a)) ≤ 2 * Real.cosh a * (2 * N) := by
    rw [← sa]
    exact rhs
  have hs : 0 < Real.sinh |a| := by
    rw [Real.sinh_pos_iff, aa]
    have : (0:ℝ) < |(m:ℝ)| := by rw [abs_pos]; exact_mod_cast hm
    positivity
  rw [← aa, le_div_iff₀ hs]
  have hch := Real.cosh_pos a
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 4 * Real.cosh a by positivity)
  linarith

/-- Elementary: `1/sinh x ≤ 2 e^{-x} / (1 - e^{-2})` for `x ≥ 1`. -/
lemma inv_sinh_le (x : ℝ) (hx : 1 ≤ x) :
    (Real.sinh x)⁻¹ ≤ 2 * Real.exp (-x) / (1 - Real.exp (-2)) := by
  have h1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
  have h2 : Real.exp (-x) * Real.exp (-x) ≤ Real.exp (-2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [inv_le_iff_one_le_mul₀ hs, div_mul_eq_mul_div, le_div_iff₀ (by linarith), Real.sinh_eq]
  have e : 2 * Real.exp (-x) * ((Real.exp x - Real.exp (-x)) / 2)
      = 1 - Real.exp (-x) * Real.exp (-x) := by
    linear_combination h3
  rw [e]; linarith

/-- `Σ_{q ∈ ℤ, q odd} e^{-x|q|} = 2 e^{-x} / (1 - e^{-2x})`. -/
lemma odd_sum (x : ℝ) (hx : 0 < x) :
    HasSum (fun q : ℤ => if Odd q then Real.exp (-(x * |(q:ℝ)|)) else 0)
      (2 * (Real.exp (-x) / (1 - Real.exp (-(2 * x))))) := by
  have r1 : Real.exp (-(2 * x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have g : HasSum (fun k : ℕ => Real.exp (-x) * Real.exp (-(2 * x)) ^ k)
      (Real.exp (-x) / (1 - Real.exp (-(2 * x)))) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le r1).mul_left _
  have term : ∀ k : ℕ, Real.exp (-x) * Real.exp (-(2 * x)) ^ k = Real.exp (-(x * (2 * k + 1))) := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp only [term] at g
  -- positive odd integers `2k+1` and negative ones `-(2k+1)`
  set f : ℤ → ℝ := fun q => if Odd q then Real.exp (-(x * |(q:ℝ)|)) else 0 with hf
  have i1 : Function.Injective (fun k : ℕ => (2 * k + 1 : ℤ)) := fun a b hab => by
    simp only at hab; omega
  have i2 : Function.Injective (fun k : ℕ => (-(2 * k + 1) : ℤ)) := fun a b hab => by
    simp only at hab; omega
  have p1 : HasSum (fun q : ℤ => if 0 < q then f q else 0)
      (Real.exp (-x) / (1 - Real.exp (-(2 * x)))) := by
    refine (i1.hasSum_iff ?_).mp ?_
    · intro q hq
      split_ifs with h0
      · simp only [hf]
        split_ifs with ho
        · obtain ⟨k, hk⟩ := ho
          exact absurd ⟨k.toNat, by simp only; omega⟩ hq
        · rfl
      · rfl
    · refine g.congr_fun fun k => ?_
      have o : Odd (2 * (k:ℤ) + 1) := ⟨k, rfl⟩
      have pos : (0:ℤ) < 2 * (k:ℤ) + 1 := by omega
      simp only [Function.comp, hf, if_pos o, if_pos pos]
      rw [abs_of_nonneg (by exact_mod_cast pos.le)]
      push_cast; rfl
  have p2 : HasSum (fun q : ℤ => if q < 0 then f q else 0)
      (Real.exp (-x) / (1 - Real.exp (-(2 * x)))) := by
    refine (i2.hasSum_iff ?_).mp ?_
    · intro q hq
      split_ifs with h0
      · simp only [hf]
        split_ifs with ho
        · obtain ⟨k, hk⟩ := ho
          exact absurd ⟨(-k - 1).toNat, by simp only; omega⟩ hq
        · rfl
      · rfl
    · refine g.congr_fun fun k => ?_
      have o : Odd (-(2 * (k:ℤ) + 1)) := Odd.neg ⟨k, rfl⟩
      have neg : -(2 * (k:ℤ) + 1) < 0 := by omega
      simp only [Function.comp, hf, if_pos o, if_pos neg]
      rw [abs_of_nonpos (by exact_mod_cast neg.le)]
      push_cast; rw [neg_neg]
  rw [two_mul]
  refine (p1.add p2).congr_fun fun q => ?_
  rcases lt_trichotomy q 0 with h0 | h0 | h0
  · simp [h0, not_lt.mpr h0.le]
  · subst h0; simp [hf]
  · simp [h0, not_lt.mpr h0.le]

/-- Sum of a character over `L` equally spaced points. -/
lemma char_sum (L : ℕ) (hL : 0 < L) (m : ℤ) :
    ∑ j ∈ range L, cexp (I * m * (2 * π * j / L)) = if (L:ℤ) ∣ m then (L:ℂ) else 0 := by
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set z : ℂ := cexp (2 * π * I / L) with hz
  have prim : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp L hL.ne'
  have e : ∀ j : ℕ, cexp (I * m * (2 * π * j / L)) = (z ^ m) ^ j := by
    intro j
    rw [hz, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1; ring
  simp only [e]
  split_ifs with hd
  · have : z ^ m = 1 := (prim.zpow_eq_one_iff_dvd m).mpr hd
    simp [this]
  · have ne : z ^ m ≠ 1 := fun h1 => hd ((prim.zpow_eq_one_iff_dvd m).mp h1)
    have pow : (z ^ m) ^ L = 1 := by
      rw [← zpow_natCast (z ^ m) L, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, prim.pow_eq_one,
        one_zpow]
    rw [geom_sum_eq ne, pow, sub_self, zero_div]

/-- `|Σ_{e^{ikL}=-1} F(k) - Σ_{e^{ikL}=1} F(k)| ≤ 11 L N e^{-Lw}` when `Lw ≥ 1`. -/
theorem momentum_sums (h : StripData F w N) (hw : 0 < w) (L : ℕ) (hLw : 1 ≤ L * w) :
    ‖∑ j ∈ range L, F ((2 * j + 1) * π / L : ℝ) - ∑ j ∈ range L, F (2 * π * j / L : ℝ)‖
      ≤ 11 * L * N * Real.exp (-(L * w)) := by
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp at hLw; linarith
    · exact h0
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hN : 0 ≤ N := (abs_nonneg _).trans (h.bound 0 (by simpa using hw.le))
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have real_im : ∀ x : ℝ, |(x:ℂ).im| ≤ w := fun x => by simpa using hw.le
  -- `F` on the circle
  have per : Function.Periodic (fun x : ℝ => F x) (2 * π) := by
    intro x; simp only; push_cast; exact h.per x (real_im x)
  have cont : Continuous (fun x : ℝ => F x) := by
    have := cont_line h 0 (by simpa using hw.le)
    simpa using this
  set f : C(AddCircle (2 * π), ℂ) := ⟨per.lift, continuous_coinduced_dom.mpr cont⟩ with hf
  have fx : ∀ x : ℝ, f (x : AddCircle (2 * π)) = F x := fun x => rfl
  have fc : ∀ m : ℤ, fourierCoeff f m = coef F m := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral f m 0, zero_add]
    unfold coef
    have e : ∀ x : ℝ, fourier (-m) (x : AddCircle (2 * π)) • f (x : AddCircle (2 * π))
        = F x * cexp (-(I * m * x)) := by
      intro x
      rw [fourier_coe_apply, fx, smul_eq_mul, mul_comm]
      congr 2
      push_cast
      have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    simp only [e]
    rw [Complex.real_smul]
    push_cast
    ring
  -- summability of the coefficients
  have summ : Summable (fourierCoeff f) := by
    rw [show fourierCoeff f = coef F from funext fc]
    have r1 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsw : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw
    have geo : Summable (fun n : ℕ => Real.exp (-w) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le r1
    have geoZ : Summable (fun m : ℤ => Real.exp (-w) ^ m.natAbs) :=
      Summable.of_nat_of_neg (by simpa using geo) (by simpa using geo)
    set C : ℝ := 2 * N / (1 - Real.exp (-(2 * w))) with hC
    have r2 : Real.exp (-(2 * w)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_norm_bounded_eventually (geoZ.mul_left C) ?_
    have : ∀ᶠ m : ℤ in Filter.cofinite, m ≠ 0 := Filter.eventually_cofinite_ne 0
    filter_upwards [this] with m hm
    refine (coef_bound h hw m hm).trans ?_
    set k := m.natAbs with hk
    have hk1 : 1 ≤ k := by omega
    have hmk : |(m:ℝ)| = k := by rw [hk, Nat.cast_natAbs]; push_cast; rfl
    rw [hmk]
    set x : ℝ := k * w with hx
    have hxw : w ≤ x := by
      rw [hx]
      have : (1:ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have pw : Real.exp (-w) ^ k = Real.exp (-x) := by
      rw [← Real.exp_nat_mul, hx]; congr 1; ring
    rw [pw, hC]
    have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
    rw [div_le_iff₀ hs, Real.sinh_eq]
    have e1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have e2 : Real.exp (-x) * Real.exp (-x) ≤ Real.exp (-(2 * w)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have e3 : 2 * N / (1 - Real.exp (-(2 * w))) * Real.exp (-x) * ((Real.exp x - Real.exp (-x)) / 2)
        = N * ((1 - Real.exp (-x) * Real.exp (-x)) / (1 - Real.exp (-(2 * w)))) := by
      have d : (1 - Real.exp (-(2 * w))) ≠ 0 := by linarith
      field_simp
      linear_combination N * e1
    rw [e3]
    have : 1 ≤ (1 - Real.exp (-x) * Real.exp (-x)) / (1 - Real.exp (-(2 * w))) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact le_mul_of_one_le_right hN this
  -- pointwise Fourier series
  have series : ∀ x : ℝ, HasSum (fun m : ℤ => coef F m * cexp (I * m * x)) (F x) := by
    intro x
    have := has_pointwise_sum_fourier_series_of_summable summ (x : AddCircle (2 * π))
    rw [fx] at this
    refine this.congr_fun fun m => ?_
    rw [fc, fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have S1 := hasSum_sum (s := range L) (fun j _ => series ((2 * j + 1) * π / L))
  have S0 := hasSum_sum (s := range L) (fun j _ => series (2 * π * j / L))
  have D := S1.sub S0
  set diff := ∑ j ∈ range L, F ((2 * j + 1) * π / L : ℝ) - ∑ j ∈ range L, F (2 * π * j / L : ℝ)
    with hdiff
  -- only multiples of `L` contribute
  have term : ∀ m : ℤ,
      (∑ j ∈ range L, coef F m * cexp (I * m * (((2 * j + 1) * π / L : ℝ) : ℂ)))
        - ∑ j ∈ range L, coef F m * cexp (I * m * ((2 * π * j / L : ℝ) : ℂ))
      = coef F m * (cexp (I * m * (π / L)) - 1) * if (L:ℤ) ∣ m then (L:ℂ) else 0 := by
    intro m
    have e1 : ∀ j : ℕ, cexp (I * m * (((2 * j + 1) * π / L : ℝ) : ℂ))
        = cexp (I * m * (π / L)) * cexp (I * m * (2 * π * j / L)) := by
      intro j
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e0 : ∀ j : ℕ, cexp (I * m * ((2 * π * j / L : ℝ) : ℂ)) = cexp (I * m * (2 * π * j / L)) := by
      intro j; congr 1; push_cast; ring
    simp only [e1, e0, ← mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, char_sum L hL]
    ring
  simp only [term] at D
  have inj : Function.Injective (fun q : ℤ => q * (L:ℤ)) :=
    mul_left_injective₀ (by exact_mod_cast hL.ne')
  have D' := (inj.hasSum_iff (fun m hm => by
    rw [if_neg, mul_zero]
    rintro ⟨q, hq⟩
    exact hm ⟨q, by simp only; rw [hq, mul_comm]⟩)).mpr D
  set x : ℝ := L * w with hx
  set K : ℝ := 2 * L * N * (2 / (1 - Real.exp (-2))) with hK
  have r2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - Real.exp (-2) := by linarith
    rw [hK]; positivity
  have bnd : ∀ q : ℤ, ‖((fun m => coef F m * (cexp (I * m * (π / L)) - 1)
        * if (L:ℤ) ∣ m then (L:ℂ) else 0) ∘ fun q : ℤ => q * (L:ℤ)) q‖
      ≤ K * (if Odd q then Real.exp (-(x * |(q:ℝ)|)) else 0) := by
    intro q
    have ph : cexp (I * ((q * (L:ℤ) : ℤ) : ℂ) * (π / L)) = (-1 : ℂ) ^ q := by
      rw [show I * ((q * (L:ℤ) : ℤ) : ℂ) * (π / L) = (q:ℂ) * (π * I) by
        have : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        push_cast; field_simp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    simp only [Function.comp, if_pos (Dvd.intro_left q rfl : (L:ℤ) ∣ q * L), ph]
    split_ifs with ho
    · have hq : q ≠ 0 := by
        rintro rfl; simp at ho
      have hqL : q * (L:ℤ) ≠ 0 := mul_ne_zero hq (by exact_mod_cast hL.ne')
      have cb := coef_bound h hw _ hqL
      have earg : |((q * (L:ℤ) : ℤ) : ℝ)| * w = x * |(q:ℝ)| := by
        rw [hx]; push_cast; rw [abs_mul, Nat.abs_cast]; ring
      rw [earg] at cb
      have hxq : 1 ≤ x * |(q:ℝ)| := by
        have : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
        nlinarith
      have is := inv_sinh_le _ hxq
      rw [ho.neg_one_zpow, show (-1 - 1 : ℂ) = -2 by ring, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_natCast]
      have c2 : ‖coef F (q * (L:ℤ))‖ ≤ N * (2 * Real.exp (-(x * |(q:ℝ)|)) / (1 - Real.exp (-2))) := by
        refine cb.trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left is hN
      have := mul_le_mul_of_nonneg_right c2 (show (0:ℝ) ≤ 2 * L by positivity)
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
      rw [hK]; ring
    · rw [Int.not_odd_iff_even] at ho
      rw [ho.neg_one_zpow, sub_self, mul_zero, zero_mul, norm_zero, mul_zero]
  have O := (odd_sum x (by linarith)).mul_left K
  have final := tsum_of_norm_bounded O bnd
  rw [D'.tsum_eq] at final
  refine final.trans ?_
  -- constants
  set t := Real.exp (-2) with ht
  have t0 : 0 < t := Real.exp_pos _
  have t1 : t ≤ 0.1354 := by
    have e2 : t = (Real.exp 1)⁻¹ * (Real.exp 1)⁻¹ := by
      rw [ht, ← Real.exp_neg, ← Real.exp_add]; norm_num
    have e3 : (Real.exp 1)⁻¹ ≤ 0.36788 := by
      rw [← Real.exp_neg]; exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    have e4 : 0 ≤ (Real.exp 1)⁻¹ := by positivity
    rw [e2]
    exact (mul_le_mul e3 e3 e4 (by norm_num)).trans (by norm_num)
  have tx : Real.exp (-(2 * x)) ≤ t := Real.exp_le_exp.mpr (by linarith)
  have d0 : 0 < 1 - t := by linarith
  have q1 : Real.exp (-x) / (1 - Real.exp (-(2 * x))) ≤ Real.exp (-x) / (1 - t) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le d0 (by linarith)
  have step : K * (2 * (Real.exp (-x) / (1 - Real.exp (-(2 * x)))))
      ≤ K * (2 * (Real.exp (-x) / (1 - t))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 (by norm_num)) hK0
  refine step.trans ?_
  have e : K * (2 * (Real.exp (-x) / (1 - t))) = (8 / (1 - t) ^ 2) * (L * N * Real.exp (-x)) := by
    rw [hK]; field_simp; ring
  have c : 8 / (1 - t) ^ 2 ≤ 11 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.8646) (show (0.8646:ℝ) ≤ 1 - t by linarith) 2
    nlinarith
  rw [e]
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
  ring

/-- The endpoint modes: `|ln |1 + e^{-4N - 4iΘ}|| ≤ 2 e^{-4N}` for `N ≥ 1`. -/
theorem endpoint_modes (N Θ : ℝ) (hN : 1 ≤ N) :
    |Real.log ‖1 + cexp (-(4 * N) - 4 * Θ * I)‖| ≤ 2 * Real.exp (-(4 * N)) := by
  set t := Real.exp (-(4 * N)) with ht
  have t0 : 0 < t := Real.exp_pos _
  have nz : ‖cexp (-(4 * N) - 4 * Θ * I)‖ = t := by
    rw [Complex.norm_exp]; congr 1; simp
  have t1 : t ≤ 1 / 2 := by
    have : t ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    exact this.trans (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
  set u := ‖1 + cexp (-(4 * N) - 4 * Θ * I)‖ with hu
  have up : u ≤ 1 + t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, nz]
  have lo : 1 - t ≤ u := by
    have := norm_sub_norm_le (1:ℂ) (-cexp (-(4 * N) - 4 * Θ * I))
    rwa [sub_neg_eq_add, norm_one, norm_neg, nz] at this
  have u0 : 0 < u := by linarith
  have a := Real.log_le_sub_one_of_pos u0
  have b := Real.one_sub_inv_le_log_of_pos u0
  rw [abs_le]
  refine ⟨le_trans ?_ b, by linarith⟩
  have : u⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀ u0]
    have := mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ 1 + 2 * t by linarith)
    nlinarith
  linarith

#print axioms coef_bound
#print axioms momentum_sums
#print axioms endpoint_modes

end
