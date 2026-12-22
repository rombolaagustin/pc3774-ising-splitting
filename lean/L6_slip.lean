import Mathlib

/-!
Conclusions of 7.5 and 7.6 in real numbers.
`Zp = Z₊`, `Zm = Z₋`, `r = e^{-ιL/8}`, `q = 2^{L/2} e^{-N·gap}`.
-/

open Real

/-- 7.5: `2η + r ≤ p/2` suffices. -/
theorem sum_step (Zp Zm p η r : ℝ) (hZp : 0 ≤ Zp) (hr : 0 ≤ r) (hr1 : r < 1)
    (hp : 0 ≤ p) (hsmall : 2 * η + r ≤ p / 2)
    (h : (p - 2 * η) * Zp - r * Zm ≤ Zp - Zm) : Zm ≤ (1 - p / 2) * Zp := by
  have h1 : (1 - r) * Zm ≤ (1 - p + 2 * η) * Zp := by linarith
  have h2 : (1 - p + 2 * η) * Zp ≤ (1 - r) * ((1 - p / 2) * Zp) := by
    have c : 1 - p + 2 * η ≤ (1 - r) * (1 - p / 2) := by
      have := mul_nonneg hr hp
      linarith
    have := mul_le_mul_of_nonneg_right c hZp
    linarith
  exact le_of_mul_le_mul_left (h1.trans h2) (by linarith)

/-- 7.6: `N (E₋ - E₊) ≥ p/4`. -/
theorem energy_gap_step (Zp Zm p q N Em Ep : ℝ) (hp2 : p ≤ 2) (hq0 : 0 ≤ q)
    (hq : q ≤ p / 4) (hZm : exp (-(N * Em)) ≤ Zm) (hZp : Zp ≤ exp (-(N * Ep)) * (1 + q))
    (h : Zm ≤ (1 - p / 2) * Zp) : p / 4 ≤ N * (Em - Ep) := by
  have h1 : exp (-(N * Em)) ≤ (1 - p / 2) * (1 + q) * exp (-(N * Ep)) := by
    refine hZm.trans (h.trans ?_)
    have := mul_le_mul_of_nonneg_left hZp (show (0:ℝ) ≤ 1 - p / 2 by linarith)
    linarith
  have hp : 0 ≤ p := by linarith
  have h2 : (1 - p / 2) * (1 + q) ≤ exp (-(p / 4)) := by
    have a := add_one_le_exp (-(p / 4))
    have b := mul_le_mul_of_nonneg_left (show 1 + q ≤ 1 + p / 4 by linarith)
      (show (0:ℝ) ≤ 1 - p / 2 by linarith)
    nlinarith [sq_nonneg p]
  have h3 : exp (-(N * Em)) ≤ exp (-(p / 4) + -(N * Ep)) := by
    rw [exp_add]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  have := exp_le_exp.mp h3
  linarith

/-- With `p ≥ ½ e^{-C₅ S₀}` this gives `δ ≥ e^{-C₅ S₀} / (8N)`. -/
theorem delta_lower (p N δ C S : ℝ) (hN : 0 < N) (h1 : p / 4 ≤ N * δ)
    (hp : (1 / 2) * exp (-(C * S)) ≤ p) : exp (-(C * S)) / (8 * N) ≤ δ := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Hölder step of 7.2 / 7.4: `Z(N-k) ≤ Z(N) e^{kE + k (ln d)/N}`; used in the text with `k = 2`,
`d = 2^{L/2}`. -/
theorem holder_step {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) (E N : ℝ)
    (hN : 2 < N) (hE : ∃ i, lam i = E) :
    ∑ i, exp (-((N - 2) * lam i))
      ≤ (∑ i, exp (-(N * lam i))) * exp (2 * E + 2 * log (Fintype.card ι) / N) := by
  set Z := ∑ i, exp (-(N * lam i)) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have hd : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by linarith
  set s := N / (N - 2) with hs
  have hN2 : 0 < N - 2 := by linarith
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hN2]; linarith
  have H := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
    (f := fun i => exp (-((N - 2) * lam i))) hs1
  have e1 : ∀ i, |exp (-((N - 2) * lam i))| ^ s = exp (-(N * lam i)) := by
    intro i
    rw [abs_of_pos (exp_pos _), ← exp_mul]
    congr 1
    rw [hs]; field_simp
  have e2 : ∀ i, |exp (-((N - 2) * lam i))| = exp (-((N - 2) * lam i)) :=
    fun i => abs_of_pos (exp_pos _)
  simp only [e1] at H
  simp only [e2, Finset.card_univ, ← hZ] at H
  set Y := ∑ i, exp (-((N - 2) * lam i)) with hY
  have hY0 : 0 < Y := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have L := log_le_log (by positivity) H
  rw [log_rpow hY0, log_mul (by positivity) hZ0.ne', log_rpow hd] at L
  obtain ⟨i0, hi0⟩ := hE
  have hZE : -(N * E) ≤ log Z := by
    rw [← hi0, le_log_iff_exp_le hZ0]
    exact Finset.single_le_sum (f := fun i => exp (-(N * lam i)))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ i0)
  have hlog : log Y ≤ log Z + (2 * E + 2 * log (Fintype.card ι) / N) := by
    have es : s - 1 = 2 / (N - 2) := by rw [hs]; field_simp; ring
    rw [es, hs] at L
    have L2 := mul_le_mul_of_nonneg_left L hN2.le
    have a1 : (N - 2) * (N / (N - 2) * log Y) = N * log Y := by field_simp
    have a2 : (N - 2) * (2 / (N - 2) * log (Fintype.card ι) + log Z)
        = 2 * log (Fintype.card ι) + (N - 2) * log Z := by field_simp
    rw [a1, a2] at L2
    refine le_of_mul_le_mul_left ?_ hN0
    have a3 : N * (log Z + (2 * E + 2 * log (Fintype.card ι) / N))
        = N * log Z + 2 * N * E + 2 * log (Fintype.card ι) := by field_simp; ring
    rw [a3]
    linarith
  have := exp_le_exp.mpr hlog
  rwa [exp_log hY0, exp_add, exp_log hZ0] at this

#print axioms sum_step
#print axioms energy_gap_step
#print axioms delta_lower
#print axioms holder_step
