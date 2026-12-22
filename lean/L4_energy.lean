import Mathlib

/-!
Elementary steps of Section 5 (energy bound).
-/

open Real Finset

/-- `|e^{-u} - e^{-v}| ≤ |u - v| · max(e^{-u}, e^{-v})`. -/
theorem exp_neg_diff (u v : ℝ) :
    |exp (-u) - exp (-v)| ≤ |u - v| * max (exp (-u)) (exp (-v)) := by
  have key : ∀ u v : ℝ, u ≤ v → |exp (-u) - exp (-v)| ≤ |u - v| * max (exp (-u)) (exp (-v)) := by
    intro u v huv
    have h1 : exp (-v) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    rw [max_eq_left h1, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 := add_one_le_exp (-(v - u))
    have h3 : exp (-v) = exp (-u) * exp (-(v - u)) := by rw [← exp_add]; congr 1; ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 (exp_pos (-u)).le]
  rcases le_total u v with h | h
  · exact key u v h
  · have := key v u h
    rwa [abs_sub_comm, abs_sub_comm v u, max_comm] at this

/-- `(u - u')² ≤ (a/L)² (32 M² + 128)` for `M' = M, M+4, M-4`. -/
theorem sq_diff_bound (a L M M' : ℝ) (hM : M' = M ∨ M' = M + 4 ∨ M' = M - 4) :
    (a * M ^ 2 / (2 * L) - a * M' ^ 2 / (2 * L)) ^ 2 ≤ (a / L) ^ 2 * (32 * M ^ 2 + 128) := by
  have e : (a * M ^ 2 / (2 * L) - a * M' ^ 2 / (2 * L)) ^ 2
      = (a / L) ^ 2 * ((M ^ 2 - M' ^ 2) ^ 2 / 4) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases hM with rfl | rfl | rfl
  · simp; positivity
  · nlinarith [sq_nonneg (M - 2)]
  · nlinarith [sq_nonneg (M + 2)]

/-- Central binomial lower bound `C(2n,n)² · 4n ≥ 16ⁿ`. -/
lemma centralBinom_sq (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2)
        = 16 * (2 * n + 1) ^ 2 * (Nat.centralBinom n) ^ 2 := by
      have e : (n + 1) * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2)
          = 4 * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
      rw [e, h]; ring
    refine Nat.le_of_mul_le_mul_left (c := (n + 1) * n) ?_ (by positivity)
    have e2 : (n + 1) * n * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2)
        = 4 * (2 * n + 1) ^ 2 * (4 * n * (Nat.centralBinom n) ^ 2) := by
      have : (n + 1) * n * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2)
          = n * ((n + 1) * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2)) := by ring
      rw [this, key]; ring
    rw [e2, pow_succ]
    have h1 : (n + 1) * n * 16 ≤ 4 * (2 * n + 1) ^ 2 := by nlinarith
    calc (n + 1) * n * (16 ^ n * 16) = ((n + 1) * n * 16) * 16 ^ n := by ring
      _ ≤ (4 * (2 * n + 1) ^ 2) * (4 * n * (Nat.centralBinom n) ^ 2) := Nat.mul_le_mul h1 ih

lemma choose_half (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ) ^ n ≤ 2 * √(n : ℝ) * ((2 * n).choose n : ℝ) := by
  have h := centralBinom_sq n hn
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (16 : ℝ) ^ n ≤ 4 * n * ((2 * n).choose n : ℝ) ^ 2 := by exact_mod_cast h
  have e : (2 * √(n : ℝ) * ((2 * n).choose n : ℝ)) ^ 2 = 4 * n * ((2 * n).choose n : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n)]; ring
  have e2 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [e, e2]; exact h'

/-- `P(M = 0) = 2 C(L, L/2) / 2^L ≥ 1/√L`, for even `L ≥ 2`. -/
theorem prob_M_zero (L : ℕ) (hL : 2 ≤ L) (he : Even L) :
    1 / √(L : ℝ) ≤ 2 * (L.choose (L / 2) : ℝ) / 2 ^ L := by
  obtain ⟨n, rfl⟩ := he
  have hn : 1 ≤ n := by omega
  have h2 : (n + n) / 2 = n := by omega
  have h3 : n + n = 2 * n := by omega
  rw [h2, h3]
  have h := choose_half n hn
  have e4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hs : √(n : ℝ) ≤ √((2 * n : ℕ) : ℝ) := sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ 2 * n))
  have hpos : 0 < √((2 * n : ℕ) : ℝ) := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * n))
  rw [e4, div_le_div_iff₀ hpos (by positivity), one_mul]
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ 2 * ((2 * n).choose n : ℝ) by positivity)
  linarith

/-- `P(|M| = 2) = 4 C(L, L/2+1) / 2^L ≥ 1/√L`, for even `L ≥ 4`. -/
theorem prob_M_two (L : ℕ) (hL : 4 ≤ L) (he : Even L) :
    1 / √(L : ℝ) ≤ 4 * (L.choose (L / 2 + 1) : ℝ) / 2 ^ L := by
  refine (prob_M_zero L (by omega) he).trans ?_
  gcongr ?_ / _
  obtain ⟨n, rfl⟩ := he
  have h2 : (n + n) / 2 = n := by omega
  rw [h2]
  have key := Nat.choose_succ_right_eq (n + n) n
  have h4 : n + n - n = n := by omega
  rw [h4] at key
  have hc : (n + n).choose n ≤ 2 * (n + n).choose (n + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    calc n * (n + n).choose n = (n + n).choose (n + 1) * (n + 1) := by rw [key, mul_comm]
      _ ≤ (n + n).choose (n + 1) * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = n * (2 * (n + n).choose (n + 1)) := by ring
  have : ((n + n).choose n : ℝ) ≤ 2 * ((n + n).choose (n + 1) : ℝ) := by exact_mod_cast hc
  linarith

/-- The final inequality of Section 5, with `a = √κ / 7`. -/
theorem energy_final (κ L : ℝ) (hL : 4 ≤ L) (hκ : 0 < κ) (hκL : κ ≤ L ^ 2) :
    32 * (√κ / 7) * log L + 128 * (√κ / 7) ^ 2 / L + κ / (√κ / 7) * log L
      ≤ 28 * √κ * log L := by
  have hs : 0 < √κ := sqrt_pos.mpr hκ
  have hsq : √κ ^ 2 = κ := sq_sqrt hκ.le
  have hsL : √κ ≤ L := by
    have := sqrt_le_sqrt hκL
    rwa [sqrt_sq (by linarith)] at this
  have hlog : 1 ≤ log L := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have e1 : κ / (√κ / 7) = 7 * √κ := by
    field_simp; rw [hsq]
  have e2 : 128 * (√κ / 7) ^ 2 / L ≤ (128 / 49) * √κ := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hsL hs.le
    nlinarith
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hlog hs.le]

/-! The remaining steps of Proposition 3 for an arbitrary finite configuration space. -/

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- One bond: `τ` flips two neighbouring spins and `g = exp(-a M²/(2L))`. -/
theorem bond_bound (a L : ℝ) (M : Ω → ℝ) (τ : Equiv.Perm Ω)
    (hτ : ∀ s, M (τ s) = M s ∨ M (τ s) = M s + 4 ∨ M (τ s) = M s - 4) :
    (1 / 2) * ∑ s, (exp (-(a * M s ^ 2 / (2 * L))) - exp (-(a * M (τ s) ^ 2 / (2 * L)))) ^ 2
      ≤ (a / L) ^ 2 * ∑ s, exp (-(a * M s ^ 2 / (2 * L))) ^ 2 * (32 * M s ^ 2 + 128) := by
  set g : Ω → ℝ := fun s => exp (-(a * M s ^ 2 / (2 * L))) with hg
  change (1 / 2) * ∑ s, (g s - g (τ s)) ^ 2 ≤ (a / L) ^ 2 * ∑ s, g s ^ 2 * (32 * M s ^ 2 + 128)
  have pt : ∀ s, (g s - g (τ s)) ^ 2 ≤ (a / L) ^ 2 * (g s ^ 2 * (32 * M s ^ 2 + 128))
      + (a / L) ^ 2 * (g (τ s) ^ 2 * (32 * M (τ s) ^ 2 + 128)) := by
    intro s
    have h1 := exp_neg_diff (a * M s ^ 2 / (2 * L)) (a * M (τ s) ^ 2 / (2 * L))
    have h2 := sq_diff_bound a L (M s) (M (τ s)) (hτ s)
    have h3 := sq_diff_bound a L (M (τ s)) (M s) (by
      rcases hτ s with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (by rw [h]; ring))
      · exact Or.inr (Or.inl (by rw [h]; ring)))
    have h4 : (a * M (τ s) ^ 2 / (2 * L) - a * M s ^ 2 / (2 * L)) ^ 2
        = (a * M s ^ 2 / (2 * L) - a * M (τ s) ^ 2 / (2 * L)) ^ 2 := by ring
    rw [h4] at h3
    have h5 : (g s - g (τ s)) ^ 2
        ≤ (a * M s ^ 2 / (2 * L) - a * M (τ s) ^ 2 / (2 * L)) ^ 2 * max (g s) (g (τ s)) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow, sq_abs] at this
    refine h5.trans ?_
    rcases le_total (g s) (g (τ s)) with h | h
    · rw [max_eq_right h]
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (g (τ s)))
      have p : 0 ≤ (a / L) ^ 2 * (g s ^ 2 * (32 * M s ^ 2 + 128)) := by positivity
      nlinarith
    · rw [max_eq_left h]
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (g s))
      have p : 0 ≤ (a / L) ^ 2 * (g (τ s) ^ 2 * (32 * M (τ s) ^ 2 + 128)) := by positivity
      nlinarith
  have := Finset.sum_le_sum (s := Finset.univ) (fun s _ => pt s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Equiv.sum_comp τ (fun s => g s ^ 2 * (32 * M s ^ 2 + 128))] at this
  linarith

/-- Concavity step: `a · ⟨X⟩_a ≤ y(a) = -ln E[exp(-a X)]` (uniform measure on `Ω`). -/
theorem tilted_mean_le (a : ℝ) (X : Ω → ℝ) :
    a * ((∑ s, X s * exp (-(a * X s))) / ∑ s, exp (-(a * X s)))
      ≤ -log ((∑ s, exp (-(a * X s))) / Fintype.card Ω) := by
  set Z := ∑ s, exp (-(a * X s)) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have J := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun s => exp (-(a * X s)) / Z)
    (p := fun s => a * X s) (fun s _ => by positivity)
    (by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at J
  have r : ∑ s, exp (-(a * X s)) / Z * exp (a * X s) = Fintype.card Ω / Z := by
    have : ∀ s, exp (-(a * X s)) / Z * exp (a * X s) = 1 / Z := by
      intro s
      rw [div_mul_eq_mul_div, ← exp_add, neg_add_cancel, exp_zero]
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have l : ∑ s, exp (-(a * X s)) / Z * (a * X s) = a * ((∑ s, X s * exp (-(a * X s))) / Z) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [r, l] at J
  have := (le_log_iff_exp_le (by positivity)).mpr J
  rwa [← log_inv, inv_div]

/-- `y(a) ≤ ½ ln L + a x₀` if the value `x₀` of `X` has probability at least `L^(-1/2)`. -/
theorem y_le (a L x₀ : ℝ) (hL : 0 < L) (X : Ω → ℝ) [DecidableEq ℝ]
    (hp : 1 / √L ≤ ((univ.filter (fun s => X s = x₀)).card : ℝ) / Fintype.card Ω) :
    -log ((∑ s, exp (-(a * X s))) / Fintype.card Ω) ≤ (1 / 2) * log L + a * x₀ := by
  set F := univ.filter (fun s => X s = x₀) with hF
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : (F.card : ℝ) * exp (-(a * x₀)) ≤ ∑ s, exp (-(a * X s)) := by
    have : ∑ s ∈ F, exp (-(a * X s)) = F.card * exp (-(a * x₀)) := by
      rw [Finset.sum_congr rfl (g := fun _ => exp (-(a * x₀)))
        (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, nsmul_eq_mul]
    rw [← this]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => (exp_pos _).le)
  have h2 : (1 / √L) * exp (-(a * x₀)) ≤ (∑ s, exp (-(a * X s))) / Fintype.card Ω := by
    refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hc.le
  have h3 := log_le_log (by positivity) h2
  rw [log_mul (by positivity) (exp_pos _).ne', one_div, log_inv, log_exp, log_sqrt hL.le] at h3
  linarith

/-- Both cases give `y(a) ≤ ln L` when `L ≥ 4` and `a ≤ L/7`. -/
theorem y_cases (a L : ℝ) (hL : 4 ≤ L) (haL : a ≤ L / 7) :
    (1 / 2) * log L ≤ log L ∧ (1 / 2) * log L + a * (4 / L) ≤ log L := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h5 : log 4 ≤ log L := log_le_log (by norm_num) hL
  have h6 := log_two_gt_d9
  have h7 : a * (4 / L) ≤ 4 / 7 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  constructor <;> linarith

#print axioms exp_neg_diff
#print axioms sq_diff_bound
#print axioms prob_M_zero
#print axioms prob_M_two
#print axioms energy_final
#print axioms bond_bound
#print axioms tilted_mean_le
#print axioms y_le
#print axioms y_cases
