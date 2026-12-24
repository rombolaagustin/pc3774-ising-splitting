import Mathlib

/-!
# Finite-size version of Theorem A (stretched-exponential upper bound on the splitting)

Part 1: abstract setting (a real symmetric matrix over a finite type, a "number of down
spins" function `N`, a spin-flip map `S`).
Part 2: the explicit-constant theorems.
Part 3: the concrete periodic chain `H = -∑ Z_j Z_{j+1} + λ ∑_{i≠j} f(d_ij) X_i X_j`.
Part 4: the gap hypothesis follows from a spectral gap; the hypotheses are not contradictory.

Parts 1 to 4 are Proposition 2 (splitting from gap and order). Parts 5 to 9 are Proposition 1
(order from the gap) and Theorem A with the hypotheses of the paper only:

Part 5: Step A, `V ≥ -b L` for a convex profile.
Part 6: Step B, the bulk gap of the full Hamiltonian gives the gap in each sector.
Part 7: Steps C and D, the gap and weak coupling give the order.
Part 8: Proposition 1 and Theorem A (the order property is no longer assumed).
Part 9: the hypotheses can be satisfied.
Part 10: the same upper bounds for the ring with chord distance.
-/

open Finset Matrix

namespace IsingSplitting

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `φ` has parity `s` under the spin flip `S`. -/
def InSector (S : ι → ι) (s : ℝ) (φ : ι → ℝ) : Prop := ∀ a, φ (S a) = s * φ a

/-- `ψ` is a normalized real eigenvector with energy `E` in the sector `s`, and inside that
sector the quadratic form of `H - E` is at least `g` on the orthogonal complement of `ψ`. -/
structure IsSectorGround (H : Matrix ι ι ℝ) (S : ι → ι) (s E g : ℝ) (ψ : ι → ℝ) : Prop where
  sector : InSector S s ψ
  norm_one : ψ ⬝ᵥ ψ = 1
  eigen : H *ᵥ ψ = E • ψ
  gap : ∀ φ : ι → ℝ, InSector S s φ →
    g * (φ ⬝ᵥ φ - (ψ ⬝ᵥ φ) ^ 2) ≤ φ ⬝ᵥ (H *ᵥ φ) - E * (φ ⬝ᵥ φ)

/-- Structural facts about the Hamiltonian that the argument uses. `2 * M` is the number of
sites, `N a` the number of down spins of configuration `a`, `Λ` a bound on the absolute
off-diagonal row sums. -/
structure Admissible (H : Matrix ι ι ℝ) (S : ι → ι) (N : ι → ℕ) (M : ℕ) (Λ : ℝ) : Prop where
  symm : ∀ a b, H a b = H b a
  N_le : ∀ a, N a ≤ 2 * M
  N_flip : ∀ a, N (S a) = 2 * M - N a
  step : ∀ a b, a ≠ b → H a b ≠ 0 → N b ≤ N a + 2 ∧ N a ≤ N b + 2
  rowSum : ∀ a, ∑ b ∈ univ.erase a, |H a b| ≤ Λ

/-- `k = min N (2M - N)`. -/
def kk (N : ι → ℕ) (M : ℕ) (a : ι) : ℕ := min (N a) (2 * M - N a)

/-- Probability (weight `ψ²`) of the event `p`. -/
def prob (ψ : ι → ℝ) (p : ι → Prop) [DecidablePred p] : ℝ :=
  ∑ a ∈ univ.filter p, ψ a ^ 2

/-- Mean of `k` in the state `ψ`. -/
def kbar (N : ι → ℕ) (M : ℕ) (ψ : ι → ℝ) : ℝ := ∑ a, ψ a ^ 2 * (kk N M a : ℝ)

/-- Width of one layer. -/
noncomputable def ell (Λ g : ℝ) : ℕ := ⌈Real.sqrt (8 * Λ / g)⌉₊

/-- First layer. -/
noncomputable def n0 (N : ι → ℕ) (M : ℕ) (Λ g : ℝ) (ψ : ι → ℝ) : ℕ :=
  ⌈kbar N M ψ + 2 * Real.sqrt (Λ / g)⌉₊

omit [DecidableEq ι] in
lemma prob_nonneg (ψ : ι → ℝ) (p : ι → Prop) [DecidablePred p] : 0 ≤ prob ψ p :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma sum_sq_eq_dot (ψ : ι → ℝ) : ∑ a, ψ a ^ 2 = ψ ⬝ᵥ ψ := by
  simp [dotProduct, sq]

omit [DecidableEq ι] in
lemma prob_le_one {ψ : ι → ℝ} (h : ψ ⬝ᵥ ψ = 1) (p : ι → Prop) [DecidablePred p] :
    prob ψ p ≤ 1 := by
  rw [← h, ← sum_sq_eq_dot]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma prob_mono (ψ : ι → ℝ) {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : prob ψ p ≤ prob ψ q := by
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => sq_nonneg _
  simp only [mem_filter, mem_univ, true_and] at ha ⊢
  exact h a ha

/-! ### Lemma 1: the double commutator -/

omit [DecidableEq ι] in
/-- `⟨hψ, (H - E) hψ⟩ = -1/2 ∑ ψ_a ψ_b H_ab (h_a - h_b)²`. -/
theorem double_commutator (H : Matrix ι ι ℝ) (hsymm : ∀ a b, H a b = H b a) (E : ℝ)
    (ψ h : ι → ℝ) (heig : H *ᵥ ψ = E • ψ) :
    (h * ψ) ⬝ᵥ (H *ᵥ (h * ψ)) - E * ((h * ψ) ⬝ᵥ (h * ψ))
      = -(1 / 2) * ∑ a, ∑ b, ψ a * ψ b * H a b * (h a - h b) ^ 2 := by
  have he : ∀ a, ∑ b, H a b * ψ b = E * ψ a := fun a => by
    have := congrFun heig a
    simpa [mulVec, dotProduct] using this
  have h1 : ∑ a, ∑ b, ψ a * ψ b * H a b * h a ^ 2 = E * ((h * ψ) ⬝ᵥ (h * ψ)) := by
    simp only [dotProduct, Pi.mul_apply, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have : ∑ b, ψ a * ψ b * H a b * h a ^ 2 = ψ a * h a ^ 2 * ∑ b, H a b * ψ b := by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [this, he]; ring
  have h2 : ∑ a, ∑ b, ψ a * ψ b * H a b * h b ^ 2 = E * ((h * ψ) ⬝ᵥ (h * ψ)) := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hsymm b a]; ring
  have h3 : ∑ a, ∑ b, ψ a * ψ b * H a b * (h a * h b) = (h * ψ) ⬝ᵥ (H *ᵥ (h * ψ)) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have : ∑ a, ∑ b, ψ a * ψ b * H a b * (h a - h b) ^ 2
      = (∑ a, ∑ b, ψ a * ψ b * H a b * h a ^ 2)
        + (∑ a, ∑ b, ψ a * ψ b * H a b * h b ^ 2)
        - 2 * ∑ a, ∑ b, ψ a * ψ b * H a b * (h a * h b) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [this, h1, h2, h3]; ring

/-- Cost of a cut-off, inequality (1). `Z` is any set containing the "zone" and `D` bounds
the squared jump of `h` in one step. -/
theorem cutoff_cost (H : Matrix ι ι ℝ) (hsymm : ∀ a b, H a b = H b a) (E : ℝ)
    (ψ h : ι → ℝ) (heig : H *ᵥ ψ = E • ψ) (D Λ : ℝ) (hD : 0 ≤ D)
    (hrow : ∀ a, ∑ b ∈ univ.erase a, |H a b| ≤ Λ)
    (hstep : ∀ a b, a ≠ b → H a b ≠ 0 → (h a - h b) ^ 2 ≤ D)
    (Z : ι → Prop) [DecidablePred Z]
    (hzone : ∀ a b, H a b ≠ 0 → h a ≠ h b → Z a) :
    (h * ψ) ⬝ᵥ (H *ᵥ (h * ψ)) - E * ((h * ψ) ⬝ᵥ (h * ψ)) ≤ D / 2 * Λ * prob ψ Z := by
  rw [double_commutator H hsymm E ψ h heig]
  set w : ι → ι → ℝ := fun a b => |H a b| * (h a - h b) ^ 2 with hw
  have wsymm : ∀ a b, w a b = w b a := fun a b => by
    simp only [hw]; rw [hsymm a b]; ring
  have wnn : ∀ a b, 0 ≤ w a b := fun a b => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have step1 : ∀ a b, -(ψ a * ψ b * H a b * (h a - h b) ^ 2)
      ≤ (ψ a ^ 2 * w a b + ψ b ^ 2 * w a b) / 2 := by
    intro a b
    have e1 : -(ψ a * ψ b * H a b) ≤ |ψ a * ψ b| * |H a b| := by
      rw [← abs_mul]; exact neg_le_abs _
    have e2 : |ψ a * ψ b| ≤ (ψ a ^ 2 + ψ b ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (ψ a - ψ b), sq_nonneg (ψ a + ψ b)]
    have e3 : -(ψ a * ψ b * H a b) ≤ (ψ a ^ 2 + ψ b ^ 2) / 2 * |H a b| :=
      e1.trans (mul_le_mul_of_nonneg_right e2 (abs_nonneg _))
    have := mul_le_mul_of_nonneg_right e3 (sq_nonneg (h a - h b))
    simp only [hw]; nlinarith
  have hsum : ∑ a, ∑ b, -(ψ a * ψ b * H a b * (h a - h b) ^ 2)
      ≤ ∑ a, ψ a ^ 2 * ∑ b, w a b := by
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => step1 a b).trans_eq ?_
    have s2 : ∑ a, ∑ b, ψ b ^ 2 * w a b = ∑ a, ∑ b, ψ a ^ 2 * w a b := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [wsymm b a]
    simp only [← sum_div, sum_add_distrib]
    rw [s2]
    simp only [← mul_sum]
    ring
  have row : ∀ a, ∑ b, w a b ≤ if Z a then D * Λ else 0 := by
    intro a
    split_ifs with hz
    · have hd : ∑ b, w a b = ∑ b ∈ univ.erase a, w a b :=
        (sum_erase _ (by simp [hw])).symm
      rw [hd]
      have : ∑ b ∈ univ.erase a, w a b ≤ ∑ b ∈ univ.erase a, D * |H a b| := by
        refine sum_le_sum fun b hb => ?_
        have hab : a ≠ b := (ne_of_mem_erase hb).symm
        by_cases h0 : H a b = 0
        · simp [hw, h0]
        · simp only [hw]
          rw [mul_comm D]
          exact mul_le_mul_of_nonneg_left (hstep a b hab h0) (abs_nonneg _)
      refine this.trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow a) hD
    · refine le_of_eq (sum_eq_zero fun b _ => ?_)
      by_cases h0 : H a b = 0
      · simp [hw, h0]
      · by_cases h1 : h a = h b
        · simp [hw, h1]
        · exact absurd (hzone a b h0 h1) hz
  have fin : ∑ a, ψ a ^ 2 * ∑ b, w a b ≤ D * Λ * prob ψ Z := by
    unfold prob
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun a _ => ?_
    refine (mul_le_mul_of_nonneg_left (row a) (sq_nonneg _)).trans_eq ?_
    split_ifs <;> ring
  have := hsum.trans fin
  simp only [sum_neg_distrib] at this
  nlinarith [this]

/-! ### Lemma 2: variance and Chebyshev -/

section Ground

variable {H : Matrix ι ι ℝ} {S : ι → ι} {N : ι → ℕ} {M : ℕ} {Λ g s E : ℝ} {ψ : ι → ℝ}

lemma kk_flip (hA : Admissible H S N M Λ) (a : ι) : kk N M (S a) = kk N M a := by
  have h1 := hA.N_flip a
  have h2 := hA.N_le a
  simp only [kk]; omega

lemma kk_step (hA : Admissible H S N M Λ) {a b : ι} (hab : a ≠ b) (h0 : H a b ≠ 0) :
    kk N M b ≤ kk N M a + 2 ∧ kk N M a ≤ kk N M b + 2 := by
  have h1 := hA.step a b hab h0
  have h2 := hA.N_le a
  have h3 := hA.N_le b
  simp only [kk]; omega

omit [Fintype ι] [DecidableEq ι] in
lemma inSector_mul {h : ι → ℝ} (hh : ∀ a, h (S a) = h a) (hψ : InSector S s ψ) :
    InSector S s (h * ψ) := by
  intro a
  simp only [Pi.mul_apply, hh a, hψ a]; ring

omit [DecidableEq ι] in
lemma sum_var (hn : ψ ⬝ᵥ ψ = 1) :
    ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2
      = (∑ a, ψ a ^ 2 * (kk N M a : ℝ) ^ 2) - kbar N M ψ ^ 2 := by
  have hn' : ∑ a, ψ a ^ 2 = 1 := by rw [sum_sq_eq_dot, hn]
  have : ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2
      = (∑ a, ψ a ^ 2 * (kk N M a : ℝ) ^ 2)
        - 2 * kbar N M ψ * (∑ a, ψ a ^ 2 * (kk N M a : ℝ))
        + kbar N M ψ ^ 2 * ∑ a, ψ a ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this, hn', show ∑ a, ψ a ^ 2 * (kk N M a : ℝ) = kbar N M ψ from rfl]; ring

/-- `g · Var(k) ≤ 2Λ`. -/
theorem variance_bound (hA : Admissible H S N M Λ) (hΛ : 0 ≤ Λ)
    (hG : IsSectorGround H S s E g ψ) :
    g * ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2 ≤ 2 * Λ := by
  set h : ι → ℝ := fun a => (kk N M a : ℝ) with hh
  have hsec : InSector S s (h * ψ) :=
    inSector_mul (fun a => by simp [hh, kk_flip hA]) hG.sector
  have hgap := hG.gap _ hsec
  have hcost := cutoff_cost H hA.symm E ψ h hG.eigen 4 Λ (by norm_num) hA.rowSum
    (fun a b hab h0 => by
      obtain ⟨h1, h2⟩ := kk_step hA hab h0
      have h1' : (kk N M b : ℝ) ≤ (kk N M a : ℝ) + 2 := by exact_mod_cast h1
      have h2' : (kk N M a : ℝ) ≤ (kk N M b : ℝ) + 2 := by exact_mod_cast h2
      simp only [hh]; nlinarith)
    (fun _ => True) (fun _ _ _ _ => trivial)
  have e1 : (h * ψ) ⬝ᵥ (h * ψ) = ∑ a, ψ a ^ 2 * (kk N M a : ℝ) ^ 2 := by
    simp only [dotProduct, Pi.mul_apply, hh]
    exact sum_congr rfl fun a _ => by ring
  have e2 : ψ ⬝ᵥ (h * ψ) = kbar N M ψ := by
    simp only [dotProduct, Pi.mul_apply, hh, kbar]
    exact sum_congr rfl fun a _ => by ring
  rw [sum_var hG.norm_one, ← e1, ← e2]
  have hp : prob ψ (fun _ => True) ≤ 1 := prob_le_one hG.norm_one _
  have : 4 / 2 * Λ * prob ψ (fun _ => True) ≤ 2 * Λ := by nlinarith
  exact hgap.trans (hcost.trans this)

/-- Chebyshev: `P(k ≥ n₀) ≤ 1/2`. -/
theorem prob_n0_le_half (hA : Admissible H S N M Λ) (hΛ : 0 < Λ) (hg : 0 < g)
    (hG : IsSectorGround H S s E g ψ) :
    prob ψ (fun a => n0 N M Λ g ψ ≤ kk N M a) ≤ 1 / 2 := by
  have hv := variance_bound hA hΛ.le hG
  set V := ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2 with hV
  have key : prob ψ (fun a => n0 N M Λ g ψ ≤ kk N M a) * (4 * (Λ / g)) ≤ V := by
    unfold prob
    rw [sum_mul, sum_filter, hV]
    refine sum_le_sum fun a _ => ?_
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : kbar N M ψ + 2 * Real.sqrt (Λ / g) ≤ (kk N M a : ℝ) := by
        have := Nat.ceil_le.mp h
        exact this
      have hsq : Real.sqrt (Λ / g) ^ 2 = Λ / g := Real.sq_sqrt (div_nonneg hΛ.le hg.le)
      have h0 := Real.sqrt_nonneg (Λ / g)
      nlinarith
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : V ≤ 2 * (Λ / g) := by
    rw [show 2 * (Λ / g) = 2 * Λ / g by ring, le_div_iff₀ hg, mul_comm]; exact hv
  have hpos : 0 < Λ / g := div_pos hΛ hg
  nlinarith

/-! ### Lemma 3: layers -/

/-- One layer at least halves the probability: `P(k ≥ n+ℓ) ≤ P(k ≥ n-2)/2`. -/
theorem layer_step (hA : Admissible H S N M Λ) (hΛ : 0 < Λ) (hg : 0 < g)
    (hG : IsSectorGround H S s E g ψ) (n : ℕ) (hn : n0 N M Λ g ψ ≤ n) :
    prob ψ (fun a => n + ell Λ g ≤ kk N M a)
      ≤ 1 / 2 * prob ψ (fun a => n ≤ kk N M a + 2) := by
  set l := ell Λ g with hl
  have h8 : 0 < 8 * Λ / g := div_pos (by linarith) hg
  have hlpos : (0 : ℝ) < l := by
    have : 0 < l := by
      rw [hl, ell, Nat.ceil_pos]; exact Real.sqrt_pos.mpr h8
    exact_mod_cast this
  have hlsq : 8 * Λ / g ≤ (l : ℝ) ^ 2 := by
    have h1 : Real.sqrt (8 * Λ / g) ≤ (l : ℝ) := Nat.le_ceil _
    have h2 := Real.sq_sqrt h8.le
    have h3 := Real.sqrt_nonneg (8 * Λ / g)
    nlinarith
  set h : ι → ℝ := fun a => min 1 (max 0 (((kk N M a : ℝ) - n) / l)) with hh
  have h_nonneg : ∀ a, 0 ≤ h a := fun a => le_min (by norm_num) (le_max_left _ _)
  have h_zero : ∀ a, kk N M a ≤ n → h a = 0 := by
    intro a ha
    have : ((kk N M a : ℝ) - n) / l ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by
        have : (kk N M a : ℝ) ≤ n := by exact_mod_cast ha
        linarith) hlpos.le
    simp only [hh, max_eq_left this]; norm_num
  have h_one : ∀ a, n + l ≤ kk N M a → h a = 1 := by
    intro a ha
    have : 1 ≤ ((kk N M a : ℝ) - n) / l := by
      rw [le_div_iff₀ hlpos]
      have : (n : ℝ) + l ≤ kk N M a := by exact_mod_cast ha
      linarith
    exact min_eq_left (this.trans (le_max_right _ _))
  have hsec : InSector S s (h * ψ) :=
    inSector_mul (fun a => by simp [hh, kk_flip hA]) hG.sector
  have hgap := hG.gap _ hsec
  have hcost := cutoff_cost H hA.symm E ψ h hG.eigen (4 / (l : ℝ) ^ 2) Λ (by positivity)
    hA.rowSum
    (fun a b hab h0 => by
      obtain ⟨h1, h2⟩ := kk_step hA hab h0
      have h1' : (kk N M b : ℝ) ≤ (kk N M a : ℝ) + 2 := by exact_mod_cast h1
      have h2' : (kk N M a : ℝ) ≤ (kk N M b : ℝ) + 2 := by exact_mod_cast h2
      have habs : |h a - h b| ≤ 2 / l := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        rw [div_sub_div_same, abs_div, abs_of_pos hlpos]
        refine div_le_div_of_nonneg_right ?_ hlpos.le
        rw [abs_le]; constructor <;> linarith
      have hsq : |h a - h b| ^ 2 ≤ (2 / (l : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      ring)
    (fun a => n ≤ kk N M a + 2)
    (fun a b h0 hne => by
      by_contra hc
      have hab : a ≠ b := fun e => hne (by rw [e])
      obtain ⟨h1, _⟩ := kk_step hA hab h0
      exact hne (by rw [h_zero a (by omega), h_zero b (by omega)]))
  -- Cauchy-Schwarz
  have hcs : (ψ ⬝ᵥ (h * ψ)) ^ 2
      ≤ ((h * ψ) ⬝ᵥ (h * ψ)) * prob ψ (fun a => n ≤ kk N M a) := by
    have supp : ∀ a, ¬ n ≤ kk N M a → h a = 0 := fun a ha => h_zero a (by omega)
    have e1 : ψ ⬝ᵥ (h * ψ)
        = ∑ a ∈ univ.filter (fun a => n ≤ kk N M a), (h a * ψ a) * ψ a := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with c
      · simp only [Pi.mul_apply]; ring
      · simp [supp a c]
    have e2 : ∑ a ∈ univ.filter (fun a => n ≤ kk N M a), (h a * ψ a) ^ 2
        ≤ (h * ψ) ⬝ᵥ (h * ψ) := by
      rw [← sum_sq_eq_dot]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    rw [e1]
    refine (sum_mul_sq_le_sq_mul_sq _ (fun a => h a * ψ a) ψ).trans ?_
    exact mul_le_mul_of_nonneg_right e2 (prob_nonneg _ _)
  have hhalf : prob ψ (fun a => n ≤ kk N M a) ≤ 1 / 2 := by
    refine (prob_mono ψ fun a ha => ?_).trans (prob_n0_le_half hA hΛ hg hG)
    exact hn.trans ha
  have hlow : prob ψ (fun a => n + l ≤ kk N M a) ≤ (h * ψ) ⬝ᵥ (h * ψ) := by
    rw [← sum_sq_eq_dot]
    unfold prob
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs with c
    · simp [h_one a c]
    · exact sq_nonneg _
  set X := (h * ψ) ⬝ᵥ (h * ψ) with hX
  have hX0 : 0 ≤ X := by
    rw [hX, ← sum_sq_eq_dot]; exact sum_nonneg fun _ _ => sq_nonneg _
  set Q := prob ψ (fun a => n ≤ kk N M a + 2) with hQ
  have hQ0 : 0 ≤ Q := prob_nonneg _ _
  have h1 : g * (X / 2) ≤ 4 / (l : ℝ) ^ 2 / 2 * Λ * Q := by
    refine le_trans ?_ (hgap.trans hcost)
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    have : X * prob ψ (fun a => n ≤ kk N M a) ≤ X * (1 / 2) :=
      mul_le_mul_of_nonneg_left hhalf hX0
    linarith
  have h2 : 4 / (l : ℝ) ^ 2 / 2 * Λ * Q ≤ g * (Q / 4) := by
    have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have h3 : 8 * Λ ≤ g * (l : ℝ) ^ 2 := by
      rw [div_le_iff₀ hg] at hlsq; linarith
    rw [show 4 / (l : ℝ) ^ 2 / 2 * Λ * Q = (2 * Λ * Q) / (l : ℝ) ^ 2 by ring,
      div_le_iff₀ hl2]
    nlinarith [mul_le_mul_of_nonneg_right h3 hQ0]
  have h4 : X / 2 ≤ Q / 4 := le_of_mul_le_mul_left (h1.trans h2) hg
  linarith

/-- Iteration of `layer_step`. -/
theorem layers (hA : Admissible H S N M Λ) (hΛ : 0 < Λ) (hg : 0 < g)
    (hG : IsSectorGround H S s E g ψ) (m : ℕ) :
    prob ψ (fun a => n0 N M Λ g ψ + m * (ell Λ g + 2) ≤ kk N M a) ≤ (1 / 2) ^ (m + 1) := by
  induction m with
  | zero => simpa using prob_n0_le_half hA hΛ hg hG
  | succ m ih =>
    set n := n0 N M Λ g ψ + m * (ell Λ g + 2) + 2 with hn
    have hstep := layer_step hA hΛ hg hG n (by omega)
    have e : n0 N M Λ g ψ + (m + 1) * (ell Λ g + 2) = n + ell Λ g := by
      rw [hn]; ring
    have h1 : prob ψ (fun a => n0 N M Λ g ψ + (m + 1) * (ell Λ g + 2) ≤ kk N M a)
        ≤ prob ψ (fun a => n + ell Λ g ≤ kk N M a) :=
      prob_mono ψ fun a ha => e ▸ ha
    have h2 : prob ψ (fun a => n ≤ kk N M a + 2)
        ≤ prob ψ (fun a => n0 N M Λ g ψ + m * (ell Λ g + 2) ≤ kk N M a) :=
      prob_mono ψ fun a ha => by omega
    rw [pow_succ]
    linarith

/-! ### Lemma 4: the trial state -/

omit [DecidableEq ι] in
/-- A sector ground state gives the variational lower bound, so `E` is the lowest energy
of the sector. -/
theorem variational (hg : 0 ≤ g) (hG : IsSectorGround H S s E g ψ) (φ : ι → ℝ)
    (hφ : InSector S s φ) : E * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (H *ᵥ φ) := by
  have h1 := hG.gap φ hφ
  have h2 : (ψ ⬝ᵥ φ) ^ 2 ≤ φ ⬝ᵥ φ := by
    have := sum_mul_sq_le_sq_mul_sq univ ψ φ
    rw [sum_sq_eq_dot, sum_sq_eq_dot, hG.norm_one, one_mul] at this
    exact this
  nlinarith [mul_nonneg hg (sub_nonneg.mpr h2)]

/-- Step 4: `E' - E ≤ Λ · P(k ≥ M - 4)`, with `E'` the energy of the other sector. -/
theorem trial_state (hA : Admissible H S N M Λ) (hΛ : 0 < Λ) (hg : 0 < g)
    (hG : IsSectorGround H S s E g ψ) {E' : ℝ} {ψ' : ι → ℝ}
    (hG' : IsSectorGround H S (-s) E' g ψ') (hM : n0 N M Λ g ψ + 1 ≤ M) :
    E' - E ≤ Λ * prob ψ (fun a => M ≤ kk N M a + 4) := by
  set η : ι → ℝ := fun a => max (-1) (min 1 (((M : ℝ) - N a) / 2)) with hη
  have η_odd : ∀ a, η (S a) = -η a := by
    intro a
    have hc : (N (S a) : ℝ) = 2 * (M : ℝ) - N a := by
      rw [hA.N_flip a, Nat.cast_sub (hA.N_le a)]; push_cast; ring
    have hx : ((M : ℝ) - N (S a)) / 2 = -(((M : ℝ) - N a) / 2) := by rw [hc]; ring
    simp only [hη, hx]
    set x := ((M : ℝ) - N a) / 2
    rcases le_total x (-1) with h1 | h1
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -x), min_eq_right (by linarith : x ≤ 1),
        max_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num
    rcases le_total x 1 with h2 | h2
    · rw [min_eq_right (by linarith : -x ≤ 1), min_eq_right h2,
        max_eq_right (by linarith : -1 ≤ -x), max_eq_right h1]
    · rw [min_eq_right (by linarith : -x ≤ 1), min_eq_left h2,
        max_eq_left (by linarith : -x ≤ -1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsec : InSector S (-s) (η * ψ) := by
    intro a
    simp only [Pi.mul_apply, η_odd a, hG.sector a]; ring
  have hvar := variational hg.le hG' _ hsec
  have hcost := cutoff_cost H hA.symm E ψ η hG.eigen 1 Λ (by norm_num) hA.rowSum
    (fun a b hab h0 => by
      obtain ⟨h1, h2⟩ := hA.step a b hab h0
      have h1' : (N b : ℝ) ≤ (N a : ℝ) + 2 := by exact_mod_cast h1
      have h2' : (N a : ℝ) ≤ (N b : ℝ) + 2 := by exact_mod_cast h2
      have habs : |η a - η b| ≤ 1 := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
        rw [abs_le]; constructor <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, one_pow] at this)
    (fun a => M ≤ kk N M a + 4)
    (fun a b h0 hne => by
      by_contra hc
      have hab : a ≠ b := fun e => hne (by rw [e])
      obtain ⟨h1, h2⟩ := hA.step a b hab h0
      have ha := hA.N_le a
      have hb := hA.N_le b
      simp only [kk] at hc
      have up : ∀ x, N x + 2 ≤ M → η x = 1 := by
        intro x hx
        have : (1 : ℝ) ≤ ((M : ℝ) - N x) / 2 := by
          have : (N x : ℝ) + 2 ≤ M := by exact_mod_cast hx
          linarith
        simp only [hη, min_eq_left this]; norm_num
      have dn : ∀ x, M + 2 ≤ N x → η x = -1 := by
        intro x hx
        have : ((M : ℝ) - N x) / 2 ≤ -1 := by
          have : (M : ℝ) + 2 ≤ N x := by exact_mod_cast hx
          linarith
        exact max_eq_left ((min_le_right _ _).trans this)
      rcases (by omega : (N a + 2 ≤ M ∧ N b + 2 ≤ M) ∨ (M + 2 ≤ N a ∧ M + 2 ≤ N b)) with
        ⟨x, y⟩ | ⟨x, y⟩
      · exact hne (by rw [up a x, up b y])
      · exact hne (by rw [dn a x, dn b y]))
  -- the trial state has norm at least 1/2
  have hnorm : 1 / 2 ≤ (η * ψ) ⬝ᵥ (η * ψ) := by
    have hbad : prob ψ (fun a => M < kk N M a + 2) ≤ 1 / 2 := by
      refine (prob_mono ψ fun a ha => ?_).trans (prob_n0_le_half hA hΛ hg hG)
      omega
    have hsplit : prob ψ (fun a => M < kk N M a + 2) + prob ψ (fun a => ¬ M < kk N M a + 2)
        = 1 := by
      unfold prob
      rw [sum_filter_add_sum_filter_not, sum_sq_eq_dot, hG.norm_one]
    have hgood : prob ψ (fun a => ¬ M < kk N M a + 2) ≤ (η * ψ) ⬝ᵥ (η * ψ) := by
      rw [← sum_sq_eq_dot]
      unfold prob
      rw [sum_filter]
      refine sum_le_sum fun a _ => ?_
      by_cases c : M < kk N M a + 2
      · rw [if_neg (not_not.mpr c)]; exact sq_nonneg _
      · rw [if_pos c]
        have ha := hA.N_le a
        simp only [kk] at c
        have : η a ^ 2 = 1 := by
          rcases (by omega : N a + 2 ≤ M ∨ M + 2 ≤ N a) with h | h
          · have : (1 : ℝ) ≤ ((M : ℝ) - N a) / 2 := by
              have : (N a : ℝ) + 2 ≤ M := by exact_mod_cast h
              linarith
            have e : η a = 1 := by simp only [hη, min_eq_left this]; norm_num
            rw [e]; norm_num
          · have : ((M : ℝ) - N a) / 2 ≤ -1 := by
              have : (M : ℝ) + 2 ≤ N a := by exact_mod_cast h
              linarith
            have e : η a = -1 := max_eq_left ((min_le_right _ _).trans this)
            rw [e]; norm_num
        rw [Pi.mul_apply, mul_pow, this, one_mul]
    linarith
  have hP := prob_nonneg ψ (fun a => M ≤ kk N M a + 4)
  set P := prob ψ (fun a => M ≤ kk N M a + 4)
  set X := (η * ψ) ⬝ᵥ (η * ψ)
  have key : (E' - E) * X ≤ 1 / 2 * Λ * P := by
    have := hvar
    rw [sub_mul]; linarith
  rcases le_or_gt (E' - E) 0 with hneg | hpos
  · exact hneg.trans (mul_nonneg hΛ.le hP)
  · have := mul_le_mul_of_nonneg_left hnorm hpos.le
    linarith

end Ground

/-! ## Part 2: the theorems with explicit constants -/

variable {H : Matrix ι ι ℝ} {S : ι → ι} {N : ι → ℕ} {M : ℕ} {Λ g : ℝ}
  {Ep Em : ℝ} {ψp ψm : ι → ℝ}

/-- **Theorem A, layer form.** If `m` layers of width `ℓ+2` fit between `n₀` and `M - 4`
(for both ground states), then `|E₋ - E₊| ≤ Λ 2^(-(m+1))`. -/
theorem splitting_le_layers (hA : Admissible H S N M Λ) (hΛ : 0 < Λ) (hg : 0 < g)
    (hp : IsSectorGround H S 1 Ep g ψp) (hm : IsSectorGround H S (-1) Em g ψm) (m : ℕ)
    (hLp : n0 N M Λ g ψp + m * (ell Λ g + 2) + 4 ≤ M)
    (hLm : n0 N M Λ g ψm + m * (ell Λ g + 2) + 4 ≤ M) :
    |Em - Ep| ≤ Λ * (1 / 2) ^ (m + 1) := by
  have side : ∀ (s E E' : ℝ) (ψ ψ' : ι → ℝ), IsSectorGround H S s E g ψ →
      IsSectorGround H S (-s) E' g ψ' → n0 N M Λ g ψ + m * (ell Λ g + 2) + 4 ≤ M →
      E' - E ≤ Λ * (1 / 2) ^ (m + 1) := by
    intro s E E' ψ ψ' h1 h2 hL
    refine (trial_state hA hΛ hg h1 h2 (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hΛ.le
    refine (prob_mono ψ fun a ha => ?_).trans (layers hA hΛ hg h1 m)
    omega
  rw [abs_le]
  constructor
  · have := side (-1) Em Ep ψm ψp hm (by rwa [neg_neg]) hLm
    linarith
  · exact side 1 Ep Em ψp ψm hp hm hLp

/-- Order assumption: `⟨ψ, (L - 2N)² ψ⟩ ≥ c₀ L²` with `L = 2M`. -/
def Ordered (N : ι → ℕ) (M : ℕ) (c₀ : ℝ) (ψ : ι → ℝ) : Prop :=
  c₀ * (2 * (M : ℝ)) ^ 2 ≤ ∑ a, ψ a ^ 2 * (2 * (M : ℝ) - 2 * N a) ^ 2

/-- **Theorem A, explicit constants.** With `L = 2M`, `Λ ≥ g` and `1600 Λ ≤ c₀ g L²`:
`|E₋ - E₊| ≤ Λ · exp(-(log 2 / 20) · √c₀ · L / √(Λ/g))`. -/
theorem splitting_le_exp (hA : Admissible H S N M Λ) (hg : 0 < g) {c₀ : ℝ} (hc : 0 < c₀)
    (hΛg : g ≤ Λ) (hlarge : 1600 * Λ ≤ c₀ * g * (2 * (M : ℝ)) ^ 2)
    (hp : IsSectorGround H S 1 Ep g ψp) (hm : IsSectorGround H S (-1) Em g ψm)
    (op : Ordered N M c₀ ψp) (om : Ordered N M c₀ ψm) :
    |Em - Ep| ≤ Λ * Real.exp (-(Real.log 2 / 20 *
      (Real.sqrt c₀ * (2 * M) / Real.sqrt (Λ / g)))) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hg hΛg
  set r := Real.sqrt (Λ / g) with hr
  set t := Real.sqrt c₀ * (2 * (M : ℝ)) with ht
  have hr2 : r ^ 2 = Λ / g := Real.sq_sqrt (div_nonneg hΛ.le hg.le)
  have hr1 : 1 ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le; rw [one_pow, le_div_iff₀ hg, one_mul]; exact hΛg
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = c₀ * (2 * (M : ℝ)) ^ 2 := by rw [ht, mul_pow, Real.sq_sqrt hc.le]
  have h40 : 40 * r ≤ t := by
    have h1 : (40 * r) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow, hr2, ht2, show (40 : ℝ) ^ 2 * (Λ / g) = 1600 * Λ / g by ring,
        div_le_iff₀ hg]
      linarith
    exact (sq_le_sq₀ (by positivity) ht0).mp h1
  set x := t / (20 * r) with hx
  have hx0 : 0 < x := div_pos (by linarith) (by positivity)
  set m := ⌈x⌉₊ - 1 with hmdef
  have hceil : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hm1 : x ≤ (m : ℝ) + 1 := by
    have : ((m : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
      have : m + 1 = ⌈x⌉₊ := by omega
      exact_mod_cast this
    rw [this]; exact Nat.le_ceil x
  have hm2 : (m : ℝ) ≤ x := by
    have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    have h2 : ((m : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
      have : m + 1 = ⌈x⌉₊ := by omega
      exact_mod_cast this
    linarith
  have hell : (ell Λ g : ℝ) + 2 ≤ 6 * r := by
    have h1 : Real.sqrt (8 * Λ / g) ≤ 2.83 * r := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hr2]
      have : 0 ≤ Λ / g := div_nonneg hΛ.le hg.le
      rw [show 8 * Λ / g = 8 * (Λ / g) by ring]
      nlinarith
    have h2 : (ell Λ g : ℝ) < Real.sqrt (8 * Λ / g) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have fits : ∀ (s E : ℝ) (ψ : ι → ℝ), IsSectorGround H S s E g ψ → Ordered N M c₀ ψ →
      n0 N M Λ g ψ + m * (ell Λ g + 2) + 4 ≤ M := by
    intro s E ψ hG ho
    have hv := variance_bound hA hΛ.le hG
    have hv' : ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2 ≤ 2 * r ^ 2 := by
      rw [hr2, show 2 * (Λ / g) = 2 * Λ / g by ring, le_div_iff₀ hg, mul_comm]
      exact hv
    have hn' : ∑ a, ψ a ^ 2 = 1 := by rw [sum_sq_eq_dot, hG.norm_one]
    have hkbarM : kbar N M ψ ≤ M := by
      unfold kbar
      calc ∑ a, ψ a ^ 2 * (kk N M a : ℝ) ≤ ∑ a, ψ a ^ 2 * (M : ℝ) := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have : kk N M a ≤ M := by
              have := hA.N_le a; simp only [kk]; omega
            exact_mod_cast this
        _ = M := by rw [← sum_mul, hn', one_mul]
    have hkbar0 : 0 ≤ kbar N M ψ :=
      sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have horder : ∑ a, ψ a ^ 2 * (2 * (M : ℝ) - 2 * N a) ^ 2
        = (2 * (M : ℝ) - 2 * kbar N M ψ) ^ 2
          + 4 * ∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2 := by
      have e1 : ∀ a, (2 * (M : ℝ) - 2 * N a) ^ 2 = (2 * (M : ℝ) - 2 * kk N M a) ^ 2 := by
        intro a
        have h2 := hA.N_le a
        have h3 : kk N M a = min (N a) (2 * M - N a) := rfl
        rcases (by omega : kk N M a = N a ∨ kk N M a + N a = 2 * M) with h | h
        · rw [h]
        · have : (kk N M a : ℝ) + N a = 2 * M := by exact_mod_cast h
          rw [show (N a : ℝ) = 2 * M - kk N M a by linarith]; ring
      have e2 : ∑ a, ψ a ^ 2 * (2 * (M : ℝ) - 2 * kk N M a) ^ 2
          = (2 * (M : ℝ) - 2 * kbar N M ψ) ^ 2 * (∑ a, ψ a ^ 2)
            + 4 * (∑ a, ψ a ^ 2 * ((kk N M a : ℝ) - kbar N M ψ) ^ 2)
            - 8 * ((M : ℝ) - kbar N M ψ) *
              ((∑ a, ψ a ^ 2 * (kk N M a : ℝ)) - kbar N M ψ * ∑ a, ψ a ^ 2) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      simp only [e1]
      rw [e2, hn', show ∑ a, ψ a ^ 2 * (kk N M a : ℝ) = kbar N M ψ from rfl]
      ring
    have hgap : 0.99 * t ≤ 2 * (M : ℝ) - 2 * kbar N M ψ := by
      have h1 : t ^ 2 ≤ (2 * (M : ℝ) - 2 * kbar N M ψ) ^ 2 + 8 * r ^ 2 := by
        have := ho
        unfold Ordered at this
        rw [horder, ← ht2] at this
        linarith
      have h2 : (0.99 * t) ^ 2 ≤ (2 * (M : ℝ) - 2 * kbar N M ψ) ^ 2 := by
        have h3 : (40 * r) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h40 2
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by linarith)).mp h2
    have hn0 : (n0 N M Λ g ψ : ℝ) < kbar N M ψ + 2 * r + 1 := by
      unfold n0
      rw [← hr]
      exact Nat.ceil_lt_add_one (by positivity)
    have hmL : (m : ℝ) * ((ell Λ g : ℝ) + 2) ≤ 0.3 * t := by
      have h1 : (m : ℝ) * ((ell Λ g : ℝ) + 2) ≤ x * (6 * r) :=
        mul_le_mul hm2 hell (by positivity) hx0.le
      have h2 : x * (6 * r) = 0.3 * t := by
        rw [hx]; field_simp; ring
      linarith
    have : (n0 N M Λ g ψ : ℝ) + (m : ℝ) * ((ell Λ g : ℝ) + 2) + 4 ≤ (M : ℝ) := by
      linarith
    exact_mod_cast this
  have main := splitting_le_layers hA hΛ hg hp hm m (fits 1 Ep ψp hp op)
    (fits (-1) Em ψm hm om)
  refine main.trans (mul_le_mul_of_nonneg_left ?_ hΛ.le)
  have e : -(Real.log 2 / 20 * (t / r)) = x * Real.log (1 / 2) := by
    rw [hx, one_div, Real.log_inv]; ring
  rw [e, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.exp_le_exp]
  have hlog : Real.log (1 / 2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  rw [mul_comm x]
  exact mul_le_mul_of_nonpos_left (by push_cast; exact hm1) hlog

end Abstract

/-! ## Part 3: the periodic chain -/

section Chain

variable {L : ℕ}

/-- `σ i = true` means spin down at site `i`. -/
def z (σ : Fin L → Bool) (i : Fin L) : ℝ := if σ i then -1 else 1

/-- Number of down spins. -/
def down (σ : Fin L → Bool) : ℕ := (univ.filter fun i => σ i = true).card

/-- `S = ∏ X_j` on configurations. -/
def flipAll (σ : Fin L → Bool) : Fin L → Bool := fun i => !σ i

/-- `X_i` on configurations. -/
def flipAt (i : Fin L) (σ : Fin L → Bool) : Fin L → Bool := Function.update σ i (!σ i)

/-- Ring distance `min(|i-j|, L - |i-j|)`. -/
def ringDist (i j : Fin L) : ℕ := min (Nat.dist i j) (L - Nat.dist i j)

/-- `F = ∑_{r=1}^{L-1} f(min(r, L-r))`. -/
def couplingSum (L : ℕ) (f : ℕ → ℝ) : ℝ := ∑ r ∈ Finset.Ico 1 L, f (min r (L - r))

/-- Matrix of `-∑_j Z_j Z_{j+1} + λ ∑_{i≠j} f(d_ij) X_i X_j` in the `Z` basis
(`j+1` is cyclic). -/
def chainH [NeZero L] (lam : ℝ) (f : ℕ → ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  Matrix.of fun σ τ =>
    (if σ = τ then -∑ j, z σ j * z σ (j + 1) else 0)
      + lam * ∑ i, ∑ j, if i ≠ j ∧ τ = flipAt i (flipAt j σ) then f (ringDist i j) else 0

lemma flip_flip_iff (i j : Fin L) (hij : i ≠ j) (σ τ : Fin L → Bool) :
    τ = flipAt i (flipAt j σ) ↔ σ = flipAt i (flipAt j τ) := by
  have key : ∀ ρ : Fin L → Bool, flipAt i (flipAt j (flipAt i (flipAt j ρ))) = ρ := by
    intro ρ
    funext k
    by_cases h1 : k = i
    · subst h1
      simp [flipAt, hij]
    · by_cases h2 : k = j
      · subst h2
        simp [flipAt, h1]
      · simp [flipAt, h1, h2]
  constructor
  · intro h; rw [h, key]
  · intro h; rw [h, key]

lemma chainH_symm [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (σ τ : Fin L → Bool) :
    chainH lam f σ τ = chainH lam f τ σ := by
  simp only [chainH, of_apply]
  congr 1
  · by_cases h : σ = τ
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    exact and_congr_right fun hij => flip_flip_iff i j hij σ τ

lemma z_flipAll (σ : Fin L → Bool) (i : Fin L) : z (flipAll σ) i = -z σ i := by
  unfold z flipAll; cases σ i <;> simp

lemma flipAt_flipAll (i : Fin L) (σ : Fin L → Bool) :
    flipAt i (flipAll σ) = flipAll (flipAt i σ) := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipAt, flipAll]
  · simp [flipAt, flipAll, h]

lemma flipAll_flipAll (σ : Fin L → Bool) : flipAll (flipAll σ) = σ := by
  funext k; simp [flipAll]

lemma flipAll_injective : Function.Injective (flipAll (L := L)) :=
  Function.Involutive.injective flipAll_flipAll

/-- The Hamiltonian commutes with the spin flip `S`. -/
theorem chainH_flipAll [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (σ τ : Fin L → Bool) :
    chainH lam f (flipAll σ) (flipAll τ) = chainH lam f σ τ := by
  simp only [chainH, of_apply, flipAt_flipAll, flipAll_injective.eq_iff, z_flipAll, neg_mul_neg]

lemma sum_coupling [NeZero L] (f : ℕ → ℝ) (i : Fin L) :
    (∑ j : Fin L, if i ≠ j then f (ringDist i j) else 0) = couplingSum L f := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hd : ∀ r : Fin L, ringDist i (i + r) = min (r : ℕ) (L - r) := by
    intro r
    have hi := i.isLt
    have hr := r.isLt
    unfold ringDist Nat.dist
    rw [Fin.val_add_eq_ite]
    split_ifs <;> omega
  have hne : ∀ r : Fin L, (i ≠ i + r) ↔ (r : ℕ) ≠ 0 := by
    intro r
    rw [Ne, Ne, left_eq_add, Fin.val_eq_zero_iff]
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [Equiv.coe_addLeft, hd, hne]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r ≠ 0 then f (min r (L - r)) else 0),
    range_eq_Ico, sum_eq_sum_Ico_succ_bot hL]
  simp only [ne_eq, not_true_eq_false, if_false, zero_add, couplingSum]
  refine sum_congr rfl fun r hr => ?_
  rw [if_pos (by rw [mem_Ico] at hr; omega)]

/-- Off-diagonal row sum is at most `λ L F` (it is in fact equal to it). -/
theorem chainH_rowSum [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ r, 0 ≤ f r) (σ : Fin L → Bool) :
    ∑ τ ∈ univ.erase σ, |chainH lam f σ τ| ≤ lam * couplingSum L f * L := by
  set T : (Fin L → Bool) → ℝ := fun τ =>
    lam * ∑ i, ∑ j, if i ≠ j ∧ τ = flipAt i (flipAt j σ) then f (ringDist i j) else 0 with hT
  have Tnn : ∀ τ, 0 ≤ T τ := fun τ =>
    mul_nonneg hlam (sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      exacts [hf _, le_rfl])
  have h1 : ∑ τ ∈ univ.erase σ, |chainH lam f σ τ| = ∑ τ ∈ univ.erase σ, T τ := by
    refine sum_congr rfl fun τ hτ => ?_
    have : σ ≠ τ := (ne_of_mem_erase hτ).symm
    have e : chainH lam f σ τ = T τ := by
      simp only [chainH, of_apply, if_neg this, zero_add, hT]
    rw [e, abs_of_nonneg (Tnn τ)]
  have h2 : ∑ τ, T τ = lam * couplingSum L f * L := by
    simp only [hT, ← mul_sum]
    rw [mul_assoc]
    congr 1
    rw [sum_comm]
    have : ∀ i : Fin L, (∑ τ : Fin L → Bool, ∑ j,
        if i ≠ j ∧ τ = flipAt i (flipAt j σ) then f (ringDist i j) else 0)
        = couplingSum L f := by
      intro i
      rw [sum_comm, ← sum_coupling f i]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i ≠ j
      · simp [h]
      · simp [h]
    rw [sum_congr rfl fun i _ => this i]
    simp [mul_comm]
  rw [h1, ← h2]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun τ _ _ => Tnn τ

lemma down_flipAt_le (i j : Fin L) (σ τ : Fin L → Bool) (h : τ = flipAt i (flipAt j σ)) :
    down τ ≤ down σ + 2 := by
  have hsub : (univ.filter fun k => τ k = true)
      ⊆ (univ.filter fun k => σ k = true) ∪ {i, j} := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton] at hk ⊢
    by_cases h1 : k = i
    · exact Or.inr (Or.inl h1)
    by_cases h2 : k = j
    · exact Or.inr (Or.inr h2)
    left
    rw [h] at hk
    simpa [flipAt, h1, h2] using hk
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add_right (card_le_two) _))

lemma down_le (σ : Fin L → Bool) : down σ ≤ L :=
  (card_filter_le _ _).trans_eq (by simp)

lemma down_flipAll (σ : Fin L → Bool) : down (flipAll σ) = L - down σ := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) (fun i => σ i = true)
  have e : (univ.filter fun i => flipAll σ i = true)
      = univ.filter fun i => ¬ σ i = true := by
    refine filter_congr fun i _ => ?_
    unfold flipAll; cases σ i <;> simp
  unfold down
  rw [e]
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- The quantity in the order assumption is `⟨(∑ Z_j)²⟩`. -/
lemma sum_z (σ : Fin L → Bool) : ∑ i, z σ i = (L : ℝ) - 2 * down σ := by
  have : ∀ i, z σ i = 1 - 2 * (if σ i = true then (1 : ℝ) else 0) := by
    intro i; unfold z; cases σ i <;> norm_num
  simp only [this, sum_sub_distrib, ← mul_sum, sum_boole, down]
  simp

/-- The chain satisfies the structural hypotheses with `Λ` = any bound on `λFL`. -/
theorem chain_admissible (M : ℕ) [NeZero M] (lam : ℝ) (f : ℕ → ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ r, 0 ≤ f r) (Λ : ℝ) (hΛ : lam * couplingSum (2 * M) f * (2 * M : ℕ) ≤ Λ) :
    Admissible (chainH (L := 2 * M) lam f) flipAll down M Λ where
  symm := chainH_symm lam f
  N_le := down_le
  N_flip := down_flipAll
  step := by
    intro σ τ hne h0
    have : ∃ i j : Fin (2 * M), τ = flipAt i (flipAt j σ) := by
      by_contra hc
      apply h0
      simp only [chainH, of_apply, if_neg hne, zero_add]
      rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg fun h => hc ⟨i, j, h.2⟩,
        mul_zero]
    obtain ⟨i, j, h⟩ := this
    refine ⟨down_flipAt_le i j σ τ h, ?_⟩
    by_cases hij : i = j
    · subst hij
      have : flipAt i (flipAt i σ) = σ := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [flipAt]
        · simp [flipAt, hk]
      exact absurd (h.trans this).symm hne
    · exact down_flipAt_le i j τ σ ((flip_flip_iff i j hij σ τ).mp h)
  rowSum σ := (chainH_rowSum lam f hlam hf σ).trans hΛ

/-- Order assumption of the paper: `⟨ψ, (∑ Z_j)² ψ⟩ ≥ c₀ L²`. -/
def ChainOrder (c₀ : ℝ) (ψ : (Fin L → Bool) → ℝ) : Prop :=
  c₀ * (L : ℝ) ^ 2 ≤ ∑ σ, ψ σ ^ 2 * (∑ i, z σ i) ^ 2

lemma ordered_of_chainOrder {M : ℕ} {c₀ : ℝ} {ψ : (Fin (2 * M) → Bool) → ℝ}
    (h : ChainOrder c₀ ψ) : Ordered down M c₀ ψ := by
  unfold ChainOrder at h
  unfold Ordered
  simp only [sum_z] at h
  push_cast at h
  exact h

/-- **Theorem A for the chain**, explicit constants, `L = 2M`:
`|E₋ - E₊| ≤ λFL · exp(-(log 2 / 20) √c₀ √(gL/(λF)))`
whenever `g ≤ λFL` and `1600 λ F ≤ c₀ g L`. -/
theorem chain_theoremA (M : ℕ) [NeZero M] (lam : ℝ) (f : ℕ → ℝ) (hlam : 0 < lam)
    (hf : ∀ r, 0 ≤ f r) (g c₀ : ℝ) (hg : 0 < g) (hc : 0 < c₀)
    (hbig : g ≤ lam * couplingSum (2 * M) f * (2 * M : ℕ))
    (hsmall : 1600 * lam * couplingSum (2 * M) f ≤ c₀ * g * (2 * M : ℕ))
    (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ)
    (hp : IsSectorGround (chainH lam f) flipAll 1 Ep g ψp)
    (hm : IsSectorGround (chainH lam f) flipAll (-1) Em g ψm)
    (op : ChainOrder c₀ ψp) (om : ChainOrder c₀ ψm) :
    |Em - Ep| ≤ lam * couplingSum (2 * M) f * (2 * M : ℕ) *
      Real.exp (-(Real.log 2 / 20 * Real.sqrt c₀ *
        Real.sqrt (g * (2 * M : ℕ) / (lam * couplingSum (2 * M) f)))) := by
  have hM : (0 : ℝ) < (2 * M : ℕ) := by
    have : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  set F := couplingSum (2 * M) f with hF
  set Λ := lam * F * (2 * M : ℕ) with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le hg hbig
  have hF0 : 0 < F := by
    have h1 : 0 < lam * F := pos_of_mul_pos_left hΛ hM.le
    exact pos_of_mul_pos_right h1 hlam.le
  have hA := chain_admissible M lam f hlam.le hf Λ (le_refl _)
  have hlarge : 1600 * Λ ≤ c₀ * g * (2 * (M : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsmall hM.le
    rw [hΛdef]
    push_cast at this ⊢
    nlinarith
  have main := splitting_le_exp hA hg hc hbig hlarge hp hm
    (ordered_of_chainOrder op) (ordered_of_chainOrder om)
  have e : Real.sqrt c₀ * (2 * (M : ℝ)) / Real.sqrt (Λ / g)
      = Real.sqrt c₀ * Real.sqrt (g * (2 * M : ℕ) / (lam * F)) := by
    have h2M : (2 * (M : ℝ)) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
    rw [h2M, mul_div_assoc]
    congr 1
    have h1 : g * (2 * M : ℕ) / (lam * F) = ((2 * M : ℕ) : ℝ) ^ 2 / (Λ / g) := by
      rw [hΛdef]; field_simp
    rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hM.le]
  rw [e, ← mul_assoc] at main
  exact main

/-- The paper's form: `F = o(L)` and `λFL ≥ g` give the bound for all large `L`. -/
theorem chain_theoremA_littleO (lam : ℝ) (f : ℕ → ℝ) (hlam : 0 < lam)
    (hf : ∀ r, 0 ≤ f r) (g c₀ : ℝ) (hg : 0 < g) (hc : 0 < c₀)
    (ho : Filter.Tendsto (fun L : ℕ => couplingSum L f / L) Filter.atTop (nhds 0))
    (hbig : ∀ᶠ L : ℕ in Filter.atTop, g ≤ lam * couplingSum L f * L) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp →
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm →
      ChainOrder c₀ ψp → ChainOrder c₀ ψm →
      |Em - Ep| ≤ lam * couplingSum (2 * M) f * (2 * M : ℕ) *
        Real.exp (-(Real.log 2 / 20 * Real.sqrt c₀ *
          Real.sqrt (g * (2 * M : ℕ) / (lam * couplingSum (2 * M) f)))) := by
  have h1 : ∀ᶠ L : ℕ in Filter.atTop, couplingSum L f / L < c₀ * g / (1600 * lam) :=
    ho.eventually_lt_const (by positivity)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (h1.and hbig)
  refine ⟨L₀, fun M _ hM Ep Em ψp ψm hp hm op om => ?_⟩
  obtain ⟨ha, hb⟩ := hL₀ (2 * M) (by omega)
  have hpos : (0 : ℝ) < (2 * M : ℕ) := by
    have : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  refine chain_theoremA M lam f hlam hf g c₀ hg hc hb ?_ Ep Em ψp ψm hp hm op om
  rw [div_lt_div_iff₀ hpos (by positivity)] at ha
  linarith

/-! ### Power laws -/

lemma sum_rpow_le (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    ∑ r ∈ Ico 1 (n + 1), (r : ℝ) ^ (-α) ≤ (n : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction n with
  | zero => simp [Real.zero_rpow h1α.ne']
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : (n : ℝ) ^ (1 - α)
        ≤ ((n : ℝ) + 1) ^ (1 - α) - (1 - α) * ((n : ℝ) + 1) ^ (-α) := by
      have hb := rpow_one_add_le_one_add_mul_self
        (s := -(1 / ((n : ℝ) + 1))) (p := 1 - α)
        (by
          rw [neg_le_neg_iff, div_le_one hn1]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          linarith)
        h1α.le (by linarith)
      have e1 : 1 + -(1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp; ring
      rw [e1, Real.div_rpow (Nat.cast_nonneg _) hn1.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hn1 _)] at hb
      have e2 : ((n : ℝ) + 1) ^ (-α) = ((n : ℝ) + 1) ^ (1 - α) / ((n : ℝ) + 1) := by
        rw [show -α = (1 - α) - 1 by ring, Real.rpow_sub_one hn1.ne']
      rw [e2]
      refine hb.trans_eq ?_
      ring
    push_cast
    have : ((n : ℝ) ^ (1 - α) + (1 - α) * ((n : ℝ) + 1) ^ (-α)) / (1 - α)
        ≤ ((n : ℝ) + 1) ^ (1 - α) / (1 - α) :=
      div_le_div_of_nonneg_right (by linarith) h1α.le
    rw [add_div, mul_div_cancel_left₀ _ h1α.ne'] at this
    linarith

/-- `F ≤ 2 ∑_{r<L} u(r)` if `f ≤ u` and `u ≥ 0` on positive integers. -/
lemma couplingSum_le (L : ℕ) (f u : ℕ → ℝ) (hfu : ∀ r, 1 ≤ r → f r ≤ u r)
    (hu : ∀ r, 1 ≤ r → 0 ≤ u r) :
    couplingSum L f ≤ 2 * ∑ r ∈ Ico 1 L, u r := by
  have h1 : couplingSum L f ≤ ∑ r ∈ Ico 1 L, (u r + u (L - r)) := by
    refine sum_le_sum fun r hr => ?_
    rw [mem_Ico] at hr
    refine (hfu _ (by omega)).trans ?_
    rcases le_total r (L - r) with h | h
    · rw [min_eq_left h]; linarith [hu (L - r) (by omega)]
    · rw [min_eq_right h]; linarith [hu r (by omega)]
  have h2 : ∑ r ∈ Ico 1 L, u (L - r) = ∑ r ∈ Ico 1 L, u r := by
    refine sum_nbij' (fun r => L - r) (fun r => L - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Ico] at hr ⊢; omega
    · intro r hr; simp only [mem_Ico] at hr ⊢; omega
    · intro r hr; simp only [mem_Ico] at hr; omega
    · intro r hr; simp only [mem_Ico] at hr; omega
    · intro r _; rfl
  rw [sum_add_distrib, h2] at h1
  linarith

/-- **Theorem A, `0 < α < 1`**: `|δ| ≤ C L^(2-α) exp(-c L^(α/2))` for all large even `L`. -/
theorem chain_theoremA_powerLaw (α lam K g c₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 < K) (hg : 0 < g) (hc : 0 < c₀) :
    ∃ C > 0, ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) → (∀ r : ℕ, 1 ≤ r → f r ≤ K * (r : ℝ) ^ (-α)) →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp →
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm →
      ChainOrder c₀ ψp → ChainOrder c₀ ψm →
      |Em - Ep| ≤ C * ((2 * M : ℕ) : ℝ) ^ (2 - α) *
        Real.exp (-(c * ((2 * M : ℕ) : ℝ) ^ (α / 2))) := by
  have h1α : 0 < 1 - α := by linarith
  set B := 2 * lam * K / (1 - α) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, hB0, Real.log 2 / 20 * Real.sqrt c₀ * Real.sqrt (g / B), ?_, ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have t1 : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun M => by simp; omega) Filter.tendsto_id)
  have e1 : ∀ᶠ M : ℕ in Filter.atTop, g ≤ B * ((2 * M : ℕ) : ℝ) ^ (2 - α) :=
    (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 - α)).comp t1).const_mul_atTop
      hB0).eventually_ge_atTop g
  have e2 : ∀ᶠ M : ℕ in Filter.atTop, 1600 * B / (c₀ * g) ≤ ((2 * M : ℕ) : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα0).comp t1).eventually_ge_atTop _
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (e1.and e2)
  refine ⟨M₀, fun M _ hM f hf hfK Ep Em ψp ψm hp hm op om => ?_⟩
  obtain ⟨a1, a2⟩ := hM₀ M hM
  set x : ℝ := ((2 * M : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by
    have : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
    rw [hx]; exact_mod_cast this
  set Λ := B * x ^ (2 - α) with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le hg a1
  have hrow : lam * couplingSum (2 * M) f * (2 * M : ℕ) ≤ Λ := by
    have h1 := couplingSum_le (2 * M) f (fun r => K * (r : ℝ) ^ (-α)) hfK
      (fun r _ => by positivity)
    have h2 : ∑ r ∈ Ico 1 (2 * M), K * (r : ℝ) ^ (-α) ≤ K * (x ^ (1 - α) / (1 - α)) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      refine le_trans ?_ (sum_rpow_le α hα0.le hα1 (2 * M))
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
        fun r _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h3 : couplingSum (2 * M) f ≤ 2 * (K * (x ^ (1 - α) / (1 - α))) := by linarith
    have h4 : x ^ (2 - α) = x ^ (1 - α) * x := by
      rw [show (2 - α) = (1 - α) + 1 by ring, Real.rpow_add_one hx0.ne']
    rw [← hx, hΛdef, h4, hB]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hlam.le) hx0.le
    refine this.trans_eq ?_
    field_simp
  have hxα : x ^ (2 - α) * x ^ α = x ^ 2 := by
    rw [← Real.rpow_add hx0, show 2 - α + α = 2 by ring, Real.rpow_two]
  have hlarge : 1600 * Λ ≤ c₀ * g * (2 * (M : ℝ)) ^ 2 := by
    have h2M : (2 * (M : ℝ)) = x := by rw [hx]; push_cast; ring
    rw [h2M, ← hxα, hΛdef]
    rw [div_le_iff₀ (by positivity)] at a2
    have := mul_le_mul_of_nonneg_left a2 (Real.rpow_nonneg hx0.le (2 - α))
    linarith
  have hA := chain_admissible M lam f hlam.le hf Λ hrow
  have main := splitting_le_exp hA hg hc a1 hlarge hp hm
    (ordered_of_chainOrder op) (ordered_of_chainOrder om)
  have e : Real.sqrt c₀ * (2 * (M : ℝ)) / Real.sqrt (Λ / g)
      = Real.sqrt c₀ * (Real.sqrt (g / B) * x ^ (α / 2)) := by
    have h2M : (2 * (M : ℝ)) = x := by rw [hx]; push_cast; ring
    rw [h2M, mul_div_assoc]
    congr 1
    have hsq : (x ^ (α / 2)) ^ 2 = x ^ α := by
      rw [sq, ← Real.rpow_add hx0]; congr 1; ring
    have h1 : x ^ 2 / (Λ / g) = g / B * (x ^ (α / 2)) ^ 2 := by
      rw [hsq, ← hxα, hΛdef]
      have : x ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      field_simp
    have h3 : x / Real.sqrt (Λ / g) = Real.sqrt (x ^ 2 / (Λ / g)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx0.le]
    rw [h3, h1, Real.sqrt_mul (div_nonneg hg.le hB0.le),
      Real.sqrt_sq (Real.rpow_nonneg hx0.le _)]
  rw [e] at main
  refine main.trans_eq ?_
  congr 2
  ring

/-- **Theorem A, `α = 1`**: `|δ| ≤ C L (1 + log L) exp(-c √(L / (1 + log L)))`. -/
theorem chain_theoremA_alphaOne (lam K g c₀ : ℝ)
    (hlam : 0 < lam) (hK : 0 < K) (hg : 0 < g) (hc : 0 < c₀) :
    ∃ C > 0, ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) → (∀ r : ℕ, 1 ≤ r → f r ≤ K / r) →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp →
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm →
      ChainOrder c₀ ψp → ChainOrder c₀ ψm →
      |Em - Ep| ≤ C * ((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * M : ℕ)) *
        Real.exp (-(c * Real.sqrt ((2 * M : ℕ) / (1 + Real.log (2 * M : ℕ))))) := by
  set B := 2 * lam * K with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, hB0, Real.log 2 / 20 * Real.sqrt c₀ * Real.sqrt (g / B), ?_, ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have t1 : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun M => by simp; omega) Filter.tendsto_id)
  have e1 : ∀ᶠ M : ℕ in Filter.atTop, g / B ≤ ((2 * M : ℕ) : ℝ) :=
    t1.eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in Filter.atTop,
      1600 * B * (1 + Real.log x) ≤ c₀ * g * x := by
    set ε := c₀ * g / (1600 * B * 2) with hε
    have hε0 : 0 < ε := by positivity
    have h1 := Real.isLittleO_log_id_atTop.bound hε0
    filter_upwards [h1, Filter.eventually_ge_atTop (1 / ε), Filter.eventually_ge_atTop 1]
      with x hx hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hx2), id_eq, Real.norm_of_nonneg hx0] at hx
    have h2 : 1 ≤ ε * x := by
      rw [div_le_iff₀ hε0] at hx1; linarith
    have h3 : 1 + Real.log x ≤ 2 * ε * x := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1600 * B)
    refine h4.trans_eq ?_
    rw [hε]; field_simp
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (e1.and (t1.eventually e2))
  refine ⟨M₀, fun M _ hM f hf hfK Ep Em ψp ψm hp hm op om => ?_⟩
  obtain ⟨a1, a2⟩ := hM₀ M hM
  have hN : 1 ≤ 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
  set x : ℝ := ((2 * M : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  set w := 1 + Real.log x with hw
  have hw1 : 1 ≤ w := by
    have := Real.log_nonneg hx1; linarith
  set Λ := B * w * x with hΛdef
  have hgΛ : g ≤ Λ := by
    rw [div_le_iff₀ hB0] at a1
    have h1 : x * B * 1 ≤ x * B * w := mul_le_mul_of_nonneg_left hw1 (by positivity)
    have h2 : x * B * w = Λ := by rw [hΛdef]; ring
    linarith
  have hrow : lam * couplingSum (2 * M) f * (2 * M : ℕ) ≤ Λ := by
    have h1 := couplingSum_le (2 * M) f (fun r => K / (r : ℝ)) hfK
      (fun r _ => by positivity)
    have h2 : ∑ r ∈ Ico 1 (2 * M), K / (r : ℝ) ≤ K * w := by
      have h3 : ∑ r ∈ Ico 1 (2 * M), ((r : ℝ))⁻¹ ≤ w := by
        have h4 : ∑ r ∈ Ico 1 (2 * M), ((r : ℝ))⁻¹ ≤ (harmonic (2 * M) : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          exact sum_le_sum_of_subset_of_nonneg
            (fun r hr => by simp only [mem_Ico, mem_Icc] at hr ⊢; omega)
            fun r _ _ => by positivity
        exact h4.trans (harmonic_le_one_add_log (2 * M))
      simp only [div_eq_mul_inv, ← mul_sum]
      exact mul_le_mul_of_nonneg_left h3 hK.le
    have h3 : couplingSum (2 * M) f ≤ 2 * (K * w) := by linarith
    rw [← hx, hΛdef, hB]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hlam.le) hx0.le
    refine this.trans_eq ?_
    ring
  have hlarge : 1600 * Λ ≤ c₀ * g * (2 * (M : ℝ)) ^ 2 := by
    have h2M : (2 * (M : ℝ)) = x := by rw [hx]; push_cast; ring
    rw [h2M, hΛdef]
    have := mul_le_mul_of_nonneg_right a2 hx0.le
    nlinarith
  have hA := chain_admissible M lam f hlam.le hf Λ hrow
  have main := splitting_le_exp hA hg hc hgΛ hlarge hp hm
    (ordered_of_chainOrder op) (ordered_of_chainOrder om)
  have e : Real.sqrt c₀ * (2 * (M : ℝ)) / Real.sqrt (Λ / g)
      = Real.sqrt c₀ * (Real.sqrt (g / B) * Real.sqrt (x / w)) := by
    have h2M : (2 * (M : ℝ)) = x := by rw [hx]; push_cast; ring
    rw [h2M, mul_div_assoc]
    congr 1
    have h1 : x ^ 2 / (Λ / g) = g / B * (x / w) := by
      rw [hΛdef]
      have : w ≠ 0 := by positivity
      field_simp
    have h3 : x / Real.sqrt (Λ / g) = Real.sqrt (x ^ 2 / (Λ / g)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx0.le]
    rw [h3, h1, Real.sqrt_mul (div_nonneg hg.le hB0.le)]
  rw [e] at main
  refine main.trans_eq ?_
  rw [hΛdef]
  have : B * w * x = B * x * w := by ring
  rw [this]
  congr 2
  ring

/-- Table row `0 < α < 1` as written in the paper: `|δ| ≤ exp(-c L^(α/2))`
(the power-law prefactor is absorbed into `c`). -/
theorem chain_theoremA_powerLaw_pure (α lam K g c₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hK : 0 < K) (hg : 0 < g) (hc : 0 < c₀) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) → (∀ r : ℕ, 1 ≤ r → f r ≤ K * (r : ℝ) ^ (-α)) →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp →
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm →
      ChainOrder c₀ ψp → ChainOrder c₀ ψm →
      |Em - Ep| ≤ Real.exp (-(c * ((2 * M : ℕ) : ℝ) ^ (α / 2))) := by
  obtain ⟨C, hC, c, hc', M₁, h⟩ :=
    chain_theoremA_powerLaw α lam K g c₀ hα0 hα1 hlam hK hg hc
  have t1 : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun M => by simp; omega) Filter.tendsto_id)
  have t2 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < α / 2)).comp t1
  have t3 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 - α) / (α / 2)) (c / 2)
    (by linarith)).comp t2).const_mul C
  rw [mul_zero] at t3
  obtain ⟨M₂, h₂⟩ := Filter.eventually_atTop.mp
    (t3.eventually_le_const (zero_lt_one : (0 : ℝ) < 1))
  refine ⟨c / 2, by linarith, max M₁ M₂, fun M _ hM f hf hfK Ep Em ψp ψm hp hm op om => ?_⟩
  refine (h M (le_trans (le_max_left _ _) hM) f hf hfK Ep Em ψp ψm hp hm op om).trans ?_
  have h3 := h₂ M (le_trans (le_max_right _ _) hM)
  simp only [Function.comp_apply] at h3
  set x : ℝ := ((2 * M : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have e : (x ^ (α / 2)) ^ ((2 - α) / (α / 2)) = x ^ (2 - α) := by
    rw [← Real.rpow_mul hx0]; congr 1; field_simp
  rw [e] at h3
  have e2 : C * x ^ (2 - α) * Real.exp (-(c * x ^ (α / 2)))
      = C * (x ^ (2 - α) * Real.exp (-(c / 2) * x ^ (α / 2)))
        * Real.exp (-(c / 2 * x ^ (α / 2))) := by
    have : Real.exp (-(c * x ^ (α / 2)))
        = Real.exp (-(c / 2) * x ^ (α / 2)) * Real.exp (-(c / 2 * x ^ (α / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [e2]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h3

/-- Table row `α = 1` as written in the paper: `|δ| ≤ exp(-c √(L / log L))`. -/
theorem chain_theoremA_alphaOne_pure (lam K g c₀ : ℝ)
    (hlam : 0 < lam) (hK : 0 < K) (hg : 0 < g) (hc : 0 < c₀) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) → (∀ r : ℕ, 1 ≤ r → f r ≤ K / r) →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp →
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm →
      ChainOrder c₀ ψp → ChainOrder c₀ ψm →
      |Em - Ep| ≤ Real.exp (-(c * Real.sqrt ((2 * M : ℕ) / Real.log (2 * M : ℕ)))) := by
  obtain ⟨C, hC, c, hc', M₁, h⟩ := chain_theoremA_alphaOne lam K g c₀ hlam hK hg hc
  have t1 : Filter.Tendsto (fun M : ℕ => ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun M => by simp; omega) Filter.tendsto_id)
  have key : ∀ᶠ x : ℝ in Filter.atTop,
      C * x * (1 + Real.log x) * Real.exp (-(c * Real.sqrt (x / (1 + Real.log x))))
        ≤ Real.exp (-(c / 2 * Real.sqrt (x / Real.log x))) := by
    set ε := min 1 (c / 20) with hε
    have hε0 : 0 < ε := lt_min one_pos (by linarith)
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound hε0
    have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
      (Real.log C / ε)
    filter_upwards [hlog, hbig, Filter.eventually_ge_atTop (Real.exp 1)] with x h1 h2 h3
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) h3
    have hx0 : 0 < x := by linarith
    have hL1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    set l := Real.log x with hl
    set y := x ^ (1 / 4 : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
    have hy1 : 1 ≤ y := Real.one_le_rpow hx1 (by norm_num)
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hy0.le] at h1
    have hly : l ≤ y := h1.trans (mul_le_of_le_one_left hy0.le (min_le_left _ _))
    set u := Real.sqrt (x / l) with hu
    have hyu : y ≤ u := by
      rw [hu]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by linarith)]
      have h4 : y ^ 4 = x := by
        rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc y ^ 2 * l ≤ y ^ 2 * y := mul_le_mul_of_nonneg_left hly (sq_nonneg _)
        _ = y ^ 3 := by ring
        _ ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
        _ = x := h4
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0.7 * u ≤ Real.sqrt (x / (1 + l)) := by
      apply Real.le_sqrt_of_sq_le
      have h5 : u ^ 2 = x / l := Real.sq_sqrt (div_nonneg hx0.le (by linarith))
      rw [mul_pow, h5, le_div_iff₀ (by linarith)]
      have h6 : x / l * (1 + l) ≤ 2 * x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have hlogC : Real.log C ≤ ε * u := by
      rw [div_le_iff₀ hε0] at h2
      nlinarith [mul_le_mul_of_nonneg_left hyu hε0.le]
    have hlu : l ≤ ε * u := h1.trans (mul_le_mul_of_nonneg_left hyu hε0.le)
    have hll : Real.log (1 + l) ≤ l := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + l)
      linarith
    have hpre : C * x * (1 + l) = Real.exp (Real.log C + l + Real.log (1 + l)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hC, hl, Real.exp_log hx0,
        Real.exp_log (by linarith)]
    rw [hpre, ← Real.exp_add, Real.exp_le_exp]
    have h7 : ε * u ≤ c / 20 * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0
    have h8 := mul_le_mul_of_nonneg_left hv hc'.le
    nlinarith [mul_nonneg hc'.le hu0]
  obtain ⟨M₂, h₂⟩ := Filter.eventually_atTop.mp (t1.eventually key)
  refine ⟨c / 2, by linarith, max M₁ M₂, fun M _ hM f hf hfK Ep Em ψp ψm hp hm op om => ?_⟩
  exact (h M (le_trans (le_max_left _ _) hM) f hf hfK Ep Em ψp ψm hp hm op om).trans
    (h₂ M (le_trans (le_max_right _ _) hM))

end Chain

/-! ## Part 4: the gap hypothesis -/

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic-form hypothesis follows from the spectral statement "every eigenvalue of
the sector with eigenvector orthogonal to `ψ` is at least `E + g`". -/
theorem isSectorGround_of_spectrum (H : Matrix ι ι ℝ) (S : ι → ι)
    (hsymm : ∀ a b, H a b = H b a) (hS : Function.Involutive S)
    (hcomm : ∀ a b, H (S a) (S b) = H a b) (s E g : ℝ) (ψ : ι → ℝ)
    (hψ : InSector S s ψ) (hn : ψ ⬝ᵥ ψ = 1) (heig : H *ᵥ ψ = E • ψ)
    (hspec : ∀ (μ : ℝ) (v : ι → ℝ), v ≠ 0 → InSector S s v → ψ ⬝ᵥ v = 0 →
      H *ᵥ v = μ • v → E + g ≤ μ) :
    IsSectorGround H S s E g ψ := by
  refine ⟨hψ, hn, heig, fun φ hφ => ?_⟩
  have hH : H.IsHermitian := by
    ext a b; simp [conjTranspose_apply, hsymm b a]
  set T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin H with hTdef
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have Tapp : ∀ v : EuclideanSpace ℝ ι, (T v).ofLp = H *ᵥ v.ofLp := fun v => by
    simp [hTdef]
  -- the sector vectors orthogonal to `ψ`
  let V : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {v | InSector S s v.ofLp ∧ ψ ⬝ᵥ v.ofLp = 0}
      zero_mem' := ⟨fun a => by simp, by simp⟩
      add_mem' := fun {u v} hu hv =>
        ⟨fun a => by simp [hu.1 a, hv.1 a, mul_add], by simp [dotProduct_add, hu.2, hv.2]⟩
      smul_mem' := fun c v hv =>
        ⟨fun a => by simp [hv.1 a]; ring, by simp [hv.2]⟩ }
  have dot_symm : ∀ u v : ι → ℝ, u ⬝ᵥ (H *ᵥ v) = (H *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec]
    have : Hᵀ = H := by
      ext a b; simp [hsymm b a]
    rw [← mulVec_transpose, this]
  have hsector : ∀ v : ι → ℝ, InSector S s v → InSector S s (H *ᵥ v) := by
    intro v hv a
    simp only [mulVec, dotProduct]
    rw [mul_sum]
    refine (Equiv.sum_comp (Function.Involutive.toPerm S hS)
      (fun b => H (S a) b * v b)).symm.trans (sum_congr rfl fun b _ => ?_)
    simp only [Function.Involutive.coe_toPerm, hcomm, hv b]; ring
  have inv : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [Tapp]; exact hsector _ hv.1
    · rw [Tapp, dot_symm, heig, smul_dotProduct, hv.2, smul_zero]
  have hR : (T.restrict inv).IsSymmetric := hT.restrict_invariant inv
  set b := hR.eigenvectorBasis (rfl : Module.finrank ℝ V = Module.finrank ℝ V) with hb
  set μ := hR.eigenvalues (rfl : Module.finrank ℝ V = Module.finrank ℝ V) with hμ
  have hinner : ∀ u v : EuclideanSpace ℝ ι, inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hev : ∀ i, E + g ≤ μ i := by
    intro i
    have h1 : T.restrict inv (b i) = μ i • b i := hR.apply_eigenvectorBasis rfl i
    have h2 : H *ᵥ ((b i : EuclideanSpace ℝ ι).ofLp)
        = μ i • (b i : EuclideanSpace ℝ ι).ofLp := by
      have := congrArg (fun w : V => (w : EuclideanSpace ℝ ι).ofLp) h1
      simpa [LinearMap.restrict_apply, Tapp] using this
    have h3 : (b i : EuclideanSpace ℝ ι).ofLp ≠ 0 := by
      intro h
      have h4 : (b i : EuclideanSpace ℝ ι) = 0 := by
        apply (WithLp.ofLp_injective 2)
        simpa using h
      have h5 : b i = 0 := by exact_mod_cast h4
      exact b.toBasis.ne_zero i (by simpa using h5)
    exact hspec _ _ h3 (b i).2.1 (b i).2.2 h2
  have low : ∀ v : V, (E + g) * inner ℝ v v ≤ inner ℝ v (T.restrict inv v) := by
    intro v
    rw [← b.sum_inner_mul_inner v v, ← b.sum_inner_mul_inner v (T.restrict inv v), mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : inner ℝ (b i) (T.restrict inv v) = μ i * inner ℝ (b i) v := by
      rw [← hR (b i) v, hb, hR.apply_eigenvectorBasis, inner_smul_left]
      simp [hμ]
    rw [h1, real_inner_comm (b i) v]
    have := mul_le_mul_of_nonneg_right (hev i) (mul_self_nonneg (inner ℝ (b i) v))
    linarith
  -- decompose φ
  set c := ψ ⬝ᵥ φ with hc
  set w : ι → ℝ := φ - c • ψ with hw
  have hwψ : ψ ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
  have hwsec : InSector S s w := by
    intro a
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hφ a, hψ a]; ring
  have hwV : WithLp.toLp 2 w ∈ V := ⟨by simpa using hwsec, by simpa using hwψ⟩
  have hlow := low ⟨_, hwV⟩
  have e1 : inner ℝ (⟨_, hwV⟩ : V) ⟨_, hwV⟩ = w ⬝ᵥ w := by
    rw [Submodule.coe_inner, hinner]
  have e2 : inner ℝ (⟨_, hwV⟩ : V) (T.restrict inv ⟨_, hwV⟩) = w ⬝ᵥ (H *ᵥ w) := by
    rw [Submodule.coe_inner, hinner]
    simp [LinearMap.restrict_apply, Tapp]
  rw [e1, e2] at hlow
  have hφw : φ = w + c • ψ := by rw [hw]; abel
  have hwψ' : w ⬝ᵥ ψ = 0 := by rw [dotProduct_comm]; exact hwψ
  have n1 : φ ⬝ᵥ φ = w ⬝ᵥ w + c ^ 2 := by
    rw [hφw]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hn, hwψ, hwψ', smul_eq_mul]
    ring
  have n2 : φ ⬝ᵥ (H *ᵥ φ) = w ⬝ᵥ (H *ᵥ w) + E * c ^ 2 := by
    have x1 : ψ ⬝ᵥ (H *ᵥ w) = 0 := by
      rw [dot_symm, heig, smul_dotProduct, hwψ, smul_zero]
    rw [hφw]
    simp only [mulVec_add, mulVec_smul, heig, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hn, x1, hwψ', smul_eq_mul]
    ring
  rw [n1, n2]
  nlinarith [hlow]

end Gap

/-! ## Part 4b: the hypotheses can be satisfied

At `λ = 0` the two cat states are sector ground states with `g = 4` and `c₀ = 1` for every
even length, so the hypotheses of `splitting_le_exp` are not contradictory. -/

section NonVacuous

variable {L : ℕ} [NeZero L]

lemma two_walls (σ : Fin L → Bool) (h0 : σ ≠ fun _ => false) (h1 : σ ≠ fun _ => true) :
    ∑ j, z σ j * z σ (j + 1) ≤ (L : ℝ) - 4 := by
  set W := univ.filter fun j : Fin L => σ j ≠ σ (j + 1) with hW
  have hsum : ∑ j, z σ j * z σ (j + 1) = (L : ℝ) - 2 * W.card := by
    have : ∀ j, z σ j * z σ (j + 1) = 1 - 2 * (if σ j ≠ σ (j + 1) then (1 : ℝ) else 0) := by
      intro j; unfold z
      cases σ j <;> cases σ (j + 1) <;> norm_num
    simp only [this, sum_sub_distrib, ← mul_sum, sum_boole, hW]
    simp
  have hsq : ∀ j, z σ j * z σ j = 1 := fun j => by
    unfold z; cases σ j <;> norm_num
  have hprod : ∏ j, z σ j * z σ (j + 1) = 1 := by
    rw [prod_mul_distrib]
    have : ∏ j, z σ (j + 1) = ∏ j, z σ j :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin L)) (z σ)
    rw [this, ← prod_mul_distrib, prod_eq_one fun j _ => hsq j]
  have hpar : (-1 : ℝ) ^ W.card = 1 := by
    have : ∀ j, z σ j * z σ (j + 1) = if σ j ≠ σ (j + 1) then (-1 : ℝ) else 1 := by
      intro j; unfold z
      cases σ j <;> cases σ (j + 1) <;> norm_num
    have h : (-1 : ℝ) ^ W.card = ∏ j, z σ j * z σ (j + 1) := by
      simp only [this]
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    exact h.trans hprod
  have heven : Even W.card := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hpar
  have hpos : W.card ≠ 0 := by
    intro h
    have hall : ∀ j : Fin L, σ j = σ (j + 1) := by
      intro j
      have h2 := card_eq_zero.mp h
      by_contra hc
      have : j ∈ W := by rw [hW, mem_filter]; exact ⟨mem_univ _, hc⟩
      rw [h2] at this
      exact notMem_empty _ this
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 :=
      ⟨L - 1, by have := NeZero.ne L; omega⟩
    subst hn
    have hconst : ∀ j : Fin (n + 1), σ j = σ 0 := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have := hall i.castSucc
        rw [Fin.coeSucc_eq_succ] at this
        rw [← this, ih]
    cases hb : σ 0
    · exact h0 (funext fun j => by rw [hconst j, hb])
    · exact h1 (funext fun j => by rw [hconst j, hb])
  have h2 : 2 ≤ W.card := by
    obtain ⟨k, hk⟩ := heven; omega
  have h2' : (2 : ℝ) ≤ W.card := by exact_mod_cast h2
  rw [hsum]; linarith

/-- Cat state `(|up⟩ + s |down⟩)/√2`. -/
noncomputable def cat (s : ℝ) : (Fin L → Bool) → ℝ := fun σ =>
  if σ = fun _ => false then (Real.sqrt 2)⁻¹
  else if σ = fun _ => true then s * (Real.sqrt 2)⁻¹ else 0

lemma up_ne_down : (fun _ : Fin L => false) ≠ fun _ => true := fun h =>
  Bool.false_ne_true (congrFun h 0)

lemma sum_cat (s : ℝ) (φ : (Fin L → Bool) → ℝ) :
    ∑ σ, cat s σ * φ σ
      = (Real.sqrt 2)⁻¹ * (φ (fun _ => false) + s * φ (fun _ => true)) := by
  have hne : (fun _ : Fin L => false) ≠ fun _ => true := up_ne_down
  have : ∀ σ : Fin L → Bool, cat s σ * φ σ
      = (if σ = (fun _ => false) then (Real.sqrt 2)⁻¹ * φ (fun _ => false) else 0)
        + (if σ = (fun _ => true) then s * (Real.sqrt 2)⁻¹ * φ (fun _ => true) else 0) := by
    intro σ
    unfold cat
    by_cases h1 : σ = fun _ => false
    · subst h1; simp [hne]
    by_cases h2 : σ = fun _ => true
    · subst h2; simp [hne.symm]
    simp [h1, h2]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

theorem cat_ground (f : ℕ → ℝ) (s : ℝ) (hs : s ^ 2 = 1) :
    IsSectorGround (chainH (L := L) 0 f) flipAll s (-(L : ℝ)) 4 (cat s) := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hne : (fun _ : Fin L => false) ≠ fun _ => true := up_ne_down
  have fu : flipAll (fun _ : Fin L => false) = fun _ => true := rfl
  have fd : flipAll (fun _ : Fin L => true) = fun _ => false := rfl
  set D : (Fin L → Bool) → ℝ := fun σ => -∑ j, z σ j * z σ (j + 1) with hD
  have Hmul : ∀ (v : (Fin L → Bool) → ℝ) σ, (chainH (L := L) 0 f *ᵥ v) σ = D σ * v σ := by
    intro v σ
    simp only [mulVec, dotProduct, chainH, of_apply, zero_mul, add_zero, ite_mul,
      sum_ite_eq, mem_univ, if_true, hD]
  have Du : D (fun _ => false) = -(L : ℝ) := by simp [hD, z]
  have Dd : D (fun _ => true) = -(L : ℝ) := by simp [hD, z]
  have sector : InSector flipAll s (cat (L := L) s) := by
    intro σ
    by_cases h1 : σ = fun _ => false
    · subst h1; rw [fu]; simp [cat, hne.symm]
    by_cases h2 : σ = fun _ => true
    · subst h2; rw [fd]; simp [cat, hne.symm]
      linear_combination -(Real.sqrt 2)⁻¹ * hs
    have h3 : flipAll σ ≠ fun _ => false := fun h =>
      h2 (by rw [← flipAll_flipAll σ, h, fu])
    have h4 : flipAll σ ≠ fun _ => true := fun h =>
      h1 (by rw [← flipAll_flipAll σ, h, fd])
    simp [cat, h1, h2, h3, h4]
  refine ⟨sector, ?_, ?_, ?_⟩
  · unfold dotProduct
    rw [sum_cat]
    simp only [cat, if_true, if_neg hne.symm]
    linear_combination (1 + s ^ 2) * hr + (1 / 2) * hs
  · funext σ
    rw [Hmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h1 : σ = fun _ => false
    · subst h1; rw [Du]
    by_cases h2 : σ = fun _ => true
    · subst h2; rw [Dd]
    simp [cat, h1, h2]
  · intro φ hφ
    have hd : φ (fun _ => true) = s * φ (fun _ => false) := by
      rw [← fu]; exact hφ _
    have h1 : cat (L := L) s ⬝ᵥ φ = (Real.sqrt 2)⁻¹ * (2 * φ (fun _ => false)) := by
      unfold dotProduct
      rw [sum_cat, hd]
      linear_combination ((Real.sqrt 2)⁻¹ * φ (fun _ => false)) * hs
    have h2 : (cat (L := L) s ⬝ᵥ φ) ^ 2 = 2 * φ (fun _ => false) ^ 2 := by
      rw [h1]; linear_combination (4 * φ (fun _ => false) ^ 2) * hr
    have h3 : 4 * (φ ⬝ᵥ φ - (cat (L := L) s ⬝ᵥ φ) ^ 2)
        ≤ ∑ σ, (D σ + L) * φ σ ^ 2 := by
      have hpt : ∀ σ : Fin L → Bool, 4 * φ σ ^ 2
          - (if σ = (fun _ => false) then 4 * φ (fun _ => false) ^ 2 else 0)
          - (if σ = (fun _ => true) then 4 * φ (fun _ => true) ^ 2 else 0)
          ≤ (D σ + L) * φ σ ^ 2 := by
        intro σ
        by_cases a : σ = fun _ => false
        · subst a; rw [Du]; simp [hne]
        by_cases b : σ = fun _ => true
        · subst b; rw [Dd]; simp [hne.symm]
        rw [if_neg a, if_neg b, sub_zero, sub_zero]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := two_walls σ a b
        simp only [hD]; linarith
      have := sum_le_sum (s := univ) fun σ _ => hpt σ
      simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum] at this
      rw [sum_sq_eq_dot] at this
      have e : φ (fun _ => true) ^ 2 = φ (fun _ => false) ^ 2 := by
        rw [hd, mul_pow, hs, one_mul]
      rw [h2]
      linarith
    refine h3.trans_eq ?_
    have e : φ ⬝ᵥ (chainH (L := L) 0 f *ᵥ φ) = ∑ σ, D σ * φ σ ^ 2 := by
      unfold dotProduct
      exact sum_congr rfl fun σ _ => by rw [Hmul]; ring
    rw [e, ← sum_sq_eq_dot, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun σ _ => by ring

theorem cat_order (s : ℝ) (hs : s ^ 2 = 1) : ChainOrder (L := L) 1 (cat s) := by
  unfold ChainOrder
  have : ∑ σ, cat (L := L) s σ ^ 2 * (∑ i, z σ i) ^ 2
      = ∑ σ, cat (L := L) s σ * (cat s σ * (∑ i, z σ i) ^ 2) :=
    sum_congr rfl fun σ _ => by ring
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hne : (fun _ : Fin L => false) ≠ fun _ => true := up_ne_down
  have zu : (∑ i : Fin L, z (fun _ => false) i) = L := by simp [z]
  have zd : (∑ i : Fin L, z (fun _ => true) i) = -L := by simp [z]
  rw [this, sum_cat]
  simp only [cat, if_true, if_neg hne.symm, zu, zd]
  apply le_of_eq
  linear_combination -((L : ℝ) ^ 2 * (1 + s ^ 2)) * hr - ((L : ℝ) ^ 2 / 2) * hs

end NonVacuous

/-- All hypotheses of `splitting_le_exp` hold simultaneously, for every `M ≥ 20`. -/
theorem hypotheses_satisfiable (M : ℕ) [NeZero M] (hM : 20 ≤ M) :
    ∃ (Λ g c₀ Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      Admissible (chainH (L := 2 * M) 0 fun _ => 0) flipAll down M Λ ∧
      0 < g ∧ 0 < c₀ ∧ g ≤ Λ ∧ 1600 * Λ ≤ c₀ * g * (2 * (M : ℝ)) ^ 2 ∧
      IsSectorGround (chainH 0 fun _ => 0) flipAll 1 Ep g ψp ∧
      IsSectorGround (chainH 0 fun _ => 0) flipAll (-1) Em g ψm ∧
      Ordered down M c₀ ψp ∧ Ordered down M c₀ ψm := by
  refine ⟨4, 4, 1, _, _, cat 1, cat (-1),
    chain_admissible M 0 _ le_rfl (fun _ => le_rfl) 4 (by simp), by norm_num, by norm_num,
    le_rfl, ?_, cat_ground _ 1 (by norm_num), cat_ground _ (-1) (by norm_num),
    ordered_of_chainOrder (cat_order 1 (by norm_num)),
    ordered_of_chainOrder (cat_order (-1) (by norm_num))⟩
  have : (20 : ℝ) ≤ M := by exact_mod_cast hM
  nlinarith


/-! ## Part 5: Step A, the interaction is bounded below by `-b L` -/

section StepA

variable {L : ℕ}

/-- `V = ∑_{i≠j} f(d_ij) X_i X_j` in the `Z` basis: `chainH` without the diagonal term. -/
def Vmat (f : ℕ → ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  Matrix.of fun σ τ =>
    ∑ i, ∑ j, if i ≠ j ∧ τ = flipAt i (flipAt j σ) then f (ringDist i j) else 0

/-- `H = H(λ = 0) + λ V`. -/
lemma chainH_eq [NeZero L] (lam : ℝ) (f : ℕ → ℝ) :
    chainH (L := L) lam f = chainH 0 f + lam • Vmat f := by
  ext σ τ
  simp [chainH, Vmat]

/-- Profile assumption on `{1, …, M}`: nonnegative, nonincreasing and convex.
(The value `f 0` is never used by `chainH`.) -/
structure Profile (M : ℕ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ f r
  anti : ∀ r, 1 ≤ r → r + 1 ≤ M → f (r + 1) ≤ f r
  convex : ∀ r, 1 ≤ r → r + 2 ≤ M → 2 * f (r + 1) ≤ f r + f (r + 2)

/-- `b = 2 f(1) - f(2)`. -/
def bcoef (f : ℕ → ℝ) : ℝ := 2 * f 1 - f 2

lemma bcoef_nonneg {M : ℕ} {f : ℕ → ℝ} (hM : 2 ≤ M) (hf : Profile M f) : 0 ≤ bcoef f := by
  have h1 : f 2 ≤ f 1 := hf.anti 1 le_rfl hM
  have h2 := hf.nonneg 2
  unfold bcoef
  linarith

/-- The profile extended by `w 0 = b`, constant beyond `M`. -/
def wext (M : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ := if r = 0 then bcoef f else f (min r M)

/-- Second differences of `wext`. -/
def acoef (M : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  wext M f (k - 1) - 2 * wext M f k + wext M f (k + 1)

lemma acoef_nonneg {M : ℕ} {f : ℕ → ℝ} (hM : 2 ≤ M) (hf : Profile M f) {k : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ M) : 0 ≤ acoef M f k := by
  unfold acoef wext
  rw [if_neg (by omega : k ≠ 0), if_neg (by omega : k + 1 ≠ 0), min_eq_left h2]
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    rw [if_pos (by omega), min_eq_left (by omega : 1 + 1 ≤ M)]
    unfold bcoef
    norm_num
  rw [if_neg (by omega : k - 1 ≠ 0), min_eq_left (by omega : k - 1 ≤ M)]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases eq_or_lt_of_le h2 with h3 | h3
  · rw [min_eq_right (by omega : M ≤ n + 1 + 1), ← h3]
    have := hf.anti n (by omega) (by omega)
    linarith
  · rw [min_eq_left (by omega : n + 1 + 1 ≤ M)]
    have := hf.convex n (by omega) (by omega)
    have e : n + 1 + 1 = n + 2 := by omega
    rw [e]
    linarith

lemma sum_acoef (M : ℕ) (f : ℕ → ℝ) (d n : ℕ) (h : d ≤ n) :
    ∑ k ∈ Ico (d + 1) (n + 1), acoef M f k
      = (wext M f d - wext M f (d + 1)) - (wext M f n - wext M f (n + 1)) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega), ih]
    simp only [acoef, Nat.add_sub_cancel]
    ring

/-- `w(d) = w(M) + ∑_{k=1}^{M} a_k (k - d)_+` for `d ≤ M`. -/
lemma wext_decomp {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) {d : ℕ} (hd : d ≤ M) :
    wext M f d = wext M f M + ∑ k ∈ Ico 1 (M + 1), acoef M f k * ((k - d : ℕ) : ℝ) := by
  induction hd using Nat.decreasingInduction with
  | self =>
    rw [sum_eq_zero, add_zero]
    intro k hk
    rw [mem_Ico] at hk
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
  | of_succ d hd ih =>
    have e : ∀ k, acoef M f k * ((k - d : ℕ) : ℝ)
        = acoef M f k * ((k - (d + 1) : ℕ) : ℝ) + (if d + 1 ≤ k then acoef M f k else 0) := by
      intro k
      split_ifs with h
      · have : k - d = k - (d + 1) + 1 := by omega
        rw [this]; push_cast; ring
      · have h1 : k - d = 0 := by omega
        have h2 : k - (d + 1) = 0 := by omega
        rw [h1, h2, add_zero]
    have e2 : (Ico 1 (M + 1)).filter (fun k => d + 1 ≤ k) = Ico (d + 1) (M + 1) := by
      ext k; simp only [mem_filter, mem_Ico]; omega
    have e3 : wext M f (M + 1) = wext M f M := by
      unfold wext
      rw [if_neg (by omega), if_neg (by omega), min_eq_right (by omega), min_self]
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← sum_filter, e2,
      sum_acoef M f d M (by omega), e3]
    linarith

lemma ringDist_eq [NeZero L] (i j : Fin L) :
    ringDist i j = min (j - i).val (L - (j - i).val) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold ringDist Nat.dist
  rcases le_or_gt i j with h | h
  · rw [Fin.sub_val_of_le h]
    have : i.val ≤ j.val := h
    omega
  · rw [Fin.coe_sub_iff_lt.mpr h]
    have : j.val < i.val := h
    omega

/-- Number of common sites of the arcs of length `k` starting at `i` and at `j`. -/
lemma card_arcs (M : ℕ) [NeZero M] (i j : Fin (2 * M)) (k : ℕ) (hk : k ≤ M) :
    (univ.filter fun x : Fin (2 * M) => (x - i).val < k ∧ (x - j).val < k).card
      = k - ringDist i j := by
  rw [ringDist_eq]
  set t := j - i with ht
  have h1 : (univ.filter fun x : Fin (2 * M) => (x - i).val < k ∧ (x - j).val < k).card
      = (univ.filter fun y : Fin (2 * M) => y.val < k ∧ (y - t).val < k).card := by
    refine card_equiv (Equiv.subRight i) fun x => ?_
    have : x - i - t = x - j := by rw [ht]; abel
    simp [this]
  have htlt := t.isLt
  have h2 : (univ.filter fun y : Fin (2 * M) => y.val < k ∧ (y - t).val < k).map
      Fin.valEmbedding = Ico t.val k ∪ range (k + t.val - 2 * M) := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_union,
      mem_Ico, mem_range]
    have hsub : ∀ y : Fin (2 * M), (y - t).val
        = if t.val ≤ y.val then y.val - t.val else 2 * M + y.val - t.val := by
      intro y
      split_ifs with h
      · exact Fin.sub_val_of_le h
      · rw [Fin.coe_sub_iff_lt.mpr (show y < t from not_le.mp h)]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      rw [hsub] at hy'
      have := y.isLt
      split_ifs at hy' <;> omega
    · intro h
      have hn : n < 2 * M := by omega
      refine ⟨⟨n, hn⟩, ?_, rfl⟩
      rw [hsub]
      simp only
      split_ifs <;> omega
  rw [h1, ← card_map Fin.valEmbedding, h2, card_union_of_disjoint, Nat.card_Ico, card_range]
  · omega
  · rw [disjoint_left]
    intro n hn hn'
    rw [mem_Ico] at hn
    rw [mem_range] at hn'
    omega

lemma ringDist_le (i j : Fin L) : ringDist i j ≤ L / 2 := by
  unfold ringDist; omega

lemma ringDist_eq_zero {i j : Fin L} : ringDist i j = 0 ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold ringDist Nat.dist
  rw [Fin.ext_iff]
  omega

/-- The matrix `w(d_ij)` is positive semidefinite (it is a sum of Gram matrices). -/
lemma wext_psd (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (v : Fin (2 * M) → ℝ) :
    0 ≤ ∑ i, ∑ j, wext M f (ringDist i j) * (v i * v j) := by
  have gram : ∀ k, k ≤ M → ∑ i, ∑ j, ((k - ringDist i j : ℕ) : ℝ) * (v i * v j)
      = ∑ x : Fin (2 * M), (∑ i, if (x - i).val < k then v i else 0) ^ 2 := by
    intro k hk
    have e : ∀ i j : Fin (2 * M), ((k - ringDist i j : ℕ) : ℝ) * (v i * v j)
        = ∑ x : Fin (2 * M),
          (if (x - i).val < k then v i else 0) * (if (x - j).val < k then v j else 0) := by
      intro i j
      rw [← card_arcs M i j k hk, ← sum_boole, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : (x - i).val < k <;> by_cases h2 : (x - j).val < k <;> simp [h1, h2]
    simp only [e, sq, sum_mul_sum]
    rw [eq_comm, sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hd : ∀ i j : Fin (2 * M), ringDist i j ≤ M := fun i j =>
    (ringDist_le i j).trans (by omega)
  have split : ∑ i, ∑ j, wext M f (ringDist i j) * (v i * v j)
      = wext M f M * (∑ i, v i) ^ 2
        + ∑ k ∈ Ico 1 (M + 1), acoef M f k *
          ∑ i, ∑ j, ((k - ringDist i j : ℕ) : ℝ) * (v i * v j) := by
    have e : ∀ i j : Fin (2 * M), wext M f (ringDist i j) * (v i * v j)
        = wext M f M * (v i * v j)
          + ∑ k ∈ Ico 1 (M + 1),
              acoef M f k * (((k - ringDist i j : ℕ) : ℝ) * (v i * v j)) := by
      intro i j
      rw [wext_decomp (by omega) f (hd i j), add_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    simp only [e, sum_add_distrib]
    congr 1
    · rw [sq, sum_mul_sum, mul_sum]
      simp only [mul_sum]
    · simp only [mul_sum]
      rw [sum_congr rfl fun i _ => sum_comm]
      exact sum_comm
  rw [split]
  refine add_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sum_nonneg fun k hk => ?_)
  · unfold wext
    rw [if_neg (by omega)]
    exact hf.nonneg _
  · rw [mem_Ico] at hk
    rw [gram k (by omega)]
    exact mul_nonneg (acoef_nonneg hM hf hk.1 (by omega))
      (sum_nonneg fun x _ => sq_nonneg _)

lemma flipAt_flipAt (i : Fin L) (σ : Fin L → Bool) : flipAt i (flipAt i σ) = σ := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipAt]
  · simp [flipAt, h]

lemma flipAt_comm (i j : Fin L) (σ : Fin L → Bool) :
    flipAt i (flipAt j σ) = flipAt j (flipAt i σ) := by
  by_cases hij : i = j
  · subst hij; rfl
  funext k
  by_cases h1 : k = i
  · subst h1; simp [flipAt, hij]
  by_cases h2 : k = j
  · subst h2; simp [flipAt, h1]
  simp [flipAt, h1, h2]

lemma Vmat_mulVec (f : ℕ → ℝ) (φ : (Fin L → Bool) → ℝ) (σ : Fin L → Bool) :
    (Vmat f *ᵥ φ) σ
      = ∑ i, ∑ j, if i ≠ j then f (ringDist i j) * φ (flipAt i (flipAt j σ)) else 0 := by
  simp only [mulVec, dotProduct, Vmat, of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j
  · simp [h, ite_mul]
  · simp [h]

/-- `⟨φ, V φ⟩` as a sum over pairs of sites. -/
lemma Vmat_form (f : ℕ → ℝ) (φ : (Fin L → Bool) → ℝ) :
    φ ⬝ᵥ (Vmat f *ᵥ φ)
      = ∑ i, ∑ j, if i ≠ j then
          f (ringDist i j) * ∑ σ, φ (flipAt i σ) * φ (flipAt j σ) else 0 := by
  unfold dotProduct
  simp only [Vmat_mulVec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j
  · simp only [if_pos h]
    have hinv : Function.Involutive (flipAt i) := flipAt_flipAt i
    refine (Equiv.sum_comp (hinv.toPerm _)
      (fun σ => φ σ * (f (ringDist i j) * φ (flipAt i (flipAt j σ))))).symm.trans
      (sum_congr rfl fun σ _ => ?_)
    simp only [Function.Involutive.coe_toPerm]
    rw [flipAt_comm j i, flipAt_flipAt]
    ring
  · simp only [if_neg h, mul_zero, sum_const_zero]

/-- **Step A.** `V ≥ -b L`, with `b = 2 f(1) - f(2)` and `L = 2M ≥ 4`. -/
theorem stepA (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (φ : (Fin (2 * M) → Bool) → ℝ) :
    -(bcoef f * (2 * M : ℕ)) * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (Vmat f *ᵥ φ) := by
  have psd : 0 ≤ ∑ σ : Fin (2 * M) → Bool, ∑ i, ∑ j,
      wext M f (ringDist i j) * (φ (flipAt i σ) * φ (flipAt j σ)) :=
    sum_nonneg fun σ _ => wext_psd M hM f hf fun i => φ (flipAt i σ)
  have swap : ∑ σ : Fin (2 * M) → Bool, ∑ i, ∑ j,
        wext M f (ringDist i j) * (φ (flipAt i σ) * φ (flipAt j σ))
      = ∑ i, ∑ j, wext M f (ringDist i j) * ∑ σ, φ (flipAt i σ) * φ (flipAt j σ) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have diag : ∀ i : Fin (2 * M), ∑ σ, φ (flipAt i σ) * φ (flipAt i σ) = φ ⬝ᵥ φ := by
    intro i
    have hinv : Function.Involutive (flipAt i) := flipAt_flipAt i
    exact Equiv.sum_comp (hinv.toPerm _) (fun σ => φ σ * φ σ)
  have pt : ∀ i j : Fin (2 * M),
      wext M f (ringDist i j) * ∑ σ, φ (flipAt i σ) * φ (flipAt j σ)
      = (if i ≠ j then f (ringDist i j) * ∑ σ, φ (flipAt i σ) * φ (flipAt j σ) else 0)
        + (if i = j then bcoef f * (φ ⬝ᵥ φ) else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_neg (by simp), if_pos rfl, zero_add, diag, ringDist_eq_zero.mpr rfl]
      simp [wext]
    · have h0 : ringDist i j ≠ 0 := fun h' => h (ringDist_eq_zero.mp h')
      have h1 : ringDist i j ≤ M := (ringDist_le i j).trans (by omega)
      rw [if_pos h, if_neg h, add_zero, wext, if_neg h0, min_eq_left h1]
  rw [swap] at psd
  simp only [pt, sum_add_distrib, sum_ite_eq, mem_univ, if_true] at psd
  rw [← Vmat_form, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at psd
  linarith

end StepA


/-! ## Part 6: Step B, the spectral gap of the full Hamiltonian -/

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `level H k` is the `k`-th eigenvalue of the Hermitian matrix `H` in **increasing** order,
counted with multiplicity: `level H 0` is the lowest, `level H 1` the second, `level H 2` the
third. It is Mathlib's `eigenvalues₀` (which is decreasing) read backwards. -/
noncomputable def level (H : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  if h : H.IsHermitian ∧ k < Fintype.card ι then h.1.eigenvalues₀ (Fin.rev ⟨k, h.2⟩) else 0

/-- Bulk gap: the third eigenvalue of `H` is at least `g` above the second one. -/
def SpectralGap (H : Matrix ι ι ℝ) (g : ℝ) : Prop :=
  H.IsHermitian ∧ 2 < Fintype.card ι ∧ level H 1 + g ≤ level H 2

lemma level_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {k : ℕ} (hk : k < Fintype.card ι) :
    level H k = hH.eigenvalues₀ (Fin.rev ⟨k, hk⟩) := by
  rw [level, dif_pos ⟨hH, hk⟩]

lemma level_mono {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {k l : ℕ} (hkl : k ≤ l)
    (hl : l < Fintype.card ι) : level H k ≤ level H l := by
  rw [level_eq hH (lt_of_le_of_lt hkl hl), level_eq hH hl]
  exact hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hkl)

/-- The numbers `level H k`, `k < card ι`, are the roots of the characteristic polynomial,
with multiplicity. -/
theorem charpoly_eq_prod_level {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H.charpoly = ∏ k : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (level H k)) := by
  rw [hH.charpoly_eq]
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  refine (Equiv.prod_comp (Fin.revPerm.trans e) _).symm.trans (prod_congr rfl fun k _ => ?_)
  rw [level_eq hH k.isLt]
  simp [Matrix.IsHermitian.eigenvalues, ← he]

/-- An orthonormal eigenbasis, ordered by increasing eigenvalue. -/
lemma exists_eigenbasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ b : Fin (Fintype.card ι) → ι → ℝ,
      (∀ k, H *ᵥ b k = level H k • b k) ∧
      (∀ k l, b k ⬝ᵥ b l = if k = l then 1 else 0) ∧
      (∀ u v : ι → ℝ, u ⬝ᵥ v = ∑ k, (b k ⬝ᵥ u) * (b k ⬝ᵥ v)) := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set B := hH.eigenvectorBasis with hB
  have hinner : ∀ u v : EuclideanSpace ℝ ι, inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  refine ⟨fun k => (B (e k.rev)).ofLp, fun k => ?_, fun k l => ?_, fun u v => ?_⟩
  · rw [hB, hH.mulVec_eigenvectorBasis]
    congr 1
    rw [level_eq hH k.isLt]
    simp [Matrix.IsHermitian.eigenvalues, ← he]
  · rw [← hinner, B.inner_eq_ite]
    simp [Fin.rev_inj]
  · have h := B.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    rw [hinner] at h
    refine h.symm.trans ?_
    refine (Equiv.sum_comp (Fin.revPerm.trans e) _).symm.trans (sum_congr rfl fun k _ => ?_)
    simp [hinner, dotProduct_comm]

omit [DecidableEq ι] in
lemma dot_mulVec_comm {H : Matrix ι ι ℝ} (hsymm : ∀ a b, H a b = H b a) (u v : ι → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = (H *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec]
  have : Hᵀ = H := by
    ext a b; simp [hsymm b a]
  rw [← mulVec_transpose, this]

omit [Fintype ι] [DecidableEq ι] in
lemma symm_of_isHermitian {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (a b : ι) : H a b = H b a := by
  have := congrFun (congrFun hH b) a
  simpa using this

omit [DecidableEq ι] in
lemma mulVec_flip (H : Matrix ι ι ℝ) (S : ι → ι) (hS : Function.Involutive S)
    (hcomm : ∀ a b, H (S a) (S b) = H a b) (v : ι → ℝ) (a : ι) :
    (H *ᵥ fun b => v (S b)) a = (H *ᵥ v) (S a) := by
  simp only [mulVec, dotProduct]
  refine (Equiv.sum_comp (hS.toPerm _) (fun b => H a b * v (S b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  simp only [Function.Involutive.coe_toPerm, hS b]
  rw [← hcomm, hS b]

omit [DecidableEq ι] in
lemma inSector_mulVec {H : Matrix ι ι ℝ} {S : ι → ι} (hS : Function.Involutive S)
    (hcomm : ∀ a b, H (S a) (S b) = H a b) {s : ℝ} {v : ι → ℝ} (hv : InSector S s v) :
    InSector S s (H *ᵥ v) := by
  intro a
  rw [← mulVec_flip H S hS hcomm, show (fun b => v (S b)) = s • v from funext hv, mulVec_smul]
  rfl

omit [DecidableEq ι] in
/-- The two sectors are orthogonal. -/
lemma sector_orthogonal {S : ι → ι} (hS : Function.Involutive S) {u v : ι → ℝ}
    (hu : InSector S 1 u) (hv : InSector S (-1) v) : u ⬝ᵥ v = 0 := by
  have h : ∑ a, u (S a) * v (S a) = ∑ a, u a * v a :=
    Equiv.sum_comp (hS.toPerm _) (fun a => u a * v a)
  have h2 : ∑ a, u (S a) * v (S a) = -∑ a, u a * v a := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by rw [hu a, hv a]; ring
  unfold dotProduct
  linarith

/-- `ψ` is a normalized eigenvector in the sector `s` whose energy `E` is the lowest one of
that sector. -/
structure IsSectorLowest (H : Matrix ι ι ℝ) (S : ι → ι) (s E : ℝ) (ψ : ι → ℝ) : Prop where
  sector : InSector S s ψ
  norm_one : ψ ⬝ᵥ ψ = 1
  eigen : H *ᵥ ψ = E • ψ
  lowest : ∀ φ : ι → ℝ, InSector S s φ → E * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (H *ᵥ φ)

/-- Every nonzero sector has a lowest eigenpair. -/
theorem exists_sectorLowest (H : Matrix ι ι ℝ) (S : ι → ι)
    (hsymm : ∀ a b, H a b = H b a) (hS : Function.Involutive S)
    (hcomm : ∀ a b, H (S a) (S b) = H a b) (s : ℝ)
    (hne : ∃ v : ι → ℝ, v ≠ 0 ∧ InSector S s v) :
    ∃ (E : ℝ) (ψ : ι → ℝ), IsSectorLowest H S s E ψ := by
  have hH : H.IsHermitian := by
    ext a b; simp [conjTranspose_apply, hsymm b a]
  set T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin H with hTdef
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have Tapp : ∀ v : EuclideanSpace ℝ ι, (T v).ofLp = H *ᵥ v.ofLp := fun v => by
    simp [hTdef]
  have hinner : ∀ u v : EuclideanSpace ℝ ι, inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  let V : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {v | InSector S s v.ofLp}
      zero_mem' := fun a => by simp
      add_mem' := fun {u v} hu hv a => by simp [hu a, hv a, mul_add]
      smul_mem' := fun c v hv a => by simp [hv a]; ring }
  have inv : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    show InSector S s (T v).ofLp
    rw [Tapp]; exact inSector_mulVec hS hcomm hv
  have hR : (T.restrict inv).IsSymmetric := hT.restrict_invariant inv
  set n := Module.finrank ℝ V with hn
  have hpos : 0 < n := by
    obtain ⟨v, hv0, hv⟩ := hne
    have hmem : WithLp.toLp 2 v ∈ V := hv
    have : (⟨_, hmem⟩ : V) ≠ 0 := by
      intro h
      apply hv0
      have := congrArg (fun w : V => (w : EuclideanSpace ℝ ι).ofLp) h
      simpa using this
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, this⟩
  set b := hR.eigenvectorBasis hn.symm with hb
  set μ := hR.eigenvalues hn.symm with hμ
  set i₀ : Fin n := ⟨n - 1, by omega⟩ with hi₀
  have hmin : ∀ i, μ i₀ ≤ μ i := fun i =>
    hR.eigenvalues_antitone hn.symm (show i ≤ i₀ from by
      have := i.isLt
      exact Fin.le_def.mpr (by simp [hi₀]; omega))
  set ψ : ι → ℝ := (b i₀ : EuclideanSpace ℝ ι).ofLp with hψ
  have eig : H *ᵥ ψ = μ i₀ • ψ := by
    have h1 : T.restrict inv (b i₀) = μ i₀ • b i₀ := hR.apply_eigenvectorBasis hn.symm i₀
    have := congrArg (fun w : V => (w : EuclideanSpace ℝ ι).ofLp) h1
    simpa [LinearMap.restrict_apply, Tapp] using this
  have norm : ψ ⬝ᵥ ψ = 1 := by
    have h := b.inner_eq_ite i₀ i₀
    rw [Submodule.coe_inner, hinner, if_pos rfl] at h
    exact h
  refine ⟨μ i₀, ψ, (b i₀).2, norm, eig, fun φ hφ => ?_⟩
  have hmem : WithLp.toLp 2 φ ∈ V := hφ
  set v : V := ⟨_, hmem⟩ with hv
  have low : μ i₀ * inner ℝ v v ≤ inner ℝ v (T.restrict inv v) := by
    rw [← b.sum_inner_mul_inner v v, ← b.sum_inner_mul_inner v (T.restrict inv v), mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : inner ℝ (b i) (T.restrict inv v) = μ i * inner ℝ (b i) v := by
      rw [← hR (b i) v, hb, hR.apply_eigenvectorBasis, inner_smul_left]
      simp [hμ]
    rw [h1, real_inner_comm (b i) v]
    have := mul_le_mul_of_nonneg_right (hmin i) (mul_self_nonneg (inner ℝ (b i) v))
    linarith
  have e1 : inner ℝ v v = φ ⬝ᵥ φ := by
    rw [Submodule.coe_inner, hinner]
  have e2 : inner ℝ v (T.restrict inv v) = φ ⬝ᵥ (H *ᵥ φ) := by
    rw [Submodule.coe_inner, hinner]
    simp [LinearMap.restrict_apply, Tapp, hv]
  rwa [e1, e2] at low

omit [DecidableEq ι] in
/-- Expansion of `(φ - (ψ·φ) ψ)` for an eigenvector `ψ`. -/
lemma complement_identities {H : Matrix ι ι ℝ} (hsymm : ∀ a b, H a b = H b a) {E : ℝ}
    {ψ φ : ι → ℝ} (hn : ψ ⬝ᵥ ψ = 1) (heig : H *ᵥ ψ = E • ψ) :
    let w := φ - (ψ ⬝ᵥ φ) • ψ
    ψ ⬝ᵥ w = 0 ∧ φ ⬝ᵥ φ = w ⬝ᵥ w + (ψ ⬝ᵥ φ) ^ 2 ∧
      φ ⬝ᵥ (H *ᵥ φ) = w ⬝ᵥ (H *ᵥ w) + E * (ψ ⬝ᵥ φ) ^ 2 := by
  intro w
  set c := ψ ⬝ᵥ φ with hc
  have hwψ : ψ ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, ← hc, sub_self]
  have hφw : φ = w + c • ψ := by
    show φ = φ - c • ψ + c • ψ
    abel
  have hwψ' : w ⬝ᵥ ψ = 0 := by rw [dotProduct_comm]; exact hwψ
  have x1 : ψ ⬝ᵥ (H *ᵥ w) = 0 := by
    rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, hwψ, smul_zero]
  refine ⟨hwψ, ?_, ?_⟩
  · conv_lhs => rw [hφw]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hn, hwψ, hwψ', smul_eq_mul]
    ring
  · conv_lhs => rw [hφw]
    simp only [mulVec_add, mulVec_smul, heig, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hn, x1, hwψ', smul_eq_mul]
    ring

/-- The lowest level bounds the quadratic form from below. -/
lemma level_zero_le {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (φ : ι → ℝ) :
    level H 0 * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (H *ᵥ φ) := by
  obtain ⟨b, heig, _, hpars⟩ := exists_eigenbasis hH
  have hsymm := symm_of_isHermitian hH
  rw [hpars φ φ, hpars φ (H *ᵥ φ), mul_sum]
  refine sum_le_sum fun k _ => ?_
  have e : b k ⬝ᵥ (H *ᵥ φ) = level H k * (b k ⬝ᵥ φ) := by
    rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, smul_eq_mul]
  rw [e]
  have := mul_le_mul_of_nonneg_right (level_mono hH (Nat.zero_le k.val) k.isLt)
    (mul_self_nonneg (b k ⬝ᵥ φ))
  linarith

/-- The lowest eigenvalue of `H` is attained in one of the two sectors. -/
lemma sector_le_level_zero {H : Matrix ι ι ℝ} {S : ι → ι} (hH : H.IsHermitian)
    (hS : Function.Involutive S) (hcomm : ∀ a b, H (S a) (S b) = H a b)
    (h0 : 0 < Fintype.card ι) {Ep Em : ℝ} {ψp ψm : ι → ℝ}
    (hp : IsSectorLowest H S 1 Ep ψp) (hm : IsSectorLowest H S (-1) Em ψm) :
    Ep ≤ level H 0 ∨ Em ≤ level H 0 := by
  obtain ⟨b, heig, horth, _⟩ := exists_eigenbasis hH
  set v := b ⟨0, h0⟩ with hv
  have hev : H *ᵥ v = level H 0 • v := heig _
  have hflip : H *ᵥ (fun a => v (S a)) = level H 0 • fun a => v (S a) := by
    funext a
    rw [mulVec_flip H S hS hcomm, hev]
    rfl
  have key : ∀ (s : ℝ), s * s = 1 → ∀ (E : ℝ) (ψ : ι → ℝ), IsSectorLowest H S s E ψ →
      (v + s • fun a => v (S a)) ≠ 0 → E ≤ level H 0 := by
    intro s hs E ψ h hne
    set w := v + s • fun a => v (S a) with hw
    have hsec : InSector S s w := by
      intro a
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS a]
      linear_combination (-(v (S a))) * hs
    have heigw : H *ᵥ w = level H 0 • w := by
      rw [hw, mulVec_add, mulVec_smul, hev, hflip, smul_add, smul_comm]
    have hpos : 0 < w ⬝ᵥ w :=
      lt_of_le_of_ne (sum_nonneg fun a _ => mul_self_nonneg _)
        (fun h => hne (dotProduct_self_eq_zero.mp h.symm))
    have := h.lowest w hsec
    rw [heigw, dotProduct_smul, smul_eq_mul] at this
    exact le_of_mul_le_mul_right this hpos
  by_cases h1 : (v + (1 : ℝ) • fun a => v (S a)) ≠ 0
  · exact Or.inl (key 1 (by norm_num) Ep ψp hp h1)
  refine Or.inr (key (-1) (by norm_num) Em ψm hm fun h2 => ?_)
  rw [not_not] at h1
  have hv0 : v = 0 := by
    funext a
    have a1 := congrFun h1 a
    have a2 := congrFun h2 a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a1 a2 ⊢
    linarith
  have := horth ⟨0, h0⟩ ⟨0, h0⟩
  rw [← hv, hv0, if_pos rfl, zero_dotProduct] at this
  exact zero_ne_one this

/-- If the two sector ground energies are within `g` of the lowest level and the full
spectrum has the gap `g`, they are the two lowest levels, and each sector has the gap `g`. -/
theorem two_lowest {H : Matrix ι ι ℝ} {S : ι → ι} (hS : Function.Involutive S)
    {g Ep Em : ℝ} {ψp ψm : ι → ℝ} (hgap : SpectralGap H g)
    (hp : IsSectorLowest H S 1 Ep ψp) (hm : IsSectorLowest H S (-1) Em ψm)
    (cp : Ep < level H 0 + g) (cm : Em < level H 0 + g) :
    IsSectorGround H S 1 Ep g ψp ∧ IsSectorGround H S (-1) Em g ψm ∧
      |Em - Ep| = level H 1 - level H 0 := by
  obtain ⟨hH, h3, hg23⟩ := hgap
  have hsymm := symm_of_isHermitian hH
  obtain ⟨b, heig, _, hpars⟩ := exists_eigenbasis hH
  set i0 : Fin (Fintype.card ι) := ⟨0, by omega⟩ with hi0
  set i1 : Fin (Fintype.card ι) := ⟨1, by omega⟩ with hi1
  have h01 : level H 0 ≤ level H 1 := level_mono hH (by omega) (by omega)
  have high : ∀ k : Fin (Fintype.card ι), k ≠ i0 → k ≠ i1 → level H 2 ≤ level H k := by
    intro k k0 k1
    refine level_mono hH ?_ k.isLt
    have a : k.val ≠ 0 := fun h => k0 (Fin.ext h)
    have b : k.val ≠ 1 := fun h => k1 (Fin.ext h)
    omega
  have two : ∀ F : Fin (Fintype.card ι) → ℝ, (∀ k, k ≠ i0 → k ≠ i1 → F k = 0) →
      ∑ k, F k = F i0 + F i1 := by
    intro F hF
    exact Fintype.sum_eq_add i0 i1 (by simp [hi0, hi1]) fun k hk => hF k hk.1 hk.2
  -- the coefficients of a low eigenvector vanish above the second level
  have coef : ∀ (E : ℝ) (ψ : ι → ℝ), H *ᵥ ψ = E • ψ → E < level H 0 + g →
      ∀ k : Fin (Fintype.card ι),
        (level H k - E) * (b k ⬝ᵥ ψ) = 0 ∧ (k ≠ i0 → k ≠ i1 → b k ⬝ᵥ ψ = 0) := by
    intro E ψ he hE k
    have h1 : b k ⬝ᵥ (H *ᵥ ψ) = level H k * (b k ⬝ᵥ ψ) := by
      rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, smul_eq_mul]
    rw [he, dotProduct_smul, smul_eq_mul] at h1
    have h2 : (level H k - E) * (b k ⬝ᵥ ψ) = 0 := by linear_combination -h1
    refine ⟨h2, fun k0 k1 => ?_⟩
    have := high k k0 k1
    exact (mul_eq_zero.mp h2).resolve_left (by
      intro h
      linarith)
  have cfp := coef Ep ψp hp.eigen cp
  have cfm := coef Em ψm hm.eigen cm
  set α0 := b i0 ⬝ᵥ ψp with hα0
  set α1 := b i1 ⬝ᵥ ψp with hα1
  set β0 := b i0 ⬝ᵥ ψm with hβ0
  set β1 := b i1 ⬝ᵥ ψm with hβ1
  have npp : α0 * α0 + α1 * α1 = 1 := by
    rw [← hp.norm_one, hpars ψp ψp, two]
    intro k k0 k1
    rw [(cfp k).2 k0 k1, zero_mul]
  have nmm : β0 * β0 + β1 * β1 = 1 := by
    rw [← hm.norm_one, hpars ψm ψm, two]
    intro k k0 k1
    rw [(cfm k).2 k0 k1, zero_mul]
  have npm : α0 * β0 + α1 * β1 = 0 := by
    rw [← sector_orthogonal hS hp.sector hm.sector, hpars ψp ψm, two]
    intro k k0 k1
    rw [(cfp k).2 k0 k1, zero_mul]
  have det : (α0 * β1 - α1 * β0) ^ 2 = 1 := by
    linear_combination (β0 * β0 + β1 * β1) * npp + nmm - (α0 * β0 + α1 * β1) * npm
  have det0 : α0 * β1 - α1 * β0 ≠ 0 := by
    intro h
    rw [h] at det
    norm_num at det
  have level_of : ∀ (E c : ℝ) (k : ℕ), (level H k - E) * c = 0 → c ≠ 0 → E = level H k := by
    intro E c k h hc
    have := (mul_eq_zero.mp h).resolve_right hc
    linarith
  have ident : (Ep = level H 0 ∧ Em = level H 1) ∨ (Ep = level H 1 ∧ Em = level H 0) := by
    by_cases h : α0 * β1 = 0
    · have h' : α1 * β0 ≠ 0 := fun h' => det0 (by rw [h, h', sub_zero])
      obtain ⟨a, c⟩ := mul_ne_zero_iff.mp h'
      exact Or.inr ⟨level_of Ep α1 1 (cfp i1).1 a, level_of Em β0 0 (cfm i0).1 c⟩
    · obtain ⟨a, c⟩ := mul_ne_zero_iff.mp h
      exact Or.inl ⟨level_of Ep α0 0 (cfp i0).1 a, level_of Em β1 1 (cfm i1).1 c⟩
  have le1 : Ep ≤ level H 1 ∧ Em ≤ level H 1 := by
    rcases ident with ⟨a, c⟩ | ⟨a, c⟩ <;> constructor <;> linarith
  -- the gap inside a sector
  have ground : ∀ (s E : ℝ) (ψ : ι → ℝ), IsSectorLowest H S s E ψ → E ≤ level H 1 →
      (∀ w : ι → ℝ, InSector S s w → ψ ⬝ᵥ w = 0 → ψp ⬝ᵥ w = 0 ∧ ψm ⬝ᵥ w = 0) →
      IsSectorGround H S s E g ψ := by
    intro s E ψ h hE horth
    refine ⟨h.sector, h.norm_one, h.eigen, fun φ hφ => ?_⟩
    obtain ⟨hw0, n1, n2⟩ := complement_identities hsymm (φ := φ) h.norm_one h.eigen
    set w := φ - (ψ ⬝ᵥ φ) • ψ with hw
    have hwsec : InSector S s w := by
      intro a
      simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hφ a, h.sector a]; ring
    obtain ⟨op, om⟩ := horth w hwsec hw0
    have c0 : b i0 ⬝ᵥ w = 0 ∧ b i1 ⬝ᵥ w = 0 := by
      have ep : α0 * (b i0 ⬝ᵥ w) + α1 * (b i1 ⬝ᵥ w) = 0 := by
        rw [← op, hpars ψp w, two]
        intro k k0 k1
        rw [(cfp k).2 k0 k1, zero_mul]
      have em : β0 * (b i0 ⬝ᵥ w) + β1 * (b i1 ⬝ᵥ w) = 0 := by
        rw [← om, hpars ψm w, two]
        intro k k0 k1
        rw [(cfm k).2 k0 k1, zero_mul]
      constructor
      · have : (α0 * β1 - α1 * β0) * (b i0 ⬝ᵥ w) = 0 := by
          linear_combination β1 * ep - α1 * em
        exact (mul_eq_zero.mp this).resolve_left det0
      · have : (α0 * β1 - α1 * β0) * (b i1 ⬝ᵥ w) = 0 := by
          linear_combination α0 * em - β0 * ep
        exact (mul_eq_zero.mp this).resolve_left det0
    have low : level H 2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H *ᵥ w) := by
      rw [hpars w w, hpars w (H *ᵥ w), mul_sum]
      refine sum_le_sum fun k _ => ?_
      have e : b k ⬝ᵥ (H *ᵥ w) = level H k * (b k ⬝ᵥ w) := by
        rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, smul_eq_mul]
      rw [e]
      by_cases k0 : k = i0
      · rw [k0, c0.1]; simp
      by_cases k1 : k = i1
      · rw [k1, c0.2]; simp
      have := mul_le_mul_of_nonneg_right (high k k0 k1) (mul_self_nonneg (b k ⬝ᵥ w))
      linarith
    have hww : 0 ≤ w ⬝ᵥ w := sum_nonneg fun a _ => mul_self_nonneg _
    have := mul_le_mul_of_nonneg_right (show E + g ≤ level H 2 by linarith) hww
    rw [n1, n2]
    linarith
  refine ⟨ground 1 Ep ψp hp le1.1 fun w hw h0 => ⟨h0, ?_⟩,
    ground (-1) Em ψm hm le1.2 fun w hw h0 => ⟨?_, h0⟩, ?_⟩
  · rw [dotProduct_comm]; exact sector_orthogonal hS hw hm.sector
  · exact sector_orthogonal hS hp.sector hw
  · rcases ident with ⟨a, c⟩ | ⟨a, c⟩
    · rw [a, c, abs_of_nonneg (by linarith)]
    · rw [a, c, abs_of_nonpos (by linarith)]
      ring

end Spectrum


/-! ## Part 7: the identity `(B)`, Steps C and D -/

section Chain1

variable {L : ℕ}

/-- `Z_a` acting on a wave function. -/
def Zmul (a : Fin L) (φ : (Fin L → Bool) → ℝ) : (Fin L → Bool) → ℝ := fun σ => z σ a * φ σ

lemma z_mul_self (σ : Fin L → Bool) (a : Fin L) : z σ a * z σ a = 1 := by
  unfold z; cases σ a <;> norm_num

lemma z_flipAt (σ : Fin L → Bool) (i a : Fin L) :
    z (flipAt i σ) a = if a = i then -z σ a else z σ a := by
  unfold z flipAt
  by_cases h : a = i
  · subst h; cases hb : σ a <;> simp
  · simp [h]

lemma sum_z_flip2 (σ : Fin L → Bool) {i j : Fin L} (hij : i ≠ j) :
    ∑ a, z σ a * z (flipAt i (flipAt j σ)) a = (L : ℝ) - 4 := by
  have : ∀ a, z σ a * z (flipAt i (flipAt j σ)) a
      = 1 - 2 * (if a = i then (1 : ℝ) else 0) - 2 * (if a = j then (1 : ℝ) else 0) := by
    intro a
    rw [z_flipAt, z_flipAt]
    by_cases h1 : a = i
    · have h2 : a ≠ j := fun h => hij (h1.symm.trans h)
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, mul_neg, z_mul_self]
      norm_num
    by_cases h2 : a = j
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, mul_neg, z_mul_self]
      norm_num
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, z_mul_self]
    norm_num
  simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  simp
  ring

/-- Matrix form of `∑_a Z_a H Z_a = L H - 4 λ V`. -/
lemma sum_Z_H_Z [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (σ τ : Fin L → Bool) :
    ∑ a, z σ a * z τ a * chainH lam f σ τ
      = (L : ℝ) * chainH lam f σ τ - 4 * lam * Vmat f σ τ := by
  have diag : (∑ a, z σ a * z τ a)
        * (if σ = τ then -∑ j, z σ j * z σ (j + 1) else 0)
      = (L : ℝ) * (if σ = τ then -∑ j, z σ j * z σ (j + 1) else 0) := by
    split_ifs with h
    · subst h
      simp [z_mul_self]
    · simp
  have off : (∑ a, z σ a * z τ a) * Vmat f σ τ = ((L : ℝ) - 4) * Vmat f σ τ := by
    simp only [Vmat, of_apply, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h.2, sum_z_flip2 σ h.1]
    · simp
  have split : chainH lam f σ τ
      = (if σ = τ then -∑ j, z σ j * z σ (j + 1) else 0) + lam * Vmat f σ τ := by
    simp [chainH, Vmat]
  rw [← sum_mul, split]
  linear_combination diag + lam * off

/-- Identity (B) of the paper, as quadratic forms. -/
lemma sum_Zmul_form [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (φ : (Fin L → Bool) → ℝ) :
    ∑ a, Zmul a φ ⬝ᵥ (chainH lam f *ᵥ Zmul a φ)
      = (L : ℝ) * (φ ⬝ᵥ (chainH lam f *ᵥ φ)) - 4 * lam * (φ ⬝ᵥ (Vmat f *ᵥ φ)) := by
  have expand : ∀ (A : Matrix (Fin L → Bool) (Fin L → Bool) ℝ) (v : (Fin L → Bool) → ℝ),
      v ⬝ᵥ (A *ᵥ v) = ∑ σ, ∑ τ, v σ * (A σ τ * v τ) := by
    intro A v
    simp only [dotProduct, mulVec, mul_sum]
  simp only [expand, Zmul]
  rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ => ?_
  have e : ∑ a, z σ a * φ σ * (chainH lam f σ τ * (z τ a * φ τ))
      = (∑ a, z σ a * z τ a * chainH lam f σ τ) * (φ σ * φ τ) := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [e, sum_Z_H_Z]
  ring

lemma Zmul_norm (a : Fin L) (φ : (Fin L → Bool) → ℝ) : Zmul a φ ⬝ᵥ Zmul a φ = φ ⬝ᵥ φ := by
  refine sum_congr rfl fun σ _ => ?_
  unfold Zmul
  linear_combination (φ σ * φ σ) * z_mul_self σ a

lemma Zmul_sector (a : Fin L) {s : ℝ} {φ : (Fin L → Bool) → ℝ} (h : InSector flipAll s φ) :
    InSector flipAll (-s) (Zmul a φ) := by
  intro σ
  unfold Zmul
  rw [z_flipAll, h σ]
  ring

/-! ### Translations -/

section Translation

variable [NeZero L]

/-- Cyclic shift of a configuration. -/
def shift (σ : Fin L → Bool) : Fin L → Bool := fun i => σ (i + 1)

lemma shift_bijective : Function.Bijective (shift (L := L)) := by
  refine Finite.injective_iff_bijective.mp fun σ τ h => ?_
  funext i
  have := congrFun h (i - 1)
  simpa [shift] using this

lemma sum_shift (F : (Fin L → Bool) → ℝ) : ∑ σ, F (shift σ) = ∑ σ, F σ :=
  Function.Bijective.sum_comp shift_bijective F

lemma z_shift (σ : Fin L → Bool) (i : Fin L) : z (shift σ) i = z σ (i + 1) := rfl

lemma flipAt_shift (i : Fin L) (σ : Fin L → Bool) :
    flipAt i (shift σ) = shift (flipAt (i + 1) σ) := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipAt, shift]
  · simp [flipAt, shift, h]

lemma ringDist_shift (i j : Fin L) : ringDist (i + 1) (j + 1) = ringDist i j := by
  rw [ringDist_eq, ringDist_eq, add_sub_add_right_eq_sub]

/-- The Hamiltonian commutes with translations. -/
lemma chainH_shift (lam : ℝ) (f : ℕ → ℝ) (σ τ : Fin L → Bool) :
    chainH lam f (shift σ) (shift τ) = chainH lam f σ τ := by
  have sh : ∀ F : Fin L → ℝ, ∑ i, F (i + 1) = ∑ i, F i := fun F =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin L)) F
  simp only [chainH, of_apply, shift_bijective.1.eq_iff, z_shift, flipAt_shift]
  congr 1
  · rw [sh fun j => z σ j * z σ (j + 1)]
  · congr 1
    rw [← sh fun i => ∑ j, if i ≠ j ∧ τ = flipAt i (flipAt j σ) then f (ringDist i j) else 0]
    refine sum_congr rfl fun i _ => ?_
    rw [← sh fun j => if i + 1 ≠ j ∧ τ = flipAt (i + 1) (flipAt j σ)
      then f (ringDist (i + 1) j) else 0]
    refine sum_congr rfl fun j _ => ?_
    simp only [ne_eq, add_left_inj, ringDist_shift]

/-- A simple sector ground state is an eigenvector of the translation. -/
lemma translation_eigen {lam g E s : ℝ} {f : ℕ → ℝ} {ψ : (Fin L → Bool) → ℝ} (hg : 0 < g)
    (h : IsSectorGround (chainH (L := L) lam f) flipAll s E g ψ) :
    ∃ t : ℝ, t * t = 1 ∧ ∀ σ, ψ (shift σ) = t * ψ σ := by
  set φ : (Fin L → Bool) → ℝ := fun σ => ψ (shift σ) with hφ
  have hsec : InSector flipAll s φ := fun σ => h.sector (shift σ)
  have hnorm : φ ⬝ᵥ φ = 1 := by
    rw [← h.norm_one]
    exact sum_shift fun σ => ψ σ * ψ σ
  have heig : chainH lam f *ᵥ φ = E • φ := by
    funext σ
    have h1 : (chainH lam f *ᵥ φ) σ = (chainH lam f *ᵥ ψ) (shift σ) := by
      simp only [mulVec, dotProduct, hφ]
      conv_rhs => rw [← sum_shift]
      exact sum_congr rfl fun τ _ => by rw [chainH_shift]
    rw [h1, h.eigen]
    rfl
  have gap := h.gap φ hsec
  rw [heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one, sub_self] at gap
  set t := ψ ⬝ᵥ φ with ht
  have h1 : 1 ≤ t ^ 2 := by
    by_contra hc
    have : 0 < g * (1 - t ^ 2) := mul_pos hg (by linarith [not_le.mp hc])
    linarith
  have e : (φ - t • ψ) ⬝ᵥ (φ - t • ψ) = 1 - t ^ 2 := by
    have c : φ ⬝ᵥ ψ = t := dotProduct_comm _ _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hnorm,
      h.norm_one, c, ← ht, smul_eq_mul]
    ring
  have nn : 0 ≤ (φ - t • ψ) ⬝ᵥ (φ - t • ψ) := sum_nonneg fun a _ => mul_self_nonneg _
  have z0 : φ - t • ψ = 0 := dotProduct_self_eq_zero.mp (by linarith)
  refine ⟨t, by rw [e] at nn; nlinarith, fun σ => ?_⟩
  have := congrFun z0 σ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hφ] at this
  linarith

lemma const_of_succ {α : Type*} (F : Fin L → α) (h : ∀ a, F (a + 1) = F a) (a : Fin L) :
    F a = F 0 := by
  obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  subst hn
  induction a using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have := h i.castSucc
    rw [Fin.coeSucc_eq_succ] at this
    rw [this, ih]

end Translation

/-- The cat states have energy `-L`: `V` changes two spins and `L ≥ 3`. -/
lemma cat_energy [NeZero L] (hL : 3 ≤ L) (lam : ℝ) (f : ℕ → ℝ) (s : ℝ) (hs : s ^ 2 = 1) :
    cat (L := L) s ⬝ᵥ (chainH lam f *ᵥ cat s) = -(L : ℝ) := by
  have hV : cat (L := L) s ⬝ᵥ (Vmat f *ᵥ cat s) = 0 := by
    refine sum_eq_zero fun σ _ => ?_
    by_cases hσ : σ = (fun _ => false) ∨ σ = (fun _ => true)
    · have : (Vmat f *ᵥ cat (L := L) s) σ = 0 := by
        rw [Vmat_mulVec]
        refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
        split_ifs with hij
        swap; rfl
        obtain ⟨k, hki, hkj⟩ : ∃ k : Fin L, k ≠ i ∧ k ≠ j := by
          have : ({i, j} : Finset (Fin L)).card < (univ : Finset (Fin L)).card := by
            rw [card_univ, Fintype.card_fin]
            exact lt_of_le_of_lt card_le_two (by omega)
          obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card this
          rw [mem_insert, mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2⟩
        set τ := flipAt i (flipAt j σ) with hτ
        have tk : τ k = σ k := by simp [hτ, flipAt, hki, hkj]
        have ti : τ i = !σ i := by simp [hτ, flipAt, hij]
        have c : σ k = σ i := by rcases hσ with h | h <;> simp [h]
        have ne : ∀ b : Bool, τ ≠ fun _ => b := by
          intro b h
          have a1 := congrFun h k
          have a2 := congrFun h i
          rw [tk, c] at a1
          rw [ti, a1] at a2
          exact (by cases b <;> simp : (!b) ≠ b) a2
        simp [cat, ne false, ne true]
      rw [this, mul_zero]
    · rw [not_or] at hσ
      simp [cat, hσ.1, hσ.2]
  have h0 : chainH (L := L) 0 f *ᵥ cat s = (-(L : ℝ)) • cat s := (cat_ground f s hs).eigen
  rw [chainH_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hV, h0,
    dotProduct_smul, (cat_ground (L := L) f s hs).norm_one, smul_zero, add_zero,
    smul_eq_mul, mul_one]

end Chain1

/-! ### Step B for the chain: averaging -/

section StepB

variable {M : ℕ} [NeZero M] {f : ℕ → ℝ} {lam g Ep Em : ℝ}
  {ψp ψm : (Fin (2 * M) → Bool) → ℝ}

lemma two_M_pos : (0 : ℝ) < (2 * M : ℕ) := by
  have : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
  exact_mod_cast this

/-- Averaging `Z_a ψ` over `a`: the other sector is at most `4 λ b` higher. -/
lemma sector_close (hM : 2 ≤ M) (hf : Profile M f) (hlam : 0 ≤ lam) {s E E' : ℝ}
    {ψ ψ' : (Fin (2 * M) → Bool) → ℝ}
    (h : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll s E ψ)
    (h' : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-s) E' ψ') :
    E' ≤ E + 4 * lam * bcoef f := by
  have low : ∀ a, E' ≤ Zmul a ψ ⬝ᵥ (chainH lam f *ᵥ Zmul a ψ) := by
    intro a
    have := h'.lowest (Zmul a ψ) (Zmul_sector a h.sector)
    rwa [Zmul_norm, h.norm_one, mul_one] at this
  have s1 := sum_le_sum (s := univ) fun a _ => low a
  rw [sum_Zmul_form, h.eigen, dotProduct_smul, h.norm_one, smul_eq_mul, mul_one,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
  have sa := stepA M hM f hf ψ
  rw [h.norm_one, mul_one] at sa
  have := mul_le_mul_of_nonneg_left sa (show (0 : ℝ) ≤ 4 * lam by linarith)
  refine le_of_mul_le_mul_left (a := ((2 * M : ℕ) : ℝ)) ?_ two_M_pos
  nlinarith

lemma chainH_isHermitian {L : ℕ} [NeZero L] (lam : ℝ) (f : ℕ → ℝ) :
    (chainH (L := L) lam f).IsHermitian := by
  ext σ τ
  simp [conjTranspose_apply, chainH_symm lam f τ σ]

/-- The two sectors of the chain have lowest eigenpairs (so the statements that start with
`IsSectorLowest` are not empty). -/
theorem chain_exists_sectorLowest {L : ℕ} [NeZero L] (lam : ℝ) (f : ℕ → ℝ) (s : ℝ)
    (hs : s ^ 2 = 1) :
    ∃ (E : ℝ) (ψ : (Fin L → Bool) → ℝ), IsSectorLowest (chainH lam f) flipAll s E ψ := by
  refine exists_sectorLowest _ _ (chainH_symm lam f) flipAll_flipAll (chainH_flipAll lam f) s
    ⟨cat s, fun h => ?_, (cat_ground f s hs).sector⟩
  have := (cat_ground (L := L) f s hs).norm_one
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

/-- **Step B** (property (G)): under the bulk gap the two lowest levels lie in different
sectors, and each sector has the gap `g`. -/
theorem stepB (hM : 2 ≤ M) (hf : Profile M f) (hlam : 0 ≤ lam)
    (hw : 4 * lam * bcoef f < g) (hgap : SpectralGap (chainH (L := 2 * M) lam f) g)
    (hp : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll 1 Ep ψp)
    (hm : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-1) Em ψm) :
    IsSectorGround (chainH (L := 2 * M) lam f) flipAll 1 Ep g ψp ∧
    IsSectorGround (chainH (L := 2 * M) lam f) flipAll (-1) Em g ψm ∧
    |Em - Ep| = level (chainH (L := 2 * M) lam f) 1 - level (chainH (L := 2 * M) lam f) 0 := by
  have c1 : Em ≤ Ep + 4 * lam * bcoef f := sector_close hM hf hlam hp hm
  have c2 : Ep ≤ Em + 4 * lam * bcoef f :=
    sector_close hM hf hlam hm (by rwa [neg_neg])
  have low := sector_le_level_zero (chainH_isHermitian lam f) flipAll_flipAll
    (chainH_flipAll lam f) (by have := hgap.2.1; omega) hp hm
  have cp : Ep < level (chainH (L := 2 * M) lam f) 0 + g := by
    rcases low with h | h <;> linarith
  have cm : Em < level (chainH (L := 2 * M) lam f) 0 + g := by
    rcases low with h | h <;> linarith
  exact two_lowest flipAll_flipAll hgap hp hm cp cm

end StepB

/-! ### Steps C and D -/

section StepCD

variable {M : ℕ} [NeZero M] {f : ℕ → ℝ} {lam g Ep Em : ℝ}
  {ψp ψm : (Fin (2 * M) → Bool) → ℝ}

/-- **Steps C and D** (property (O)): gap in each sector and weak coupling give the order. -/
theorem stepCD (hM : 2 ≤ M) (hf : Profile M f) (hlam : 0 ≤ lam) (hg : 0 < g)
    (hw : lam * bcoef f * (4 / g + 1 / 2) < 1)
    (hp : IsSectorGround (chainH (L := 2 * M) lam f) flipAll 1 Ep g ψp)
    (hm : IsSectorGround (chainH (L := 2 * M) lam f) flipAll (-1) Em g ψm) :
    ChainOrder (1 - 4 * lam * bcoef f / g) ψp ∧
    ChainOrder (1 - 4 * lam * bcoef f / g) ψm := by
  have hLpos : (0 : ℝ) < (2 * M : ℕ) := two_M_pos
  set b := bcoef f with hbdef
  have hb0 : 0 ≤ b := bcoef_nonneg hM hf
  set x := lam * b / g with hx
  have hxg : lam * b = x * g := by rw [hx]; field_simp
  have hw' : 4 * x + x * g / 2 < 1 := by
    have e : lam * b * (4 / g + 1 / 2) = 4 * x + x * g / 2 := by
      rw [hxg]; field_simp
    rwa [e] at hw
  have e0 : 1 - 4 * lam * b / g = 1 - 4 * x := by rw [hx]; ring
  -- transition elements
  set m : Fin (2 * M) → ℝ := fun a => ψm ⬝ᵥ Zmul a ψp with hmdef
  have msym : ∀ a, ψp ⬝ᵥ Zmul a ψm = m a := by
    intro a
    refine sum_congr rfl fun σ _ => ?_
    unfold Zmul; ring
  have normp : ∀ a, Zmul a ψp ⬝ᵥ Zmul a ψp = 1 := fun a => by rw [Zmul_norm, hp.norm_one]
  have normm : ∀ a, Zmul a ψm ⬝ᵥ Zmul a ψm = 1 := fun a => by rw [Zmul_norm, hm.norm_one]
  have secm : ∀ a, InSector flipAll (-1) (Zmul a ψp) := fun a => Zmul_sector a hp.sector
  have secp : ∀ a, InSector flipAll 1 (Zmul a ψm) := fun a => by
    have := Zmul_sector a hm.sector
    rwa [neg_neg] at this
  -- Step C
  have Cm : ∀ a, g * (1 - m a ^ 2)
      ≤ Zmul a ψp ⬝ᵥ (chainH lam f *ᵥ Zmul a ψp) - Em := by
    intro a
    have := hm.gap _ (secm a)
    rwa [normp, mul_one] at this
  have Cp : ∀ a, g * (1 - m a ^ 2)
      ≤ Zmul a ψm ⬝ᵥ (chainH lam f *ᵥ Zmul a ψm) - Ep := by
    intro a
    have := hp.gap _ (secp a)
    rwa [normm, mul_one, msym] at this
  set Q := ∑ a, (1 - m a ^ 2) with hQ
  have S1 : g * Q ≤ (2 * M : ℕ) * Ep - 4 * lam * (ψp ⬝ᵥ (Vmat f *ᵥ ψp))
      - (2 * M : ℕ) * Em := by
    have h1 := sum_le_sum (s := univ) fun a _ => Cm a
    have h2 : ∑ a, (Zmul a ψp ⬝ᵥ (chainH lam f *ᵥ Zmul a ψp) - Em)
        = (2 * M : ℕ) * Ep - 4 * lam * (ψp ⬝ᵥ (Vmat f *ᵥ ψp)) - (2 * M : ℕ) * Em := by
      rw [sum_sub_distrib, sum_Zmul_form, hp.eigen, dotProduct_smul, hp.norm_one,
        smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [← mul_sum, h2] at h1
  have S2 : g * Q ≤ (2 * M : ℕ) * Em - 4 * lam * (ψm ⬝ᵥ (Vmat f *ᵥ ψm))
      - (2 * M : ℕ) * Ep := by
    have h1 := sum_le_sum (s := univ) fun a _ => Cp a
    have h2 : ∑ a, (Zmul a ψm ⬝ᵥ (chainH lam f *ᵥ Zmul a ψm) - Ep)
        = (2 * M : ℕ) * Em - 4 * lam * (ψm ⬝ᵥ (Vmat f *ᵥ ψm)) - (2 * M : ℕ) * Ep := by
      rw [sum_sub_distrib, sum_Zmul_form, hm.eigen, dotProduct_smul, hm.norm_one,
        smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [← mul_sum, h2] at h1
  have Ap := stepA M hM f hf ψp
  have Am := stepA M hM f hf ψm
  rw [hp.norm_one, mul_one] at Ap
  rw [hm.norm_one, mul_one] at Am
  rw [← hbdef] at Ap Am
  have C : g * Q ≤ 4 * lam * b * (2 * M : ℕ) := by
    have a1 := mul_le_mul_of_nonneg_left Ap hlam
    have a2 := mul_le_mul_of_nonneg_left Am hlam
    linarith
  -- Step D
  obtain ⟨tp, htp, Tp⟩ := translation_eigen hg hp
  obtain ⟨tm, htm, Tm⟩ := translation_eigen hg hm
  set t := tm * tp with ht
  have ht2 : t * t = 1 := by
    have : t * t = (tm * tm) * (tp * tp) := by rw [ht]; ring
    rw [this, htm, htp, mul_one]
  have step : ∀ a, m a = t * m (a + 1) := by
    intro a
    simp only [hmdef, dotProduct, Zmul]
    rw [← sum_shift (fun σ => ψm σ * (z σ a * ψp σ)), mul_sum]
    exact sum_congr rfl fun σ _ => by rw [Tm, Tp, z_shift, ht]; ring
  have msq : ∀ a, m a ^ 2 = m 0 ^ 2 := by
    refine const_of_succ (fun a => m a ^ 2) fun a => ?_
    show m (a + 1) ^ 2 = m a ^ 2
    rw [step a]
    linear_combination (-(m (a + 1) ^ 2)) * ht2
  have m0 : 1 - 4 * x ≤ m 0 ^ 2 := by
    have e : Q = (2 * M : ℕ) * (1 - m 0 ^ 2) := by
      rw [hQ]
      simp only [msq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e] at C
    have h1 : (g * (2 * M : ℕ)) * (1 - m 0 ^ 2) ≤ (g * (2 * M : ℕ)) * (4 * x) := by
      have : 4 * lam * b * (2 * M : ℕ) = g * (2 * M : ℕ) * (4 * x) := by
        rw [mul_assoc 4 lam b, hxg]; ring
      linarith
    have := le_of_mul_le_mul_left h1 (mul_pos hg hLpos)
    linarith
  -- the case `t = -1` is impossible
  have t1 : t = 1 := by
    have ht3 : t ^ 2 = 1 := by rw [sq]; exact ht2
    refine (sq_eq_one_iff.mp ht3).resolve_right fun hneg => ?_
    have h4 : 4 ≤ 2 * M := by omega
    have Ele : Ep ≤ -((2 * M : ℕ) : ℝ) := by
      have gap := hp.gap (cat 1) (cat_ground f 1 (by norm_num)).sector
      rw [cat_energy (by omega) lam f 1 (by norm_num),
        (cat_ground (L := 2 * M) f 1 (by norm_num)).norm_one] at gap
      have cs : (ψp ⬝ᵥ cat 1) ^ 2 ≤ 1 := by
        have hn := (cat_ground (L := 2 * M) f 1 (by norm_num)).norm_one
        have nn : 0 ≤ (cat 1 - (ψp ⬝ᵥ cat 1) • ψp)
            ⬝ᵥ (cat (L := 2 * M) 1 - (ψp ⬝ᵥ cat 1) • ψp) :=
          sum_nonneg fun a _ => mul_self_nonneg _
        have c : cat 1 ⬝ᵥ ψp = ψp ⬝ᵥ cat 1 := dotProduct_comm _ _
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hn,
          hp.norm_one, c, smul_eq_mul] at nn
        nlinarith
      have := mul_nonneg hg.le (sub_nonneg.mpr cs)
      linarith
    set Cz : Fin (2 * M) → ℝ := fun j => ∑ σ, ψp σ ^ 2 * (z σ j * z σ (j + 1)) with hCz
    have energy : Ep = -(∑ j, Cz j) + lam * (ψp ⬝ᵥ (Vmat f *ᵥ ψp)) := by
      have h1 : ψp ⬝ᵥ (chainH lam f *ᵥ ψp) = Ep := by
        rw [hp.eigen, dotProduct_smul, hp.norm_one, smul_eq_mul, mul_one]
      have h2 : ψp ⬝ᵥ (chainH (L := 2 * M) 0 f *ᵥ ψp) = -(∑ j, Cz j) := by
        have : ∀ σ, (chainH (L := 2 * M) 0 f *ᵥ ψp) σ
            = (-∑ j, z σ j * z σ (j + 1)) * ψp σ := by
          intro σ
          simp only [mulVec, dotProduct, chainH, of_apply, zero_mul, add_zero, ite_mul,
            sum_ite_eq, mem_univ, if_true]
        simp only [dotProduct, this, hCz]
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun σ _ => ?_
        rw [← mul_sum]
        ring
      rw [← h1, chainH_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h2,
        smul_eq_mul]
    have inv : ∀ j, Cz j = Cz 0 := by
      refine const_of_succ Cz fun j => ?_
      simp only [hCz]
      rw [← sum_shift (fun σ => ψp σ ^ 2 * (z σ j * z σ (j + 1)))]
      exact sum_congr rfl fun σ _ => by
        rw [Tp, z_shift, z_shift, mul_pow, sq tp, htp, one_mul]
    have lower : 1 - lam * b ≤ Cz 0 := by
      have e : ∑ j, Cz j = (2 * M : ℕ) * Cz 0 := by
        simp only [inv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [e] at energy
      have a1 := mul_le_mul_of_nonneg_left Ap hlam
      have h1 : ((2 * M : ℕ) : ℝ) * (1 - lam * b) ≤ (2 * M : ℕ) * Cz 0 := by linarith
      exact le_of_mul_le_mul_left h1 hLpos
    have upper : Cz 0 ≤ 1 - 2 * m 0 ^ 2 := by
      have c01 : Cz 0 = Zmul 0 ψp ⬝ᵥ Zmul 1 ψp := by
        simp only [hCz, dotProduct, Zmul, zero_add]
        exact sum_congr rfl fun σ _ => by ring
      have m1 : m 1 = -m 0 := by
        have := step 0
        rw [hneg, zero_add] at this
        linarith
      set r0 := Zmul 0 ψp - m 0 • ψm with hr0
      set r1 := Zmul 1 ψp - m 1 • ψm with hr1
      have ip : ∀ a a' : Fin (2 * M),
          (Zmul a ψp - m a • ψm) ⬝ᵥ (Zmul a' ψp - m a' • ψm)
            = Zmul a ψp ⬝ᵥ Zmul a' ψp - m a * m a' := by
        intro a a'
        have c1 : ψm ⬝ᵥ Zmul a' ψp = m a' := rfl
        have c2 : Zmul a ψp ⬝ᵥ ψm = m a := dotProduct_comm _ _
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          hm.norm_one, c1, c2, smul_eq_mul]
        ring
      have nn : 0 ≤ (r0 - r1) ⬝ᵥ (r0 - r1) := sum_nonneg fun a _ => mul_self_nonneg _
      have e : (r0 - r1) ⬝ᵥ (r0 - r1) = r0 ⬝ᵥ r0 + r1 ⬝ᵥ r1 - 2 * (r0 ⬝ᵥ r1) := by
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm r1 r0]
        ring
      have a00 : r0 ⬝ᵥ r0 = 1 - m 0 * m 0 := by rw [hr0, ip, normp]
      have a11 : r1 ⬝ᵥ r1 = 1 - m 1 * m 1 := by rw [hr1, ip, normp]
      have a01 : r0 ⬝ᵥ r1 = Zmul 0 ψp ⬝ᵥ Zmul 1 ψp - m 0 * m 1 := by rw [hr0, hr1, ip]
      rw [e, a00, a11, a01, m1] at nn
      rw [c01]
      nlinarith
    rw [hxg] at lower
    linarith
  have mconst : ∀ a, m a = m 0 := by
    refine const_of_succ m fun a => ?_
    have := step a
    rw [t1, one_mul] at this
    exact this.symm
  -- order
  have order : ∀ (ψ ψ' : (Fin (2 * M) → Bool) → ℝ), ψ' ⬝ᵥ ψ' = 1 →
      (∀ a, ψ' ⬝ᵥ Zmul a ψ = m a) → ChainOrder (1 - 4 * lam * b / g) ψ := by
    intro ψ ψ' hn' hm'
    unfold ChainOrder
    set w : (Fin (2 * M) → Bool) → ℝ := fun σ => (∑ i, z σ i) * ψ σ with hwdef
    have c : ψ' ⬝ᵥ w = (2 * M : ℕ) * m 0 := by
      have : w = ∑ a, Zmul a ψ := by
        funext σ
        simp only [hwdef, Finset.sum_apply, Zmul, sum_mul]
      rw [this, dotProduct_sum]
      simp only [hm', mconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have cs : (ψ' ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by
      have nn : 0 ≤ (w - (ψ' ⬝ᵥ w) • ψ') ⬝ᵥ (w - (ψ' ⬝ᵥ w) • ψ') :=
        sum_nonneg fun a _ => mul_self_nonneg _
      have c' : w ⬝ᵥ ψ' = ψ' ⬝ᵥ w := dotProduct_comm _ _
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hn', c',
        smul_eq_mul] at nn
      nlinarith
    have e : w ⬝ᵥ w = ∑ σ, ψ σ ^ 2 * (∑ i, z σ i) ^ 2 :=
      sum_congr rfl fun σ _ => by simp only [hwdef]; ring
    rw [← e, e0]
    refine le_trans ?_ cs
    rw [c, mul_pow, mul_comm (1 - 4 * x)]
    exact mul_le_mul_of_nonneg_left m0 (sq_nonneg _)
  exact ⟨order ψp ψm hm.norm_one fun a => rfl, order ψm ψp hp.norm_one msym⟩

end StepCD


/-! ## Part 8: Proposition 1 and Theorem A with the hypotheses of the paper

The hypotheses are: the profile (`Profile`), the bulk gap of the full Hamiltonian
(`SpectralGap`) and weak coupling `λ b (4/g + 1/2) < 1`. The order property is proved. -/

/-- Weak coupling implies `4 λ b < g`, that is, `c₀ = 1 - 4 λ b / g > 0`. -/
lemma weak_coupling_c0 {lam b g : ℝ} (hlam : 0 ≤ lam) (hb : 0 ≤ b) (hg : 0 < g)
    (hw : lam * b * (4 / g + 1 / 2) < 1) :
    4 * lam * b < g ∧ 0 < 1 - 4 * lam * b / g := by
  have h1 : 4 * lam * b / g ≤ lam * b * (4 / g + 1 / 2) := by
    have e : lam * b * (4 / g + 1 / 2) = 4 * lam * b / g + lam * b / 2 := by ring
    have := mul_nonneg hlam hb
    rw [e]; linarith
  have h2 : 4 * lam * b / g < 1 := lt_of_le_of_lt h1 hw
  refine ⟨?_, by linarith⟩
  rwa [div_lt_one hg] at h2

/-- **Proposition 1** (order from the gap). -/
theorem proposition1 (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (lam g : ℝ) (hlam : 0 ≤ lam) (hg : 0 < g)
    (hweak : lam * bcoef f * (4 / g + 1 / 2) < 1)
    (hgap : SpectralGap (chainH (L := 2 * M) lam f) g)
    (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ)
    (hp : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll 1 Ep ψp)
    (hm : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-1) Em ψm) :
    IsSectorGround (chainH (L := 2 * M) lam f) flipAll 1 Ep g ψp ∧
    IsSectorGround (chainH (L := 2 * M) lam f) flipAll (-1) Em g ψm ∧
    0 < 1 - 4 * lam * bcoef f / g ∧
    ChainOrder (1 - 4 * lam * bcoef f / g) ψp ∧
    ChainOrder (1 - 4 * lam * bcoef f / g) ψm ∧
    |Em - Ep| = level (chainH (L := 2 * M) lam f) 1 - level (chainH (L := 2 * M) lam f) 0 := by
  obtain ⟨hw, hc⟩ := weak_coupling_c0 hlam (bcoef_nonneg hM hf) hg hweak
  obtain ⟨gp, gm, he⟩ := stepB hM hf hlam hw hgap hp hm
  obtain ⟨op, om⟩ := stepCD hM hf hlam hg hweak gp gm
  exact ⟨gp, gm, hc, op, om, he⟩

/-- The two lowest levels of the chain are the two sector ground energies, and the sector
ground states satisfy (G) and (O). -/
lemma exists_data (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (lam g : ℝ) (hlam : 0 ≤ lam) (hg : 0 < g)
    (hweak : lam * bcoef f * (4 / g + 1 / 2) < 1)
    (hgap : SpectralGap (chainH (L := 2 * M) lam f) g) :
    ∃ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorGround (chainH lam f) flipAll 1 Ep g ψp ∧
      IsSectorGround (chainH lam f) flipAll (-1) Em g ψm ∧
      ChainOrder (1 - 4 * lam * bcoef f / g) ψp ∧
      ChainOrder (1 - 4 * lam * bcoef f / g) ψm ∧
      |Em - Ep| = level (chainH (L := 2 * M) lam f) 1 - level (chainH (L := 2 * M) lam f) 0 := by
  obtain ⟨Ep, ψp, hp⟩ := chain_exists_sectorLowest (L := 2 * M) lam f 1 (by norm_num)
  obtain ⟨Em, ψm, hm⟩ := chain_exists_sectorLowest (L := 2 * M) lam f (-1) (by norm_num)
  obtain ⟨gp, gm, _, op, om, he⟩ :=
    proposition1 M hM f hf lam g hlam hg hweak hgap Ep Em ψp ψm hp hm
  exact ⟨Ep, Em, ψp, ψm, gp, gm, op, om, he⟩

/-- **Theorem A, finite size, any convex profile**, explicit constants, `L = 2M`. -/
theorem theoremA_finite (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (lam g : ℝ) (hlam : 0 < lam) (hg : 0 < g)
    (hweak : lam * bcoef f * (4 / g + 1 / 2) < 1)
    (hgap : SpectralGap (chainH (L := 2 * M) lam f) g)
    (hbig : g ≤ lam * couplingSum (2 * M) f * (2 * M : ℕ))
    (hsmall : 1600 * lam * couplingSum (2 * M) f
      ≤ (1 - 4 * lam * bcoef f / g) * g * (2 * M : ℕ)) :
    level (chainH (L := 2 * M) lam f) 1 - level (chainH (L := 2 * M) lam f) 0
      ≤ lam * couplingSum (2 * M) f * (2 * M : ℕ) *
        Real.exp (-(Real.log 2 / 20 * Real.sqrt (1 - 4 * lam * bcoef f / g) *
          Real.sqrt (g * (2 * M : ℕ) / (lam * couplingSum (2 * M) f)))) := by
  obtain ⟨_, hc⟩ := weak_coupling_c0 hlam.le (bcoef_nonneg hM hf) hg hweak
  obtain ⟨Ep, Em, ψp, ψm, gp, gm, op, om, he⟩ :=
    exists_data M hM f hf lam g hlam.le hg hweak hgap
  rw [← he]
  exact chain_theoremA M lam f hlam hf.nonneg g _ hg hc hbig hsmall Ep Em ψp ψm gp gm op om

/-! ### The power-law profiles -/

/-- `r^(-α)` is nonincreasing on `{1, 2, 3, …}`. -/
lemma powerLaw_anti (α : ℝ) (hα : 0 ≤ α) (r : ℕ) (hr : 1 ≤ r) :
    ((r + 1 : ℕ) : ℝ) ^ (-α) ≤ (r : ℝ) ^ (-α) := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr
  exact Real.rpow_le_rpow_of_nonpos h0 (by push_cast; linarith) (by linarith)

/-- `r^(-α)` is convex on `{1, 2, 3, …}`. -/
lemma powerLaw_convex (α : ℝ) (hα : 0 ≤ α) (r : ℕ) (hr : 1 ≤ r) :
    2 * ((r + 1 : ℕ) : ℝ) ^ (-α) ≤ (r : ℝ) ^ (-α) + ((r + 2 : ℕ) : ℝ) ^ (-α) := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr
  push_cast
  set x : ℝ := (r : ℝ) with hx
  have sq : ∀ y : ℝ, 0 ≤ y → (y ^ (-α / 2)) ^ 2 = y ^ (-α) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    congr 1
    push_cast; ring
  have geo : (x + 1) ^ (-α) ≤ x ^ (-α / 2) * (x + 2) ^ (-α / 2) := by
    have e : (x + 1) ^ (-α) = ((x + 1) * (x + 1)) ^ (-α / 2) := by
      rw [Real.mul_rpow (by linarith) (by linarith), ← Real.rpow_add (by linarith)]
      congr 1; ring
    rw [e, ← Real.mul_rpow h0.le (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have am := two_mul_le_add_sq (x ^ (-α / 2)) ((x + 2) ^ (-α / 2))
  rw [sq x h0.le, sq (x + 2) (by linarith)] at am
  nlinarith

lemma profile_powerLaw (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    Profile M fun r : ℕ => (r : ℝ) ^ (-α) where
  nonneg r := Real.rpow_nonneg (Nat.cast_nonneg r) _
  anti r hr _ := powerLaw_anti α hα r hr
  convex r hr _ := powerLaw_convex α hα r hr

/-- `b = 2 - 2^(-α)`. -/
lemma bcoef_powerLaw (α : ℝ) : (bcoef fun r : ℕ => (r : ℝ) ^ (-α)) = 2 - (2 : ℝ) ^ (-α) := by
  simp [bcoef]

/-- For `0 ≤ α ≤ 1`, `1 ≤ b ≤ 3/2`. -/
lemma bcoef_powerLaw_bounds (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    1 ≤ 2 - (2 : ℝ) ^ (-α) ∧ 2 - (2 : ℝ) ^ (-α) ≤ 3 / 2 := by
  have a : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have b : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_zero] at a
  rw [Real.rpow_neg_one] at b
  constructor <;> linarith

lemma one_div_eq_powerLaw : (fun r : ℕ => 1 / (r : ℝ)) = fun r : ℕ => (r : ℝ) ^ (-1 : ℝ) := by
  funext r
  rw [Real.rpow_neg_one, one_div]

/-- **Theorem A, `f(r) = r^(-α)`, `0 < α < 1`**: `|δ| ≤ exp(-c L^(α/2))` for all large even
`L`, from the bulk gap and weak coupling. -/
theorem theoremA_powerLaw (α lam g : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hg : 0 < g) (hweak : lam * (2 - (2 : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam fun r : ℕ => (r : ℝ) ^ (-α)) g →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam fun r : ℕ => (r : ℝ) ^ (-α)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam fun r : ℕ => (r : ℝ) ^ (-α)) flipAll (-1) Em ψm →
      |Em - Ep| ≤ Real.exp (-(c * ((2 * M : ℕ) : ℝ) ^ (α / 2))) := by
  have hb : 0 ≤ 2 - (2 : ℝ) ^ (-α) :=
    le_trans zero_le_one (bcoef_powerLaw_bounds α hα0.le hα1.le).1
  obtain ⟨_, hc⟩ := weak_coupling_c0 hlam.le hb hg hweak
  obtain ⟨c, hc0, M₀, h⟩ :=
    chain_theoremA_powerLaw_pure α lam 1 g _ hα0 hα1 hlam one_pos hg hc
  refine ⟨c, hc0, max M₀ 2, fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hf := profile_powerLaw α hα0.le M
  have hw : lam * bcoef (fun r : ℕ => (r : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1 := by
    rwa [bcoef_powerLaw]
  obtain ⟨gp, gm, _, op, om, _⟩ :=
    proposition1 M hM2 _ hf lam g hlam.le hg hw hgap Ep Em ψp ψm hp hm
  rw [bcoef_powerLaw] at op om
  exact h M (le_trans (le_max_left _ _) hM) _ hf.nonneg (fun r _ => (one_mul _).symm.le)
    Ep Em ψp ψm gp gm op om

/-- The same bound for the difference of the two lowest eigenvalues of `H`. -/
theorem theoremA_powerLaw_levels (α lam g : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hg : 0 < g) (hweak : lam * (2 - (2 : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam fun r : ℕ => (r : ℝ) ^ (-α)) g →
      level (chainH (L := 2 * M) lam fun r : ℕ => (r : ℝ) ^ (-α)) 1
          - level (chainH (L := 2 * M) lam fun r : ℕ => (r : ℝ) ^ (-α)) 0
        ≤ Real.exp (-(c * ((2 * M : ℕ) : ℝ) ^ (α / 2))) := by
  obtain ⟨c, hc0, M₀, h⟩ := theoremA_powerLaw α lam g hα0 hα1 hlam hg hweak
  refine ⟨c, hc0, max M₀ 2, fun M _ hM hgap => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  set f : ℕ → ℝ := fun r : ℕ => (r : ℝ) ^ (-α) with hfdef
  obtain ⟨Ep, ψp, hp⟩ := chain_exists_sectorLowest (L := 2 * M) lam f 1 (by norm_num)
  obtain ⟨Em, ψm, hm⟩ := chain_exists_sectorLowest (L := 2 * M) lam f (-1) (by norm_num)
  have hw : lam * bcoef f * (4 / g + 1 / 2) < 1 := by
    rwa [hfdef, bcoef_powerLaw]
  obtain ⟨_, _, _, _, _, he⟩ := proposition1 M hM2 f (profile_powerLaw α hα0.le M) lam g
    hlam.le hg hw hgap Ep Em ψp ψm hp hm
  rw [← he]
  exact h M (le_trans (le_max_left _ _) hM) hgap Ep Em ψp ψm hp hm

/-- **Theorem A, `f(r) = 1/r`**: `|δ| ≤ exp(-c √(L / log L))` for all large even `L`. -/
theorem theoremA_alphaOne (lam g : ℝ) (hlam : 0 < lam) (hg : 0 < g)
    (hweak : lam * (3 / 2) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam fun r : ℕ => 1 / (r : ℝ)) g →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam fun r : ℕ => 1 / (r : ℝ)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam fun r : ℕ => 1 / (r : ℝ)) flipAll (-1) Em ψm →
      |Em - Ep| ≤ Real.exp (-(c * Real.sqrt ((2 * M : ℕ) / Real.log (2 * M : ℕ)))) := by
  obtain ⟨_, hc⟩ := weak_coupling_c0 hlam.le (by norm_num : (0 : ℝ) ≤ 3 / 2) hg hweak
  obtain ⟨c, hc0, M₀, h⟩ := chain_theoremA_alphaOne_pure lam 1 g _ hlam one_pos hg hc
  refine ⟨c, hc0, max M₀ 2, fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hf : Profile M fun r : ℕ => 1 / (r : ℝ) := by
    rw [one_div_eq_powerLaw]
    exact profile_powerLaw 1 zero_le_one M
  have hbc : (bcoef fun r : ℕ => 1 / (r : ℝ)) = 3 / 2 := by
    unfold bcoef; norm_num
  have hw : lam * bcoef (fun r : ℕ => 1 / (r : ℝ)) * (4 / g + 1 / 2) < 1 := by
    rwa [hbc]
  obtain ⟨gp, gm, _, op, om, _⟩ :=
    proposition1 M hM2 _ hf lam g hlam.le hg hw hgap Ep Em ψp ψm hp hm
  rw [hbc] at op om
  exact h M (le_trans (le_max_left _ _) hM) _ hf.nonneg (fun r _ => le_rfl)
    Ep Em ψp ψm gp gm op om

/-- The same bound for the difference of the two lowest eigenvalues of `H`. -/
theorem theoremA_alphaOne_levels (lam g : ℝ) (hlam : 0 < lam) (hg : 0 < g)
    (hweak : lam * (3 / 2) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam fun r : ℕ => 1 / (r : ℝ)) g →
      level (chainH (L := 2 * M) lam fun r : ℕ => 1 / (r : ℝ)) 1
          - level (chainH (L := 2 * M) lam fun r : ℕ => 1 / (r : ℝ)) 0
        ≤ Real.exp (-(c * Real.sqrt ((2 * M : ℕ) / Real.log (2 * M : ℕ)))) := by
  obtain ⟨c, hc0, M₀, h⟩ := theoremA_alphaOne lam g hlam hg hweak
  refine ⟨c, hc0, max M₀ 2, fun M _ hM hgap => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  set f : ℕ → ℝ := fun r : ℕ => 1 / (r : ℝ) with hfdef
  obtain ⟨Ep, ψp, hp⟩ := chain_exists_sectorLowest (L := 2 * M) lam f 1 (by norm_num)
  obtain ⟨Em, ψm, hm⟩ := chain_exists_sectorLowest (L := 2 * M) lam f (-1) (by norm_num)
  have hf : Profile M f := by
    rw [hfdef, one_div_eq_powerLaw]
    exact profile_powerLaw 1 zero_le_one M
  have hbc : bcoef f = 3 / 2 := by
    rw [hfdef]; unfold bcoef; norm_num
  have hw : lam * bcoef f * (4 / g + 1 / 2) < 1 := by rwa [hbc]
  obtain ⟨_, _, _, _, _, he⟩ :=
    proposition1 M hM2 f hf lam g hlam.le hg hw hgap Ep Em ψp ψm hp hm
  rw [← he]
  exact h M (le_trans (le_max_left _ _) hM) hgap Ep Em ψp ψm hp hm

/-! ## Part 9: the hypotheses of Proposition 1 and Theorem A are not contradictory -/

/-- For every convex profile and every even `L ≥ 4` the chain has bulk gap at least
`4 - λ b L`. In particular it is `4` at `λ = 0`, and it is positive for small `λ > 0`
(with a range of `λ` that shrinks with `L`). -/
theorem spectralGap_chain (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (hf : Profile M f)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    SpectralGap (chainH (L := 2 * M) lam f) (4 - lam * bcoef f * (2 * M : ℕ)) := by
  set H := chainH (L := 2 * M) lam f with hHdef
  have hH : H.IsHermitian := chainH_isHermitian lam f
  have hsymm := symm_of_isHermitian hH
  have h3 : 2 < Fintype.card (Fin (2 * M) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hH, h3, ?_⟩
  obtain ⟨b, heig, horth, hpars⟩ := exists_eigenbasis hH
  set u : (Fin (2 * M) → Bool) → ℝ := cat 1 with hu
  set v : (Fin (2 * M) → Bool) → ℝ := cat (-1) with hv
  have cu := cat_ground (L := 2 * M) f 1 (by norm_num)
  have cv := cat_ground (L := 2 * M) f (-1) (by norm_num)
  have uu : u ⬝ᵥ u = 1 := cu.norm_one
  have vv : v ⬝ᵥ v = 1 := cv.norm_one
  have uv : u ⬝ᵥ v = 0 := sector_orthogonal flipAll_flipAll cu.sector cv.sector
  have vu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact uv
  have uHu : u ⬝ᵥ (H *ᵥ u) = -((2 * M : ℕ) : ℝ) :=
    cat_energy (by omega) lam f 1 (by norm_num)
  have vHv : v ⬝ᵥ (H *ᵥ v) = -((2 * M : ℕ) : ℝ) :=
    cat_energy (by omega) lam f (-1) (by norm_num)
  have uHv : u ⬝ᵥ (H *ᵥ v) = 0 := sector_orthogonal flipAll_flipAll cu.sector
    (inSector_mulVec flipAll_flipAll (chainH_flipAll lam f) cv.sector)
  have vHu : v ⬝ᵥ (H *ᵥ u) = 0 := by
    rw [dot_mulVec_comm hsymm, dotProduct_comm]; exact uHv
  -- the quadratic form on a combination of the first three eigenvectors
  have form : ∀ x : Fin 3 → ℝ,
      let e : Fin 3 → Fin (Fintype.card (Fin (2 * M) → Bool)) :=
        fun k => ⟨k.val, lt_of_lt_of_le k.isLt h3⟩
      let w := ∑ k, x k • b (e k)
      w ⬝ᵥ w = ∑ k, x k ^ 2 ∧ w ⬝ᵥ (H *ᵥ w) = ∑ k : Fin 3, level H k.val * x k ^ 2 := by
    intro x e w
    have einj : ∀ k l : Fin 3, e k = e l ↔ k = l := by
      intro k l
      simp [e, Fin.ext_iff]
    have coef : ∀ k, b (e k) ⬝ᵥ w = x k := by
      intro k
      simp only [w, dotProduct_sum, dotProduct_smul, horth, einj, smul_eq_mul, mul_ite,
        mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    constructor
    · rw [show w ⬝ᵥ w = (∑ k, x k • b (e k)) ⬝ᵥ w from rfl, sum_dotProduct]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_dotProduct, coef, smul_eq_mul, sq]
    · rw [show w ⬝ᵥ (H *ᵥ w) = (∑ k, x k • b (e k)) ⬝ᵥ (H *ᵥ w) from rfl, sum_dotProduct]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_dotProduct, dot_mulVec_comm hsymm, heig, smul_dotProduct, coef,
        smul_eq_mul, smul_eq_mul]
      show x k * (level H k.val * x k) = _
      ring
  -- second level: at most `-L`
  have up : level H 1 ≤ -((2 * M : ℕ) : ℝ) := by
    set i0 : Fin (Fintype.card (Fin (2 * M) → Bool)) := ⟨0, by omega⟩ with hi0
    obtain ⟨x, y, hne, horthw⟩ : ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
        x * (b i0 ⬝ᵥ u) + y * (b i0 ⬝ᵥ v) = 0 := by
      by_cases h : b i0 ⬝ᵥ u = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h]; ring⟩
      · exact ⟨b i0 ⬝ᵥ v, -(b i0 ⬝ᵥ u), Or.inr (neg_ne_zero.mpr h), by ring⟩
    set w := x • u + y • v with hw
    have ww : w ⬝ᵥ w = x ^ 2 + y ^ 2 := by
      simp only [hw, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        uu, vv, uv, vu, smul_eq_mul]
      ring
    have wHw : w ⬝ᵥ (H *ᵥ w) = -((2 * M : ℕ) : ℝ) * (x ^ 2 + y ^ 2) := by
      simp only [hw, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, uHu, vHv, uHv, vHu, smul_eq_mul]
      ring
    have pos : 0 < x ^ 2 + y ^ 2 := by
      rcases hne with h | h
      · have := mul_self_pos.mpr h
        nlinarith [sq_nonneg y]
      · have := mul_self_pos.mpr h
        nlinarith [sq_nonneg x]
    have low : level H 1 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (H *ᵥ w) := by
      rw [hpars w w, hpars w (H *ᵥ w), mul_sum]
      refine sum_le_sum fun k _ => ?_
      have e : b k ⬝ᵥ (H *ᵥ w) = level H k * (b k ⬝ᵥ w) := by
        rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, smul_eq_mul]
      rw [e]
      by_cases k0 : k = i0
      · have : b k ⬝ᵥ w = 0 := by
          rw [k0, hw, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
            smul_eq_mul]
          exact horthw
        rw [this]; simp
      have k1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h => k0 (Fin.ext h)
      have := mul_le_mul_of_nonneg_right (level_mono hH k1 k.isLt)
        (mul_self_nonneg (b k ⬝ᵥ w))
      linarith
    rw [ww, wHw] at low
    exact le_of_mul_le_mul_right low pos
  -- third level: at least `-L + 4 - λ b L`
  have down3 : -((2 * M : ℕ) : ℝ) + 4 - lam * bcoef f * (2 * M : ℕ) ≤ level H 2 := by
    set e : Fin 3 → Fin (Fintype.card (Fin (2 * M) → Bool)) :=
      fun k => ⟨k.val, lt_of_lt_of_le k.isLt h3⟩ with he
    let A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      Matrix.mulVecLin (Matrix.of ![fun k => u ⬝ᵥ b (e k), fun k => v ⬝ᵥ b (e k)])
    obtain ⟨x, hx, x0⟩ : ∃ x ∈ LinearMap.ker A, x ≠ 0 :=
      (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (by simp))
    rw [LinearMap.mem_ker] at hx
    set w := ∑ k, x k • b (e k) with hw
    obtain ⟨ww, wHw⟩ := form x
    change w ⬝ᵥ w = _ at ww
    change w ⬝ᵥ (H *ᵥ w) = _ at wHw
    have lin : ∀ p : (Fin (2 * M) → Bool) → ℝ,
        p ⬝ᵥ w = ∑ k, (p ⬝ᵥ b (e k)) * x k := by
      intro p
      rw [hw, dotProduct_sum]
      exact sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
    have uw : u ⬝ᵥ w = 0 := by
      rw [lin]
      exact congrFun hx 0
    have vw : v ⬝ᵥ w = 0 := by
      rw [lin]
      exact congrFun hx 1
    have pos : 0 < ∑ k, x k ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp x0
      refine sum_pos' (fun i _ => sq_nonneg _) ⟨k, mem_univ _, ?_⟩
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
    have above : w ⬝ᵥ (H *ᵥ w) ≤ level H 2 * (w ⬝ᵥ w) := by
      rw [ww, wHw, mul_sum]
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact level_mono hH (by have := k.isLt; omega) h3
    -- `w` vanishes on the two ferromagnetic configurations
    have r2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
    have su : u ⬝ᵥ w = (Real.sqrt 2)⁻¹ * (w (fun _ => false) + 1 * w (fun _ => true)) :=
      sum_cat 1 w
    have sv : v ⬝ᵥ w = (Real.sqrt 2)⁻¹ * (w (fun _ => false) + (-1) * w (fun _ => true)) :=
      sum_cat (-1) w
    have a1 := (mul_eq_zero.mp (su.symm.trans uw)).resolve_left r2
    have a2 := (mul_eq_zero.mp (sv.symm.trans vw)).resolve_left r2
    have wf : w (fun _ => false) = 0 := by linarith
    have wt : w (fun _ => true) = 0 := by linarith
    have diag : (-((2 * M : ℕ) : ℝ) + 4) * (w ⬝ᵥ w)
        ≤ w ⬝ᵥ (chainH (L := 2 * M) 0 f *ᵥ w) := by
      have Hmul : ∀ σ, (chainH (L := 2 * M) 0 f *ᵥ w) σ
          = (-∑ j, z σ j * z σ (j + 1)) * w σ := by
        intro σ
        simp only [mulVec, dotProduct, chainH, of_apply, zero_mul, add_zero, ite_mul,
          sum_ite_eq, mem_univ, if_true]
      unfold dotProduct
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [Hmul]
      by_cases s0 : σ = fun _ => false
      · rw [s0, wf]; simp
      by_cases s1 : σ = fun _ => true
      · rw [s1, wt]; simp
      have := mul_le_mul_of_nonneg_right (two_walls σ s0 s1) (mul_self_nonneg (w σ))
      nlinarith
    have pert := mul_le_mul_of_nonneg_left (stepA M hM f hf w) hlam
    have split : w ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (chainH (L := 2 * M) 0 f *ᵥ w)
        + lam * (w ⬝ᵥ (Vmat f *ᵥ w)) := by
      rw [hHdef, chainH_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have wpos : 0 < w ⬝ᵥ w := by rw [ww]; exact pos
    refine le_of_mul_le_mul_right ?_ wpos
    linarith
  linarith

lemma spectralGap_weaken {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    {g g' : ℝ} (h : SpectralGap H g) (hg : g' ≤ g) : SpectralGap H g' :=
  ⟨h.1, h.2.1, by linarith [h.2.2]⟩

/-- At `λ = 0` the hypotheses of Proposition 1 hold with `g = 4` for every even `L ≥ 4`
and every convex profile. -/
theorem prop1_hypotheses_at_zero (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ)
    (hf : Profile M f) :
    SpectralGap (chainH (L := 2 * M) 0 f) 4 ∧ (0 : ℝ) * bcoef f * (4 / 4 + 1 / 2) < 1 := by
  refine ⟨?_, by norm_num⟩
  have := spectralGap_chain M hM f hf 0 le_rfl
  simpa using this

/-- All hypotheses of `theoremA_finite` hold together **with `λ > 0`** for every large even
`L` (profile `r^(-α)`, `g = 1`). Here `λ = 1 / (b L)` depends on `L`: whether the gap holds
for a fixed `λ > 0` uniformly in `L` is the assumption of the paper and is not proved. -/
theorem theoremA_finite_hypotheses_satisfiable (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∃ lam g : ℝ, 0 < lam ∧ 0 < g ∧ 2 ≤ M ∧
        Profile M (fun r : ℕ => (r : ℝ) ^ (-α)) ∧
        lam * (bcoef fun r : ℕ => (r : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1 ∧
        SpectralGap (chainH (L := 2 * M) lam fun r : ℕ => (r : ℝ) ^ (-α)) g ∧
        g ≤ lam * couplingSum (2 * M) (fun r : ℕ => (r : ℝ) ^ (-α)) * (2 * M : ℕ) ∧
        1600 * lam * couplingSum (2 * M) (fun r : ℕ => (r : ℝ) ^ (-α))
          ≤ (1 - 4 * lam * (bcoef fun r : ℕ => (r : ℝ) ^ (-α)) / g) * g * (2 * M : ℕ) := by
  have h1α : 0 < 1 - α := by linarith
  have big : ∀ᶠ M : ℕ in Filter.atTop, (2 : ℝ) ≤ (M : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop h1α).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp big
  refine ⟨max M₁ 1600, fun M _ hM => ?_⟩
  have hM1600 : 1600 ≤ M := le_trans (le_max_right _ _) hM
  have hpow := hM₁ M (le_trans (le_max_left _ _) hM)
  have hf := profile_powerLaw α hα0.le M
  obtain ⟨b1, b2⟩ := bcoef_powerLaw_bounds α hα0.le hα1.le
  rw [← bcoef_powerLaw] at b1 b2
  set f : ℕ → ℝ := fun r : ℕ => (r : ℝ) ^ (-α) with hfdef
  set b := bcoef f with hbdef
  set L : ℝ := ((2 * M : ℕ) : ℝ) with hL
  have hLbig : (3200 : ℝ) ≤ L := by
    have : (3200 : ℕ) ≤ 2 * M := by omega
    rw [hL]; exact_mod_cast this
  have hL0 : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  set lam := 1 / (b * L) with hlam
  have hlam0 : 0 < lam := by positivity
  have lb : lam * b = 1 / L := by rw [hlam]; field_simp
  have inv_small : 1 / L ≤ 1 / 3200 := one_div_le_one_div_of_le (by norm_num) hLbig
  have inv_pos : 0 < 1 / L := by positivity
  -- bounds on `F`
  have Fle : couplingSum (2 * M) f ≤ L := by
    unfold couplingSum
    have : ∀ r ∈ Ico 1 (2 * M), f (min r (2 * M - r)) ≤ 1 := by
      intro r hr
      rw [mem_Ico] at hr
      have h1 : (1 : ℝ) ≤ ((min r (2 * M - r) : ℕ) : ℝ) := by
        have : 1 ≤ min r (2 * M - r) := by omega
        exact_mod_cast this
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, hL]
    exact_mod_cast Nat.sub_le _ _
  have Fge : 2 ≤ couplingSum (2 * M) f := by
    have hM0 : (0 : ℝ) < M := by
      have : 0 < M := by omega
      exact_mod_cast this
    have : ∀ r ∈ Ico 1 (2 * M), (M : ℝ) ^ (-α) ≤ f (min r (2 * M - r)) := by
      intro r hr
      rw [mem_Ico] at hr
      have h1 : (0 : ℝ) < ((min r (2 * M - r) : ℕ) : ℝ) := by
        have : 0 < min r (2 * M - r) := by omega
        exact_mod_cast this
      have h2 : ((min r (2 * M - r) : ℕ) : ℝ) ≤ M := by
        have : min r (2 * M - r) ≤ M := by omega
        exact_mod_cast this
      exact Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith)
    have s := sum_le_sum this
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at s
    have h3 : (M : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by
      have : M ≤ 2 * M - 1 := by omega
      exact_mod_cast this
    have h4 : (M : ℝ) * (M : ℝ) ^ (-α) = (M : ℝ) ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM0.le (-α))
    unfold couplingSum
    linarith
  set F := couplingSum (2 * M) f with hF
  have lamFL : lam * F * L = F / b := by rw [hlam]; field_simp
  refine ⟨lam, 1, hlam0, one_pos, by omega, hf, ?_, ?_, ?_, ?_⟩
  · rw [lb]; linarith
  · have gap := spectralGap_chain M (by omega) f hf lam hlam0.le
    refine spectralGap_weaken gap ?_
    have e : lam * bcoef f * ((2 * M : ℕ) : ℝ) = 1 := by
      rw [← hbdef, ← hL, lb]; field_simp
    rw [e]; norm_num
  · rw [lamFL, le_div_iff₀ hb0]
    linarith
  · have c0 : (1 : ℝ) / 2 ≤ 1 - 4 * lam * b / 1 := by
      rw [div_one, mul_assoc, lb]; linarith
    have lF : lam * F ≤ 1 := by
      have : lam * F * L ≤ 1 * L := by
        rw [lamFL, one_mul, div_le_iff₀ hb0]
        have := mul_le_mul_of_nonneg_left b1 hL0.le
        linarith
      exact le_of_mul_le_mul_right this hL0
    have := mul_le_mul_of_nonneg_right c0 hL0.le
    nlinarith

/-! ## Part 10: the bounds of Theorem A for the chord distance

`f(r) = ((L/π) sin(π r / L))^(-α)` depends on `L`; Proposition 1 and the finite-size theorems
allow it, because on `{1, …, L/2}` it is nonincreasing, convex and at most `(π/2)^α r^(-α)`. -/

/-- `f(r) = ((L/π) sin(π r / L))^(-α)`. -/
noncomputable def chord (L : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  ((L : ℝ) / Real.pi * Real.sin (Real.pi * r / L)) ^ (-α)

/-- The same profile, set to `0` beyond `L / 2`, where it is never used. -/
noncomputable def chordT (M : ℕ) (α : ℝ) (r : ℕ) : ℝ := if r ≤ M then chord (2 * M) α r else 0

lemma chainH_chordT (M : ℕ) [NeZero M] (lam α : ℝ) :
    chainH (L := 2 * M) lam (chordT M α) = chainH (L := 2 * M) lam (chord (2 * M) α) := by
  ext σ τ
  simp only [chainH, of_apply]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : ringDist i j ≤ M := by have := ringDist_le i j; omega
  simp only [chordT, if_pos h]

/-- The chord distance on `{1, …, M}` lies between `2 r / π` and `r`. -/
lemma chord_base {M r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) :
    2 / Real.pi * r ≤ ((2 * M : ℕ) : ℝ) / Real.pi * Real.sin (Real.pi * r / ((2 * M : ℕ) : ℝ)) ∧
    ((2 * M : ℕ) : ℝ) / Real.pi * Real.sin (Real.pi * r / ((2 * M : ℕ) : ℝ)) ≤ r := by
  have hpi := Real.pi_pos
  have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have h0 : 0 ≤ Real.pi * r / ((2 * M : ℕ) : ℝ) := by positivity
  have h1 : Real.pi * r / ((2 * M : ℕ) : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hL (by norm_num)]
    have : (r : ℝ) * 2 ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : r * 2 ≤ 2 * M)
    nlinarith
  have hc : 0 ≤ ((2 * M : ℕ) : ℝ) / Real.pi := by positivity
  constructor
  · calc 2 / Real.pi * r
        = ((2 * M : ℕ) : ℝ) / Real.pi * (2 / Real.pi * (Real.pi * r / ((2 * M : ℕ) : ℝ))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin h0 h1) hc
  · calc _ ≤ ((2 * M : ℕ) : ℝ) / Real.pi * (Real.pi * r / ((2 * M : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sin_le h0) hc
      _ = r := by field_simp

lemma chord_base_pos {M r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) :
    0 < ((2 * M : ℕ) : ℝ) / Real.pi * Real.sin (Real.pi * r / ((2 * M : ℕ) : ℝ)) := by
  have hpi := Real.pi_pos
  have : (0 : ℝ) < r := by exact_mod_cast hr
  exact lt_of_lt_of_le (by positivity) (chord_base hr hrM).1

/-- `f(r) ≤ (π/2)^α r^(-α)` on `{1, …, M}`. -/
lemma chordT_le {M : ℕ} {α : ℝ} (hα : 0 ≤ α) (r : ℕ) (hr : 1 ≤ r) :
    chordT M α r ≤ (Real.pi / 2) ^ α * (r : ℝ) ^ (-α) := by
  have hpi := Real.pi_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold chordT
  split_ifs with h
  · unfold chord
    calc _ ≤ (2 / Real.pi * r) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (chord_base hr h).1 (by linarith)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) hr0.le, Real.rpow_neg (by positivity),
            ← Real.inv_rpow (by positivity), inv_div]
  · positivity

/-- `r^(-α) ≤ f(r)` on `{1, …, M}`. -/
lemma chordT_ge {M r : ℕ} {α : ℝ} (hα : 0 ≤ α) (hr : 1 ≤ r) (h : r ≤ M) :
    (r : ℝ) ^ (-α) ≤ chordT M α r := by
  unfold chordT chord
  rw [if_pos h]
  exact Real.rpow_le_rpow_of_nonpos (chord_base_pos hr h) (chord_base hr h).2 (by linarith)

lemma profile_chordT {M : ℕ} {α : ℝ} (hα : 0 ≤ α) : Profile M (chordT M α) where
  nonneg r := by
    unfold chordT
    split_ifs with h
    · rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; unfold chord; simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero]
        exact Real.rpow_nonneg le_rfl _
      · exact Real.rpow_nonneg (chord_base_pos h0 h).le _
    · exact le_rfl
  anti r hr hrM := by
    have hpi := Real.pi_pos
    have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
    unfold chordT chord
    rw [if_pos hrM, if_pos (by omega)]
    refine Real.rpow_le_rpow_of_nonpos (chord_base_pos hr (by omega)) ?_ (by linarith)
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_)
      (by positivity)
    · have : 0 ≤ Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ) := by positivity
      linarith
    · rw [div_le_div_iff₀ hL (by norm_num)]
      have : ((r + 1 : ℕ) : ℝ) * 2 ≤ ((2 * M : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (r + 1) * 2 ≤ 2 * M)
      nlinarith
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hpi.le) hL.le
  convex r hr hrM := by
    have hpi := Real.pi_pos
    have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
    have p0 := chord_base_pos (M := M) hr (by omega)
    have p1 := chord_base_pos (M := M) (r := r + 1) (by omega) (by omega)
    have p2 := chord_base_pos (M := M) (r := r + 2) (by omega) hrM
    unfold chordT chord
    rw [if_pos (by omega), if_pos (by omega), if_pos hrM]
    set A := ((2 * M : ℕ) : ℝ) / Real.pi * Real.sin (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) with hA
    set B := ((2 * M : ℕ) : ℝ) / Real.pi *
      Real.sin (Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) with hB
    set C := ((2 * M : ℕ) : ℝ) / Real.pi *
      Real.sin (Real.pi * ((r + 2 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) with hC
    have key : A * C ≤ B ^ 2 := by
      set x := Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) with hx
      set h := Real.pi / ((2 * M : ℕ) : ℝ) with hh
      have e0 : Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ) = x - h := by
        rw [hx, hh]; push_cast; ring
      have e2 : Real.pi * ((r + 2 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) = x + h := by
        rw [hx, hh]; push_cast; ring
      have e : Real.sin (x - h) * Real.sin (x + h) ≤ Real.sin x ^ 2 := by
        rw [Real.sin_sub, Real.sin_add]
        have c1 := Real.sin_sq_add_cos_sq x
        have c2 := Real.sin_sq_add_cos_sq h
        have : (Real.sin x * Real.cos h - Real.cos x * Real.sin h)
            * (Real.sin x * Real.cos h + Real.cos x * Real.sin h)
            = Real.sin x ^ 2 - Real.sin h ^ 2 := by
          linear_combination (-(Real.sin h ^ 2)) * c1 + Real.sin x ^ 2 * c2
        rw [this]; nlinarith [sq_nonneg (Real.sin h)]
      rw [hA, hC, e0, e2, hB]
      have c0 : 0 ≤ (((2 * M : ℕ) : ℝ) / Real.pi) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left e c0]
    have h1 : B ^ (-α) ≤ A ^ (-α / 2) * C ^ (-α / 2) := by
      rw [← Real.mul_rpow p0.le p2.le]
      calc B ^ (-α) = (B ^ 2) ^ (-α / 2) := by
            rw [← Real.rpow_natCast B 2, ← Real.rpow_mul p1.le]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mul_pos p0 p2) key (by linarith)
    have sA : A ^ (-α) = (A ^ (-α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul p0.le]; congr 1; push_cast; ring
    have sC : C ^ (-α) = (C ^ (-α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul p2.le]; congr 1; push_cast; ring
    rw [sA, sC]
    nlinarith [sq_nonneg (A ^ (-α / 2) - C ^ (-α / 2))]

/-- `2 f(1) - f(2)` is eventually below every number larger than `2 - 2^(-α)`. -/
lemma bcoef_chordT {α b : ℝ} (hα : 0 ≤ α) (hb : 2 - (2 : ℝ) ^ (-α) < b) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → bcoef (chordT M α) ≤ b := by
  have hpi := Real.pi_pos
  have t0 : Filter.Tendsto (fun M : ℕ => Real.pi / ((2 * M : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun M => by simp; omega) Filter.tendsto_id))
  have t1 : Filter.Tendsto (fun M : ℕ => Real.sinc (Real.pi / ((2 * M : ℕ) : ℝ)) ^ (-α))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sinc.tendsto 0).comp t0
    rw [Real.sinc_zero] at h
    have := h.rpow_const (p := -α) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have t2 := (t1.const_mul 2).sub_const ((2 : ℝ) ^ (-α))
  rw [mul_one] at t2
  obtain ⟨M₀, h⟩ := Filter.eventually_atTop.mp (t2.eventually_le_const hb)
  refine ⟨max M₀ 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have h1 := h M (le_trans (le_max_left _ _) hM)
  have h2 := chordT_ge (M := M) (r := 2) hα (by norm_num) hM2
  have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have h3 : chordT M α 1 = Real.sinc (Real.pi / ((2 * M : ℕ) : ℝ)) ^ (-α) := by
    unfold chordT chord
    rw [if_pos (by omega), Real.sinc_of_ne_zero (by positivity)]
    congr 1
    rw [Nat.cast_one, mul_one]; field_simp
  unfold bcoef
  rw [h3]
  push_cast at h2
  linarith

lemma chainOrder_mono {L : ℕ} {c c' : ℝ} (h : c' ≤ c) {ψ : (Fin L → Bool) → ℝ}
    (hψ : ChainOrder c ψ) : ChainOrder c' ψ := by
  unfold ChainOrder at *
  exact le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hψ

/-- Proposition 1 for the chord distance, with constants that do not depend on `L`. -/
lemma chord_data (α lam g : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) (hg : 0 < g)
    (hweak : lam * (2 - (2 : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1) :
    ∃ c₀ > 0, ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam (chord (2 * M) α)) g →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll (-1) Em ψm →
      IsSectorGround (chainH lam (chordT M α)) flipAll 1 Ep g ψp ∧
      IsSectorGround (chainH lam (chordT M α)) flipAll (-1) Em g ψm ∧
      ChainOrder c₀ ψp ∧ ChainOrder c₀ ψm := by
  have hk : 0 < lam * (4 / g + 1 / 2) := by positivity
  set β := 2 - (2 : ℝ) ^ (-α) with hβ
  have hβ1 : 1 ≤ β := (bcoef_powerLaw_bounds α hα hα1).1
  have hlt : β < 1 / (lam * (4 / g + 1 / 2)) := by
    rw [lt_div_iff₀ hk]; linarith
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  rw [lt_div_iff₀ hk] at hb2
  have hwb : lam * b * (4 / g + 1 / 2) < 1 := by linarith
  obtain ⟨_, hc⟩ := weak_coupling_c0 hlam.le (by linarith : 0 ≤ b) hg hwb
  obtain ⟨M₀, hM₀⟩ := bcoef_chordT hα hb1
  refine ⟨_, hc, max M₀ 2, le_max_right _ _, fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hbc := hM₀ M (le_trans (le_max_left _ _) hM)
  rw [← chainH_chordT] at hgap hp hm
  have hw : lam * bcoef (chordT M α) * (4 / g + 1 / 2) < 1 := by
    refine lt_of_le_of_lt ?_ hwb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc hlam.le) (by positivity)
  obtain ⟨gp, gm, _, op, om, _⟩ :=
    proposition1 M hM2 _ (profile_chordT hα) lam g hlam.le hg hw hgap Ep Em ψp ψm hp hm
  have hmono : 1 - 4 * lam * b / g ≤ 1 - 4 * lam * bcoef (chordT M α) / g := by
    have : 4 * lam * bcoef (chordT M α) / g ≤ 4 * lam * b / g :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbc (by positivity)) hg.le
    linarith
  exact ⟨gp, gm, chainOrder_mono hmono op, chainOrder_mono hmono om⟩

/-- Upper bound for the ring with chord distance, `0 < α < 1`: `|δ| ≤ exp(-c L^(α/2))`. -/
theorem chord_upper_powerLaw (α lam g : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hg : 0 < g) (hweak : lam * (2 - (2 : ℝ) ^ (-α)) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam (chord (2 * M) α)) g →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll (-1) Em ψm →
      |Em - Ep| ≤ Real.exp (-(c * ((2 * M : ℕ) : ℝ) ^ (α / 2))) := by
  have hpi := Real.pi_pos
  obtain ⟨c₀, hc₀, M₁, _, h1⟩ := chord_data α lam g hα0.le hα1.le hlam hg hweak
  obtain ⟨c, hc, M₂, h2⟩ := chain_theoremA_powerLaw_pure α lam ((Real.pi / 2) ^ α) g c₀ hα0 hα1
    hlam (by positivity) hg hc₀
  refine ⟨c, hc, max M₁ M₂, fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  obtain ⟨gp, gm, op, om⟩ := h1 M (le_trans (le_max_left _ _) hM) hgap Ep Em ψp ψm hp hm
  exact h2 M (le_trans (le_max_right _ _) hM) _ (profile_chordT (M := M) hα0.le).nonneg
    (chordT_le hα0.le) Ep Em ψp ψm gp gm op om

/-- Upper bound for the ring with chord distance, `α = 1`: `|δ| ≤ exp(-c √(L / log L))`. -/
theorem chord_upper_alphaOne (lam g : ℝ) (hlam : 0 < lam) (hg : 0 < g)
    (hweak : lam * (3 / 2) * (4 / g + 1 / 2) < 1) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      SpectralGap (chainH (L := 2 * M) lam (chord (2 * M) 1)) g →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam (chord (2 * M) 1)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam (chord (2 * M) 1)) flipAll (-1) Em ψm →
      |Em - Ep| ≤ Real.exp (-(c * Real.sqrt ((2 * M : ℕ) / Real.log (2 * M : ℕ)))) := by
  have hpi := Real.pi_pos
  have hw : lam * (2 - (2 : ℝ) ^ (-(1 : ℝ))) * (4 / g + 1 / 2) < 1 := by
    rw [Real.rpow_neg_one, show (2 : ℝ) - 2⁻¹ = 3 / 2 by norm_num]; exact hweak
  obtain ⟨c₀, hc₀, M₁, _, h1⟩ := chord_data 1 lam g zero_le_one le_rfl hlam hg hw
  obtain ⟨c, hc, M₂, h2⟩ := chain_theoremA_alphaOne_pure lam (Real.pi / 2) g c₀ hlam
    (by positivity) hg hc₀
  refine ⟨c, hc, max M₁ M₂, fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  obtain ⟨gp, gm, op, om⟩ := h1 M (le_trans (le_max_left _ _) hM) hgap Ep Em ψp ψm hp hm
  refine h2 M (le_trans (le_max_right _ _) hM) _ (profile_chordT (M := M) zero_le_one).nonneg
    (fun r hr => ?_) Ep Em ψp ψm gp gm op om
  have := chordT_le (M := M) (α := 1) zero_le_one r hr
  rwa [Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv] at this

end IsingSplitting

#print axioms IsingSplitting.double_commutator
#print axioms IsingSplitting.cutoff_cost
#print axioms IsingSplitting.variance_bound
#print axioms IsingSplitting.prob_n0_le_half
#print axioms IsingSplitting.layer_step
#print axioms IsingSplitting.layers
#print axioms IsingSplitting.trial_state
#print axioms IsingSplitting.splitting_le_layers
#print axioms IsingSplitting.splitting_le_exp
#print axioms IsingSplitting.chainH_flipAll
#print axioms IsingSplitting.chainH_rowSum
#print axioms IsingSplitting.chain_admissible
#print axioms IsingSplitting.chain_theoremA
#print axioms IsingSplitting.chain_theoremA_littleO
#print axioms IsingSplitting.chain_theoremA_powerLaw
#print axioms IsingSplitting.chain_theoremA_alphaOne
#print axioms IsingSplitting.chain_theoremA_powerLaw_pure
#print axioms IsingSplitting.chain_theoremA_alphaOne_pure
#print axioms IsingSplitting.isSectorGround_of_spectrum
#print axioms IsingSplitting.hypotheses_satisfiable
#print axioms IsingSplitting.stepA
#print axioms IsingSplitting.wext_psd
#print axioms IsingSplitting.charpoly_eq_prod_level
#print axioms IsingSplitting.level_mono
#print axioms IsingSplitting.exists_sectorLowest
#print axioms IsingSplitting.two_lowest
#print axioms IsingSplitting.chain_exists_sectorLowest
#print axioms IsingSplitting.stepB
#print axioms IsingSplitting.stepCD
#print axioms IsingSplitting.proposition1
#print axioms IsingSplitting.theoremA_finite
#print axioms IsingSplitting.profile_powerLaw
#print axioms IsingSplitting.bcoef_powerLaw
#print axioms IsingSplitting.bcoef_powerLaw_bounds
#print axioms IsingSplitting.theoremA_powerLaw
#print axioms IsingSplitting.theoremA_powerLaw_levels
#print axioms IsingSplitting.theoremA_alphaOne
#print axioms IsingSplitting.theoremA_alphaOne_levels
#print axioms IsingSplitting.spectralGap_chain
#print axioms IsingSplitting.prop1_hypotheses_at_zero
#print axioms IsingSplitting.theoremA_finite_hypotheses_satisfiable
#print axioms IsingSplitting.chord_upper_powerLaw
#print axioms IsingSplitting.chord_upper_alphaOne
