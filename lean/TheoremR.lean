import Mathlib

/-!
# Theorem R: a lower bound on the splitting for long-range Ising rings

Ring of `L = 2M` spins, `H = -∑ Z_j Z_{j+1} + λ ∑_{i≠j} f(d_ij) X_i X_j` (ordered pairs, `d_ij` the
ring distance), `S` the flip of all spins, `E₊`, `E₋` the lowest energies in the sectors `S = ±1`.

Main statements, at the end of the file:

* `theoremR_trace`: if `K = (f(i+k+1))`, `0 ≤ i, k < M`, is positive semidefinite and
  `x = 2 λ ∑_{r odd} f(r) ≥ 57`, then `(-1)^M Tr (S e^{-NH}) ≥ exp(-6.67 L / √x) Tr e^{-NH}` for
  every `N ≥ 1/20`.
* `theoremR_finite`: if `K = (f(i+k+1))`, `0 ≤ i, k < M`, is positive semidefinite, the third
  eigenvalue is at least `g` above the lowest one and `x = 2 λ ∑_{r odd} f(r) ≥ 57`, then
  `(-1)^M (E₋ - E₊) ≥ exp(-6.67 L / √x) / (2N)`, with `N` of order `L / g`.
* `theoremR_powerLaw`: `f(r) = ((L/π) sin(π r / L))^(-α)`, `0 < α < 1`, any `λ > 0`: for all large
  `M`, `(-1)^M (E₋ - E₊) ≥ exp(-7 L^((1+α)/2) / √λ)`.
* `theoremR_alphaOne`: the same with `α = 1`: `(-1)^M (E₋ - E₊) ≥ exp(-7 L / √(λ log L))`.

The gap is a hypothesis. That it holds uniformly in `L` is not proved, for any `λ > 0`. It separates
the third level from the lowest one and does not say that the two lowest levels lie in different
sectors. At strong coupling they need not, and then the bounds hold but are far from sharp.
`exists_sector_states`: the lowest states of both sectors exist.
The definitions of Part 0 are the ones of `TheoremA.lean`, copied without change.

Part 0: definitions and spectral facts shared with `TheoremA.lean`.
Part 1: the cone of reflection positive kernels.
Part 2: cuts of the ring and the chessboard argument.
Part 3: entrywise bounds for exponentials of matrices.
Part 4: the ring cut in two; reflection positivity with fields and rotations.
Part 5: Gaussian domination with rotations inserted.
Part 6: a rotation at one site.
Part 7: the three lines theorem and the bound on the trace of the parity.
Part 8: from the trace to the splitting.
Part 9: change of basis between `Z` and `X`.
Part 10: the finite-size theorem and the ring with chord distance.
-/

/-! ## Part 0: definitions and spectral facts shared with `TheoremA.lean` -/

namespace IsingSplitting

open Finset Matrix

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `φ` has parity `s` under the spin flip `S`. -/
def InSector (S : ι → ι) (s : ℝ) (φ : ι → ℝ) : Prop := ∀ a, φ (S a) = s * φ a

open Classical in
/-- `level H k` is the `k`-th eigenvalue of the Hermitian matrix `H` in **increasing** order,
counted with multiplicity: `level H 0` is the lowest, `level H 1` the second, `level H 2` the
third. It is Mathlib's `eigenvalues₀` (which is decreasing) read backwards. -/
noncomputable def level (H : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  if h : H.IsHermitian ∧ k < Fintype.card ι then h.1.eigenvalues₀ (Fin.rev ⟨k, h.2⟩) else 0

lemma level_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {k : ℕ} (hk : k < Fintype.card ι) :
    level H k = hH.eigenvalues₀ (Fin.rev ⟨k, hk⟩) := by
  rw [level, dif_pos ⟨hH, hk⟩]

lemma level_mono {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {k l : ℕ} (hkl : k ≤ l)
    (hl : l < Fintype.card ι) : level H k ≤ level H l := by
  rw [level_eq hH (lt_of_le_of_lt hkl hl), level_eq hH hl]
  exact hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hkl)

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

/-- `ψ` is a normalized eigenvector in the sector `s` whose energy `E` is the lowest one of
that sector. -/
structure IsSectorLowest (H : Matrix ι ι ℝ) (S : ι → ι) (s E : ℝ) (ψ : ι → ℝ) : Prop where
  sector : InSector S s ψ
  norm_one : ψ ⬝ᵥ ψ = 1
  eigen : H *ᵥ ψ = E • ψ
  lowest : ∀ φ : ι → ℝ, InSector S s φ → E * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ (H *ᵥ φ)

omit [DecidableEq ι] in
lemma inSector_mulVec {H : Matrix ι ι ℝ} {S : ι → ι} (hS : Function.Involutive S)
    (hcomm : ∀ a b, H (S a) (S b) = H a b) {s : ℝ} {v : ι → ℝ} (hv : InSector S s v) :
    InSector S s (H *ᵥ v) := by
  intro a
  rw [← mulVec_flip H S hS hcomm, show (fun b => v (S b)) = s • v from funext hv, mulVec_smul]
  rfl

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

end Spectrum

section Chain

variable {L : ℕ}

/-- `σ i = true` means spin down at site `i`. -/
def z (σ : Fin L → Bool) (i : Fin L) : ℝ := if σ i then -1 else 1

/-- `S = ∏ X_j` on configurations. -/
def flipAll (σ : Fin L → Bool) : Fin L → Bool := fun i => !σ i

/-- `X_i` on configurations. -/
def flipAt (i : Fin L) (σ : Fin L → Bool) : Fin L → Bool := Function.update σ i (!σ i)

/-- Ring distance `min(|i-j|, L - |i-j|)`. -/
def ringDist (i j : Fin L) : ℕ := min (Nat.dist i j) (L - Nat.dist i j)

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

lemma z_mul_self (σ : Fin L → Bool) (a : Fin L) : z σ a * z σ a = 1 := by
  unfold z; cases σ a <;> norm_num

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

lemma chainH_isHermitian {L : ℕ} [NeZero L] (lam : ℝ) (f : ℕ → ℝ) :
    (chainH (L := L) lam f).IsHermitian := by
  ext σ τ
  simp [conjTranspose_apply, chainH_symm lam f τ σ]

end Chain

end IsingSplitting

/-! ## Part 1: Reflection-positive families and their exponentials

A family `G s t` of matrices on `A × A` is reflection positive if the kernel
`((s,a,a'),(t,b,b')) ↦ G s t (a,b) (a',b')` is positive semidefinite. -/

section RCone

open Finset Matrix ComplexConjugate Filter Topology
open NormedSpace (exp)
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace IsingRing

section Cone

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- The kernel of a family. -/
def ker (G : S → S → Matrix (A × A) (A × A) ℂ) : Matrix (S × A × A) (S × A × A) ℂ :=
  Matrix.of fun p q => G p.1 q.1 (p.2.1, q.2.1) (p.2.2, q.2.2)

/-- Reflection positivity of a family. -/
def RP (G : S → S → Matrix (A × A) (A × A) ℂ) : Prop := (ker G).PosSemidef

/-- `B_s ⊗ conj B_t`. -/
def tens (B : S → Matrix A A ℂ) (s t : S) : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => B s p.1 q.1 * conj (B t p.2 q.2)

lemma RP.add {G G' : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) (h' : RP G') :
    RP fun s t => G s t + G' s t := by
  have := Matrix.PosSemidef.add h h'
  exact this

lemma RP.smul {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) {c : ℝ} (hc : 0 ≤ c) :
    RP fun s t => (c : ℂ) • G s t := by
  have := Matrix.PosSemidef.smul h (a := (c : ℂ)) (by exact_mod_cast hc)
  exact this

lemma rp_tens (B : S → Matrix A A ℂ) : RP (tens B) := by
  have := posSemidef_vecMulVec_self_star (fun p : S × A × A => B p.1 p.2.1 p.2.2)
  exact this

lemma tens_one : (tens fun _ : S => (1 : Matrix A A ℂ))
      = fun _ _ : S => (1 : Matrix (A × A) (A × A) ℂ) := by
  funext s t
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [tens, of_apply, one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma RP.one : RP fun _ _ : S => (1 : Matrix (A × A) (A × A) ℂ) := by
  have h := rp_tens (S := S) (A := A) fun _ => 1
  rwa [tens_one] at h

lemma sum_fiber {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) (F : Q × A → ℂ) :
    ∑ p : Q × A, (if q = p.1 then (1 : ℂ) else 0) * F p = ∑ m, F (q, m) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma RP.mul {G G' : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) (h' : RP G') :
    RP fun s t => G s t * G' s t := by
  have h1 := h.submatrix (fun p : (S × A × A) × A => (p.1.1, p.1.2.1, p.2))
  have h2 := h'.submatrix (fun p : (S × A × A) × A => (p.1.1, p.2, p.1.2.2))
  set V : Matrix (S × A × A) ((S × A × A) × A) ℂ :=
    Matrix.of fun q p => if q = p.1 then (1 : ℂ) else 0 with hV
  have h4 := (h1.hadamard h2).mul_mul_conjTranspose_same V
  have e : ∀ x q, Vᴴ x q = if q = x.1 then (1 : ℂ) else 0 := by
    intro x q
    rw [conjTranspose_apply, hV, of_apply]
    split_ifs <;> simp
  have e2 : ker (fun s t => G s t * G' s t) = V * (((ker G).submatrix
      (fun p : (S × A × A) × A => (p.1.1, p.1.2.1, p.2))
      (fun p : (S × A × A) × A => (p.1.1, p.1.2.1, p.2))) ⊙ ((ker G').submatrix
      (fun p : (S × A × A) × A => (p.1.1, p.2, p.1.2.2))
      (fun p : (S × A × A) × A => (p.1.1, p.2, p.1.2.2)))) * Vᴴ := by
    ext p q
    rw [Matrix.mul_apply]
    simp_rw [e, mul_comm _ (ite _ _ _)]
    rw [sum_fiber]
    simp_rw [Matrix.mul_apply, hV, of_apply]
    simp_rw [sum_fiber]
    simp only [ker, of_apply, mul_apply, hadamard_apply, submatrix_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  unfold RP
  rw [e2]
  exact h4

lemma RP.pow {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) (k : ℕ) :
    RP fun s t => G s t ^ k := by
  induction k with
  | zero => simpa using RP.one
  | succ k ih => simp_rw [pow_succ]; exact ih.mul h

lemma RP.zero : RP fun _ _ : S => (0 : Matrix (A × A) (A × A) ℂ) := by
  have := Matrix.PosSemidef.zero (n := S × A × A) (R := ℂ)
  exact this

lemma RP.sum {ι : Type*} (I : Finset ι) {G : ι → S → S → Matrix (A × A) (A × A) ℂ}
    (h : ∀ i ∈ I, RP (G i)) : RP fun s t => ∑ i ∈ I, G i s t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using RP.zero
  | insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma isClosed_posSemidef {n : Type*} [Fintype n] :
    IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  have : {M : Matrix n n ℂ | M.PosSemidef}
      = {M | Mᴴ = M} ∩ ⋂ x : n → ℂ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [this]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const (by fun_prop)

lemma tendsto_matrix {ι m n : Type*} {l : Filter ι} {f : ι → Matrix m n ℂ} {M : Matrix m n ℂ} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (M i j)) := by
  constructor
  · intro h i j
    exact ((continuous_id.matrix_elem i j).tendsto M).comp h
  · intro h
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

lemma RP.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {G : ι → S → S → Matrix (A × A) (A × A) ℂ} {G' : S → S → Matrix (A × A) (A × A) ℂ}
    (h : ∀ i, RP (G i)) (ht : ∀ s t, Tendsto (fun i => G i s t) l (𝓝 (G' s t))) : RP G' := by
  have ht' : Tendsto (fun i => ker (G i)) l (𝓝 (ker G')) :=
    tendsto_matrix.mpr fun p q => tendsto_matrix.mp (ht p.1 q.1) _ _
  have hc := isClosed_posSemidef (n := S × A × A)
  exact hc.mem_of_tendsto ht' (Eventually.of_forall h)

lemma exp_hasSum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) (exp M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M

lemma exp_cont {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous

/-- The exponential preserves reflection positivity. -/
lemma rp_exp {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) :
    RP fun s t => NormedSpace.exp (G s t) := by
  refine RP.of_tendsto (l := atTop)
    (G := fun (I : ℕ) s t => ∑ k ∈ range I, ((k.factorial : ℂ)⁻¹) • G s t ^ k) (fun I => ?_)
    fun s t => (exp_hasSum (G s t)).tendsto_sum_nat
  refine RP.sum _ fun k _ => ?_
  have := (h.pow k).smul (c := ((k.factorial : ℝ)⁻¹)) (by positivity)
  simpa using this

lemma exp_smul_one_add {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ) :
    exp (c • (1 : Matrix n n ℂ) + M) = Complex.exp c • exp M := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left c)]
  have : exp (c • (1 : Matrix n n ℂ)) = Complex.exp c • 1 := by
    rw [← diagonal_one, ← diagonal_smul, Matrix.exp_diagonal, ← diagonal_smul]
    congr 1
    funext i
    simp [Complex.exp_eq_exp_ℂ]
  rw [this, smul_mul_assoc, one_mul]

/-- `B_s ⊗ 1 + 1 ⊗ conj B_t`. -/
def tsum2 (B : S → Matrix A A ℂ) (s t : S) : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => B s p.1 q.1 * (if p.2 = q.2 then 1 else 0)
    + (if p.1 = q.1 then 1 else 0) * conj (B t p.2 q.2)

/-- **Main lemma of the cone.** If `R` is reflection positive, so is
`exp (B_s ⊗ 1 + 1 ⊗ conj B_t + R_st)`. No Trotter formula is needed: for `c > 0`,
`c (1 + B_s/c) ⊗ conj (1 + B_t/c) = c + B_s ⊗ 1 + 1 ⊗ conj B_t + (1/c) B_s ⊗ conj B_t`. -/
theorem RP.exp_gen (B : S → Matrix A A ℂ) {R : S → S → Matrix (A × A) (A × A) ℂ} (hR : RP R) :
    RP fun s t => NormedSpace.exp (tsum2 B s t + R s t) := by
  have key : ∀ c : ℝ, 0 < c →
      RP fun s t => NormedSpace.exp (tsum2 B s t + R s t + ((c⁻¹ : ℝ) : ℂ) • tens B s t) := by
    intro c hc
    have h1 : RP fun s t => ((c : ℝ) : ℂ) • tens (fun s => 1 + ((c⁻¹ : ℝ) : ℂ) • B s) s t :=
      (rp_tens _).smul hc.le
    have h2 := (rp_exp (h1.add hR)).smul (Real.exp_pos (-c)).le
    convert h2 using 3 with s t
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have e : ((c : ℝ) : ℂ) • tens (fun s => 1 + ((c⁻¹ : ℝ) : ℂ) • B s) s t + R s t
        = (c : ℂ) • (1 : Matrix (A × A) (A × A) ℂ)
          + (tsum2 B s t + R s t + ((c⁻¹ : ℝ) : ℂ) • tens B s t) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [tens, tsum2, Matrix.add_apply, Matrix.smul_apply, of_apply, one_apply,
        smul_eq_mul, Prod.mk.injEq, map_add, map_mul, Complex.conj_ofReal]
      push_cast
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2] <;> field_simp <;> ring
    rw [e, exp_smul_one_add, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    simp
  refine RP.of_tendsto (l := atTop) (G := fun (m : ℕ) s t =>
    NormedSpace.exp (tsum2 B s t + R s t + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) • tens B s t))
    (fun m => key _ (by positivity)) fun s t => ?_
  refine (exp_cont.tendsto _).comp ?_
  have h0 : Tendsto (fun m : ℕ => ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at this
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  have h1 := (h0.smul_const (tens B s t)).const_add (tsum2 B s t + R s t)
  simpa using h1

/-- The matrix of traces of a reflection-positive family. -/
def traceMat (G : S → S → Matrix (A × A) (A × A) ℂ) : Matrix S S ℂ :=
  Matrix.of fun s t => (G s t).trace

lemma RP.traceMat {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) :
    (traceMat G).PosSemidef := by
  set V : Matrix S (S × A) ℂ := Matrix.of fun q p => if q = p.1 then (1 : ℂ) else 0 with hV
  have h1 := h.submatrix (fun p : S × A => (p.1, p.2, p.2))
  have h4 := h1.mul_mul_conjTranspose_same V
  have e : ∀ x q, Vᴴ x q = if q = x.1 then (1 : ℂ) else 0 := by
    intro x q
    rw [conjTranspose_apply, hV, of_apply]
    split_ifs <;> simp
  have e2 : IsingRing.traceMat G = V * ((ker G).submatrix
      (fun p : S × A => (p.1, p.2, p.2)) (fun p : S × A => (p.1, p.2, p.2))) * Vᴴ := by
    ext p q
    rw [Matrix.mul_apply]
    simp_rw [e, mul_comm _ (ite _ _ _)]
    rw [sum_fiber]
    simp_rw [Matrix.mul_apply, hV, of_apply]
    simp_rw [sum_fiber]
    simp only [IsingRing.traceMat, ker, of_apply, submatrix_apply, Matrix.trace, diag_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [e2]
  exact h4

lemma RP.trace_nonneg {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) (s : S) :
    0 ≤ (G s s).trace := h.traceMat.diag_nonneg (i := s)

/-- Cauchy-Schwarz for the traces of a reflection-positive family. -/
theorem RP.trace_sq_le {G : S → S → Matrix (A × A) (A × A) ℂ} (h : RP G) (s t : S) :
    ‖(G s t).trace‖ ^ 2 ≤ ‖(G s s).trace‖ * ‖(G t t).trace‖ := by
  have h1 := (h.traceMat.submatrix ![s, t]).det_nonneg
  rw [Matrix.det_fin_two] at h1
  simp only [submatrix_apply, IsingRing.traceMat, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  have h2 : (G t s).trace = conj ((G s t).trace) := by
    have := congrFun (congrFun h.traceMat.isHermitian t) s
    simpa [IsingRing.traceMat, conjTranspose_apply] using this.symm
  have hs := h.trace_nonneg s
  have ht := h.trace_nonneg t
  rw [h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.norm_of_nonneg' hs,
    ← Complex.norm_of_nonneg' ht] at h1
  have : (0 : ℝ) ≤ ‖(G s s).trace‖ * ‖(G t t).trace‖ - ‖(G s t).trace‖ ^ 2 := by
    exact_mod_cast h1
  linarith

end Cone

end IsingRing

end RCone

/-! ## Part 2: Cuts of an even ring and the chessboard estimate -/

section RChess

open Finset
open scoped Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

section Cuts

variable {L m : ℕ} [NeZero L]

/-- Site `c + i`. -/
def site (c : Fin L) (i : Fin (m + 1)) : Fin L := c + ((i : ℕ) : Fin L)

/-- Site `c - 1 - i`, the mirror image of `c + i` for the cut between `c - 1` and `c`. -/
def mir (c : Fin L) (i : Fin (m + 1)) : Fin L := c - 1 - ((i : ℕ) : Fin L)

lemma cast_L (hL : L = 2 * (m + 1)) : ((2 * (m + 1) : ℕ) : Fin L) = 0 := by
  subst hL
  exact Fin.natCast_self _

lemma natCast_inj {a b : ℕ} (ha : a < L) (hb : b < L) (h : (a : Fin L) = (b : Fin L)) : a = b := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The two halves of the ring. -/
noncomputable def cut (hL : L = 2 * (m + 1)) (c : Fin L) : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin L :=
  Equiv.ofBijective (Sum.elim (site c) (mir c)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hL]; ring⟩
    have key : ∀ i k : Fin (m + 1), site c i ≠ mir c k := by
      intro i k h
      have h1 : ((i.val + k.val + 1 : ℕ) : Fin L) = ((0 : ℕ) : Fin L) := by
        unfold site mir at h
        push_cast
        linear_combination h
      have := natCast_inj (by omega) (by omega) h1
      omega
    rintro (i | i) (k | k) h
    · have h1 : ((i.val : ℕ) : Fin L) = ((k.val : ℕ) : Fin L) := by
        simp only [Sum.elim_inl, site] at h
        linear_combination h
      exact congrArg _ (Fin.ext (natCast_inj (by omega) (by omega) h1))
    · exact absurd h (key i k)
    · exact absurd h.symm (key k i)
    · have h1 : ((i.val : ℕ) : Fin L) = ((k.val : ℕ) : Fin L) := by
        simp only [Sum.elim_inr, mir] at h
        linear_combination -h
      exact congrArg _ (Fin.ext (natCast_inj (by omega) (by omega) h1)))

@[simp] lemma cut_inl (hL : L = 2 * (m + 1)) (c : Fin L) (i : Fin (m + 1)) :
    cut hL c (Sum.inl i) = site c i := rfl

@[simp] lemma cut_inr (hL : L = 2 * (m + 1)) (c : Fin L) (i : Fin (m + 1)) :
    cut hL c (Sum.inr i) = mir c i := rfl

@[simp] lemma cut_symm_site (hL : L = 2 * (m + 1)) (c : Fin L) (i : Fin (m + 1)) :
    (cut hL c).symm (site c i) = Sum.inl i := by
  rw [← cut_inl hL c i, Equiv.symm_apply_apply]

@[simp] lemma cut_symm_mir (hL : L = 2 * (m + 1)) (c : Fin L) (i : Fin (m + 1)) :
    (cut hL c).symm (mir c i) = Sum.inr i := by
  rw [← cut_inr hL c i, Equiv.symm_apply_apply]

lemma sum_cut {R : Type*} [AddCommMonoid R] (hL : L = 2 * (m + 1)) (c : Fin L) (g : Fin L → R) :
    ∑ j, g j = ∑ i, g (site (m := m) c i) + ∑ i, g (mir (m := m) c i) := by
  rw [← Equiv.sum_comp (cut hL c), Fintype.sum_sum_type]
  rfl

lemma site_succ (c : Fin L) (i : Fin m) :
    site c i.castSucc + 1 = site (m := m) c i.succ := by
  simp only [site, Fin.val_castSucc, Fin.val_succ]; push_cast; ring

lemma mir_succ (c : Fin L) (i : Fin m) :
    mir c i.succ + 1 = mir (m := m) c i.castSucc := by
  simp only [mir, Fin.val_castSucc, Fin.val_succ]; push_cast; ring

lemma mir_zero (c : Fin L) : mir (m := m) c 0 + 1 = site (m := m) c 0 := by
  simp [mir, site]

lemma site_last (hL : L = 2 * (m + 1)) (c : Fin L) :
    site c (Fin.last m) + 1 = mir (m := m) c (Fin.last m) := by
  have h := cast_L hL
  simp only [mir, site, Fin.val_last]
  push_cast at h
  linear_combination h

/-- The bonds of the ring, split by a cut: inside each half, and the two that are cut. -/
lemma sum_bonds {R : Type*} [AddCommMonoid R] (hL : L = 2 * (m + 1)) (c : Fin L)
    (b : Fin L → Fin L → R) :
    ∑ j, b j (j + 1) = (∑ i : Fin m, b (site c i.castSucc) (site (m := m) c i.succ)
        + b (site c (Fin.last m)) (mir (m := m) c (Fin.last m)))
      + (b (mir (m := m) c 0) (site (m := m) c 0)
        + ∑ i : Fin m, b (mir c i.succ) (mir (m := m) c i.castSucc)) := by
  rw [sum_cut hL c, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := m)
    (f := fun i => b (mir c i) (mir c i + 1))]
  simp_rw [site_succ, mir_succ, mir_zero, site_last hL]

/-- Copy the left half onto the right one. -/
noncomputable def dblL {β : Type*} (hL : L = 2 * (m + 1)) (c : Fin L) (σ : Fin L → β) :
    Fin L → β := fun j => Sum.elim (fun i => σ (site c i)) (fun i => σ (site c i)) ((cut hL c).symm j)

/-- Copy the right half onto the left one. -/
noncomputable def dblR {β : Type*} (hL : L = 2 * (m + 1)) (c : Fin L) (σ : Fin L → β) :
    Fin L → β := fun j => Sum.elim (fun i => σ (mir c i)) (fun i => σ (mir c i)) ((cut hL c).symm j)

section dbl
variable {β : Type*} (hL : L = 2 * (m + 1)) (c : Fin L) (σ : Fin L → β) (i : Fin (m + 1))

@[simp] lemma dblL_site : dblL hL c σ (site c i) = σ (site c i) := by
  unfold dblL; rw [← cut_inl hL c i, Equiv.symm_apply_apply]; rfl
@[simp] lemma dblL_mir : dblL hL c σ (mir c i) = σ (site c i) := by
  unfold dblL; rw [← cut_inr hL c i, Equiv.symm_apply_apply]; rfl
@[simp] lemma dblR_site : dblR hL c σ (site c i) = σ (mir c i) := by
  unfold dblR; rw [← cut_inl hL c i, Equiv.symm_apply_apply]; rfl
@[simp] lemma dblR_mir : dblR hL c σ (mir c i) = σ (mir c i) := by
  unfold dblR; rw [← cut_inr hL c i, Equiv.symm_apply_apply]; rfl
end dbl

/-- Number of walls. -/
def walls (σ : Fin L → Bool) : ℕ := ∑ j, if σ j = σ (j + 1) then 0 else 1

lemma walls_dbl (hL : L = 2 * (m + 1)) (c : Fin L) (σ : Fin L → Bool)
    (hw : σ (c - 1) ≠ σ c) : walls (dblL hL c σ) + walls (dblR hL c σ) + 2 ≤ 2 * walls σ := by
  unfold walls
  rw [sum_bonds hL c (fun a b => if dblL hL c σ a = dblL hL c σ b then 0 else 1),
    sum_bonds hL c (fun a b => if dblR hL c σ a = dblR hL c σ b then 0 else 1),
    sum_bonds hL c (fun a b => if σ a = σ b then 0 else 1)]
  simp only [dblL_site, dblL_mir, dblR_site, dblR_mir, if_true]
  have h0 : (if σ (mir (m := m) c 0) = σ (site (m := m) c 0) then 0 else 1) = 1 := by
    rw [if_neg]
    simpa [mir, site] using hw
  have e1 : ∀ i : Fin m, (if σ (site (m := m) c i.succ) = σ (site c i.castSucc) then 0 else 1)
      = if σ (site c i.castSucc) = σ (site (m := m) c i.succ) then 0 else 1 := fun i => by
    simp only [eq_comm]
  have e2 : ∀ i : Fin m, (if σ (mir c i.castSucc) = σ (mir (m := m) c i.succ) then 0 else 1)
      = if σ (mir (m := m) c i.succ) = σ (mir c i.castSucc) then 0 else 1 := fun i => by
    simp only [eq_comm]
  simp_rw [e1, e2, h0]
  omega

lemma const_of_no_walls (σ : Fin L → Bool) (h : ∀ j, σ (j - 1) = σ j) : ∀ j, σ j = σ 0 := by
  have h1 : ∀ k : ℕ, σ ((k : ℕ) : Fin L) = σ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h ((k + 1 : ℕ) : Fin L)
      rw [← this, ← ih]
      congr 1
      push_cast; ring
  intro j
  have := h1 j.val
  rwa [Fin.cast_val_eq_self] at this

/-- **Chessboard estimate**, two colours: if `F σ ^ 2 ≤ F (left doubled) * F (right doubled)`
for every cut, then `F` is at most its value on a constant configuration. -/
theorem chessboard (hL : L = 2 * (m + 1)) (F : (Fin L → Bool) → ℝ) (h0 : ∀ σ, 0 ≤ F σ)
    (h : ∀ c σ, F σ ^ 2 ≤ F (dblL hL c σ) * F (dblR hL c σ)) (σ : Fin L → Bool) :
    ∃ b : Bool, F σ ≤ F fun _ => b := by
  classical
  obtain ⟨σ₀, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin L → Bool)) F ⟨σ, mem_univ _⟩
  have hne : (univ.filter fun τ => F τ = F σ₀).Nonempty := ⟨σ₀, by simp⟩
  obtain ⟨τ, hτ, hmin⟩ := Finset.exists_min_image _ walls hne
  simp only [mem_filter, mem_univ, true_and] at hτ hmin
  have hστ : F σ ≤ F τ := hτ ▸ hmax σ (mem_univ _)
  rcases (h0 τ).eq_or_lt with hz | hpos
  · exact ⟨true, hστ.trans (hz ▸ h0 _)⟩
  by_cases hw : ∀ j, τ (j - 1) = τ j
  · refine ⟨τ 0, hστ.trans (le_of_eq ?_)⟩
    congr 1
    funext j
    exact const_of_no_walls τ hw j
  exfalso
  push Not at hw
  obtain ⟨c, hc⟩ := hw
  have hl : F (dblL hL c τ) ≤ F τ := hτ ▸ hmax _ (mem_univ _)
  have hr : F (dblR hL c τ) ≤ F τ := hτ ▸ hmax _ (mem_univ _)
  have hh := h c τ
  have el : F (dblL hL c τ) = F τ := by
    refine le_antisymm hl ?_
    by_contra hlt
    push Not at hlt
    nlinarith [h0 (dblL hL c τ), h0 (dblR hL c τ)]
  have er : F (dblR hL c τ) = F τ := by
    refine le_antisymm hr ?_
    by_contra hlt
    push Not at hlt
    nlinarith [h0 (dblL hL c τ), h0 (dblR hL c τ)]
  have w1 := hmin _ (el.trans hτ)
  have w2 := hmin _ (er.trans hτ)
  have w3 := walls_dbl hL c τ hc
  omega

end Cuts

end IsingRing

end RChess

/-! ## Part 3: Entrywise bounds for exponentials of matrices with nonnegative off-diagonal part -/

section REntry

open Finset Matrix ComplexConjugate Filter Topology
open NormedSpace (exp)

set_option linter.unusedSectionVars false

namespace IsingRing

section Entry

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma expR_hasSum (M : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • M ^ k) (exp M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M

lemma expR_hasSum_apply (M : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (M ^ k) i j) (exp M i j) := by
  have h := (expR_hasSum M).map (Matrix.entryAddMonoidHom ℝ i j)
    (continuous_id.matrix_elem i j)
  exact h

lemma expC_hasSum_apply (M : Matrix n n ℂ) (i j : n) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (M ^ k) i j) (exp M i j) := by
  have h := (exp_hasSum M).map (Matrix.entryAddMonoidHom ℂ i j)
    (continuous_id.matrix_elem i j)
  exact h

lemma pow_nonneg_entry {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : n) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hB l j)

lemma pow_entry_le {A : Matrix n n ℂ} {B : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j)
    (k : ℕ) (i j : n) : ‖(A ^ k) i j‖ ≤ (B ^ k) i j := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j => (norm_nonneg _).trans (h i j)
  induction k generalizing i j with
  | zero => rw [pow_zero, pow_zero, one_apply, one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (ih i l) (h l j) (norm_nonneg _) (pow_nonneg_entry hB k i l)

lemma pow_diff_entry_le {A : Matrix n n ℂ} {B C : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j) (k : ℕ) (i j : n) :
    ‖((A + C.map (algebraMap ℝ ℂ)) ^ k - A ^ k) i j‖ ≤ ((B + C) ^ k - B ^ k) i j := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j => (norm_nonneg _).trans (h i j)
  have hAC : ∀ i j, ‖(A + C.map (algebraMap ℝ ℂ)) i j‖ ≤ (B + C) i j := by
    intro i j
    rw [Matrix.add_apply, Matrix.add_apply, map_apply]
    refine (norm_add_le _ _).trans (add_le_add (h i j) ?_)
    simp [abs_of_nonneg (hC i j)]
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have e1 : (A + C.map (algebraMap ℝ ℂ)) ^ (k + 1) - A ^ (k + 1)
        = ((A + C.map (algebraMap ℝ ℂ)) ^ k - A ^ k) * (A + C.map (algebraMap ℝ ℂ))
          + A ^ k * C.map (algebraMap ℝ ℂ) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have e2 : (B + C) ^ (k + 1) - B ^ (k + 1)
        = ((B + C) ^ k - B ^ k) * (B + C) + B ^ k * C := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e1, e2, Matrix.add_apply, Matrix.add_apply, mul_apply, mul_apply, mul_apply, mul_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ih i l) (hAC l j) (norm_nonneg _) ((norm_nonneg _).trans (ih i l))
    · refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      refine mul_le_mul (pow_entry_le h k i l) ?_ (norm_nonneg _) (pow_nonneg_entry hB k i l)
      simp [abs_of_nonneg (hC l j)]

lemma exp_entry_le {A : Matrix n n ℂ} {B : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j)
    (i j : n) : ‖exp A i j‖ ≤ exp B i j := by
  have h1 := expC_hasSum_apply A i j
  have h2 := expR_hasSum_apply B i j
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 fun k => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (pow_entry_le h k i j) (by positivity) |>.trans' ?_
  simp

lemma exp_diff_entry_le {A : Matrix n n ℂ} {B C : Matrix n n ℝ} (h : ∀ i j, ‖A i j‖ ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j) (i j : n) :
    ‖(exp (A + C.map (algebraMap ℝ ℂ)) - exp A) i j‖ ≤ (exp (B + C) - exp B) i j := by
  have h1 := (expC_hasSum_apply (A + C.map (algebraMap ℝ ℂ)) i j).sub (expC_hasSum_apply A i j)
  have h2 := (expR_hasSum_apply (B + C) i j).sub (expR_hasSum_apply B i j)
  rw [Matrix.sub_apply, Matrix.sub_apply, ← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 fun k => ?_
  have := pow_diff_entry_le h hC k i j
  rw [Matrix.sub_apply, Matrix.sub_apply] at this
  rw [← mul_sub, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left this (by positivity) |>.trans' ?_
  simp

lemma expR_nonneg_entry {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (i j : n) :
    0 ≤ exp B i j :=
  (expR_hasSum_apply B i j).nonneg fun k => mul_nonneg (by positivity) (pow_nonneg_entry hB k i j)

lemma exp_map_real (M : Matrix n n ℝ) :
    exp (M.map (algebraMap ℝ ℂ)) = (exp M).map (algebraMap ℝ ℂ) := by
  ext i j
  have h1 := expC_hasSum_apply (M.map (algebraMap ℝ ℂ)) i j
  have h2 := (expR_hasSum_apply M i j).map (algebraMap ℝ ℂ) Complex.continuous_ofReal
  have hp : ∀ k, (M.map (algebraMap ℝ ℂ)) ^ k = (M ^ k).map (algebraMap ℝ ℂ) := fun k =>
    (map_pow (algebraMap ℝ ℂ).mapMatrix M k).symm
  refine h1.unique ?_
  convert h2 using 1
  · funext k
    simp only [hp, Function.comp_apply, map_apply, map_mul, map_inv₀, map_natCast]
  · rfl

lemma exp_smul_one_addR (c : ℝ) (M : Matrix n n ℝ) :
    exp (c • (1 : Matrix n n ℝ) + M) = Real.exp c • exp M := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left c)]
  have : exp (c • (1 : Matrix n n ℝ)) = Real.exp c • 1 := by
    rw [← diagonal_one, ← diagonal_smul, Matrix.exp_diagonal, ← diagonal_smul]
    congr 1
    funext i
    simp [Real.exp_eq_exp_ℝ]
  rw [this, smul_mul_assoc, one_mul]

/-- A large shift makes a diagonal `d + i e` as good as real. -/
lemma shift_bound (d e : n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ i, 0 ≤ c + d i ∧
      ‖(c : ℂ) + ((d i : ℂ) + (e i : ℂ) * Complex.I)‖ ≤ c + d i + ε := by
  refine ⟨∑ i, (|d i| + e i ^ 2 / (2 * ε)), fun i => ?_⟩
  set c := ∑ i, (|d i| + e i ^ 2 / (2 * ε)) with hc
  have h1 : |d i| + e i ^ 2 / (2 * ε) ≤ c :=
    single_le_sum (f := fun i => |d i| + e i ^ 2 / (2 * ε)) (fun j _ => by positivity) (mem_univ i)
  have h2 : e i ^ 2 / (2 * ε) ≤ c + d i := by linarith [neg_abs_le (d i)]
  have h3 : 0 ≤ e i ^ 2 / (2 * ε) := by positivity
  refine ⟨h3.trans h2, ?_⟩
  have h4 : e i ^ 2 ≤ 2 * ε * (c + d i) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  have : (c : ℂ) + ((d i : ℂ) + (e i : ℂ) * Complex.I) = ((c + d i : ℝ) : ℂ) + (e i : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith

lemma le_of_exp_eps {x y : ℝ} (h : ∀ ε > 0, x ≤ Real.exp ε * y) : x ≤ y := by
  have h1 : Tendsto (fun ε : ℝ => Real.exp ε * y) (𝓝[>] 0) (𝓝 (Real.exp 0 * y)) :=
    ((Real.continuous_exp.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Real.exp_zero, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall h)

section Shifted
variable {P C : Matrix n n ℝ} (d e : n → ℝ)

lemma shifted_entry (hP : ∀ i j, 0 ≤ P i j) {ε c : ℝ}
    (hc : ∀ i, 0 ≤ c + d i ∧ ‖(c : ℂ) + ((d i : ℂ) + (e i : ℂ) * Complex.I)‖ ≤ c + d i + ε)
    (i j : n) :
    ‖((c : ℂ) • (1 : Matrix n n ℂ) + (P.map (algebraMap ℝ ℂ)
        + diagonal fun i => (d i : ℂ) + (e i : ℂ) * Complex.I)) i j‖
      ≤ ((c + ε) • (1 : Matrix n n ℝ) + (P + diagonal d)) i j := by
  by_cases h : i = j
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, map_apply, diagonal_apply_eq,
      smul_eq_mul, mul_one]
    have h1 : (c : ℂ) + (algebraMap ℝ ℂ (P i i) + ((d i : ℂ) + (e i : ℂ) * Complex.I))
        = algebraMap ℝ ℂ (P i i) + ((c : ℂ) + ((d i : ℂ) + (e i : ℂ) * Complex.I)) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have : ‖algebraMap ℝ ℂ (P i i)‖ = P i i := by simp [abs_of_nonneg (hP i i)]
    rw [this]
    linarith [(hc i).2]
  · simp [h, abs_of_nonneg (hP i j)]

/-- Phases on the diagonal only decrease the entries of the exponential. -/
theorem exp_phase_entry_le (hP : ∀ i j, 0 ≤ P i j) (i j : n) :
    ‖exp (P.map (algebraMap ℝ ℂ) + diagonal fun i => (d i : ℂ) + (e i : ℂ) * Complex.I) i j‖
      ≤ exp (P + diagonal d) i j := by
  refine le_of_exp_eps fun ε hε => ?_
  obtain ⟨c, hc⟩ := shift_bound d e hε
  have h1 := exp_entry_le (shifted_entry d e hP hc) i j
  rw [exp_smul_one_add, exp_smul_one_addR, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, Real.exp_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos c)

/-- The same for the effect of adding a matrix `C` with nonnegative entries. -/
theorem exp_phase_diff_le (hP : ∀ i j, 0 ≤ P i j) (hC : ∀ i j, 0 ≤ C i j) (i j : n) :
    ‖(exp (P.map (algebraMap ℝ ℂ) + (diagonal fun i => (d i : ℂ) + (e i : ℂ) * Complex.I)
          + C.map (algebraMap ℝ ℂ))
        - exp (P.map (algebraMap ℝ ℂ) + diagonal fun i => (d i : ℂ) + (e i : ℂ) * Complex.I)) i j‖
      ≤ (exp (P + diagonal d + C) - exp (P + diagonal d)) i j := by
  refine le_of_exp_eps fun ε hε => ?_
  obtain ⟨c, hc⟩ := shift_bound d e hε
  have h1 := exp_diff_entry_le (shifted_entry d e hP hc) hC i j
  rw [add_assoc ((c : ℂ) • (1 : Matrix n n ℂ)), add_assoc ((c + ε) • (1 : Matrix n n ℝ)), exp_smul_one_add, exp_smul_one_add, exp_smul_one_addR,
    exp_smul_one_addR, ← smul_sub, ← smul_sub, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, Real.exp_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos c)

end Shifted

/-! ### The trace bound -/

section Trace
variable {A C K : Matrix n n ℝ}

/-- `∑_{i<k} Q^i C Q^(k-1-i)`. -/
def tele (Q C : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k + 1 => tele Q C k * Q + Q ^ k * C

lemma pow_sub_le_tele (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (k : ℕ) (i j : n) :
    0 ≤ ((A + C) ^ k - A ^ k) i j ∧ ((A + C) ^ k - A ^ k) i j ≤ tele (A + C) C k i j := by
  have hQ : ∀ i j, 0 ≤ (A + C) i j := fun i j => add_nonneg (hA i j) (hC i j)
  induction k generalizing i j with
  | zero => simp [tele]
  | succ k ih =>
    have e : (A + C) ^ (k + 1) - A ^ (k + 1) = ((A + C) ^ k - A ^ k) * A + (A + C) ^ k * C := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e, tele, Matrix.add_apply, Matrix.add_apply]
    constructor
    · refine add_nonneg ?_ ?_
      · rw [mul_apply]; exact sum_nonneg fun l _ => mul_nonneg (ih i l).1 (hA l j)
      · rw [mul_apply]; exact sum_nonneg fun l _ => mul_nonneg (pow_nonneg_entry hQ k i l) (hC l j)
    · refine add_le_add ?_ le_rfl
      rw [mul_apply, mul_apply]
      refine sum_le_sum fun l _ => mul_le_mul (ih i l).2 ?_ (hA l j) ((ih i l).1.trans (ih i l).2)
      rw [Matrix.add_apply]; linarith [hC l j]

lemma trace_tele (Q C : Matrix n n ℝ) (k : ℕ) (X : Matrix n n ℝ) (hX : Q * X = X * Q) :
    (tele Q C (k + 1) * X).trace = (k + 1 : ℕ) * (C * (Q ^ k * X)).trace := by
  induction k generalizing X with
  | zero => simp [tele]
  | succ k ih =>
    have hQX : Q * (Q * X) = Q * X * Q := by rw [hX, ← mul_assoc, hX, mul_assoc]
    have hc : Q ^ (k + 1) * X = X * Q ^ (k + 1) :=
      (Commute.pow_left (show Commute Q X from hX) (k + 1)).eq
    rw [tele, add_mul, trace_add, mul_assoc, ih (Q * X) hQX, mul_assoc (Q ^ (k + 1)),
      trace_mul_comm (Q ^ (k + 1)), mul_assoc, ← hc, ← mul_assoc (Q ^ k), ← pow_succ]
    push_cast; ring

lemma hasSum_trace (M K : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (M ^ k * K).trace) (exp M * K).trace := by
  have h := (expR_hasSum M).map ((Matrix.traceAddMonoidHom n ℝ).comp (AddMonoidHom.mulRight K))
    (by
      show Continuous fun x : Matrix n n ℝ => (x * K).trace
      fun_prop)
  convert h using 1
  · funext k
    simp [trace_smul]
  · rfl

lemma hasSum_trace' (M C K : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (C * (M ^ k * K)).trace)
      (C * (exp M * K)).trace := by
  have h := (expR_hasSum M).map ((Matrix.traceAddMonoidHom n ℝ).comp
      ((AddMonoidHom.mulLeft C).comp (AddMonoidHom.mulRight K)))
    (by
      show Continuous fun x : Matrix n n ℝ => (C * (x * K)).trace
      fun_prop)
  convert h using 1
  · funext k
    simp [trace_smul]
  · rfl

lemma trace_mono {X Y K : Matrix n n ℝ} (h : ∀ i j, X i j ≤ Y i j) (hK : ∀ i j, 0 ≤ K i j) :
    (X * K).trace ≤ (Y * K).trace := by
  simp only [Matrix.trace, diag_apply, mul_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (hK j i)

theorem trace_exp_sub_le (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (hK : ∀ i j, 0 ≤ K i j)
    (hcomm : (A + C) * K = K * (A + C)) :
    ((exp (A + C) - exp A) * K).trace ≤ (C * (exp (A + C) * K)).trace := by
  have h1 := (hasSum_trace (A + C) K).sub (hasSum_trace A K)
  have h1' := (hasSum_nat_add_iff' 1).mpr h1
  simp only [range_one, sum_singleton, pow_zero, sub_self, sub_zero] at h1'
  rw [sub_mul, trace_sub]
  refine hasSum_le (fun k => ?_) h1' (hasSum_trace' (A + C) C K)
  rw [← mul_sub, ← trace_sub, ← sub_mul]
  have h3 := trace_mono (fun i j => (pow_sub_le_tele hA hC (k + 1) i j).2) hK
  rw [trace_tele _ _ _ _ hcomm] at h3
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **Trace bound.** Removing `C` from the exponent costs at most the first-order term, as long
as `K` commutes with the full exponent. -/
theorem trace_exp_diag_sub_le {P C K : Matrix n n ℝ} (d : n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hC : ∀ i j, 0 ≤ C i j) (hK : ∀ i j, 0 ≤ K i j)
    (hcomm : (P + diagonal d + C) * K = K * (P + diagonal d + C)) :
    ((exp (P + diagonal d + C) - exp (P + diagonal d)) * K).trace
      ≤ (C * (exp (P + diagonal d + C) * K)).trace := by
  set c : ℝ := ∑ i, |d i| with hc
  have hcd : ∀ i, 0 ≤ c + d i := fun i => by
    have : |d i| ≤ c := single_le_sum (f := fun i => |d i|) (fun j _ => abs_nonneg _) (mem_univ i)
    linarith [neg_abs_le (d i)]
  have hA : ∀ i j, 0 ≤ (c • (1 : Matrix n n ℝ) + (P + diagonal d)) i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, smul_eq_mul]
      linarith [hP i i, hcd i]
    · simpa [h] using hP i j
  have h := trace_exp_sub_le hA hC hK (by
    rw [add_assoc, add_mul, mul_add, hcomm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  rw [add_assoc (c • (1 : Matrix n n ℝ)), exp_smul_one_addR, exp_smul_one_addR, ← smul_sub,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos c)

end Trace

end Entry

end IsingRing

end REntry

/-! ## Part 4: The ring Hamiltonian in the `X` basis is reflection positive

In the `X` basis `X_j` is diagonal and `Z_j` flips spin `j`. `gen h η` is minus the
Hamiltonian with a real field `h` inside the interaction and an imaginary field `η`. -/

section RGen

open Finset Matrix ComplexConjugate
open NormedSpace (exp)
open scoped ComplexOrder Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

section Spins
variable {ι : Type*} [DecidableEq ι]

/-- Value of `X_i`. -/
def zv (σ : ι → Bool) (i : ι) : ℝ := if σ i then -1 else 1

/-- Flip spin `i`. -/
def fl (i : ι) (σ : ι → Bool) : ι → Bool := Function.update σ i (!σ i)

/-- Matrix of the product of the flips at `p` and `q`. -/
def fl2 [Fintype ι] (p q : ι) : Matrix (ι → Bool) (ι → Bool) ℝ :=
  Matrix.of fun σ τ => if τ = fl p (fl q σ) then 1 else 0

lemma zv_not (σ : ι → Bool) (i : ι) : zv (fun j => !σ j) i = -zv σ i := by
  unfold zv; cases h : σ i <;> simp [h]
end Spins

section Gen

variable {L m : ℕ} [NeZero L]

/-- `∑_j Z_j Z_{j+1}`. -/
def bonds : Matrix (Fin L → Bool) (Fin L → Bool) ℝ := ∑ j, fl2 j (j + 1)

/-- `λ ∑_{i,k} φ(i-k) (X_i + h_i)(X_k + h_k)`, diagonal terms included. -/
def pot (lam : ℝ) (φ h : Fin L → ℝ) (σ : Fin L → Bool) : ℝ :=
  lam * ∑ i, ∑ k, φ (i - k) * (zv σ i + h i) * (zv σ k + h k)

/-- Minus the Hamiltonian, with a field `h` and an imaginary field `η`. -/
noncomputable def gen (lam : ℝ) (φ h η : Fin L → ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (bonds (L := L)).map (algebraMap ℝ ℂ)
    + diagonal fun σ => -(pot lam φ h σ : ℂ) - Complex.I * ∑ j, (η j : ℂ) * zv σ j

/-- `exp (i ∑ θ_j X_j)`. -/
noncomputable def phase (θ : Fin L → ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  diagonal fun σ => Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * zv σ j)

/-- Glue two functions on the halves. -/
noncomputable def glue (hL : L = 2 * (m + 1)) (c : Fin L) (a b : Fin (m + 1) → ℝ) : Fin L → ℝ :=
  fun j => Sum.elim a b ((cut hL c).symm j)

section
variable (hL : L = 2 * (m + 1)) (c : Fin L) (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1))
@[simp] lemma glue_site : glue hL c a b (site c i) = a i := by
  unfold glue; rw [← cut_inl hL c i, Equiv.symm_apply_apply]; rfl
@[simp] lemma glue_mir : glue hL c a b (mir c i) = b i := by
  unfold glue; rw [← cut_inr hL c i, Equiv.symm_apply_apply]; rfl
end

/-- Pairs of half configurations; the right half is flipped. -/
noncomputable def cfg (hL : L = 2 * (m + 1)) (c : Fin L) :
    (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) ≃ (Fin L → Bool) where
  toFun p := fun j => Sum.elim p.1 (fun i => !p.2 i) ((cut hL c).symm j)
  invFun σ := (fun i => σ (site c i), fun i => !σ (mir c i))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv σ := by
    funext j
    obtain ⟨x, rfl⟩ := (cut hL c).surjective j
    rcases x with i | i <;> simp

section
variable (hL : L = 2 * (m + 1)) (c : Fin L) (a b : Fin (m + 1) → Bool) (i : Fin (m + 1))

@[simp] lemma cfg_site : cfg hL c (a, b) (site c i) = a i := by
  simp [cfg]
@[simp] lemma cfg_mir : cfg hL c (a, b) (mir c i) = !b i := by
  simp [cfg]

@[simp] lemma zv_cfg_site : zv (cfg hL c (a, b)) (site c i) = zv a i := by
  unfold zv; rw [cfg_site]
@[simp] lemma zv_cfg_mir : zv (cfg hL c (a, b)) (mir c i) = -zv b i := by
  unfold zv; rw [cfg_mir]; cases b i <;> simp

lemma cfg_fl_left : fl (site c i) (cfg hL c (a, b)) = cfg hL c (fl i a, b) := by
  funext j
  obtain ⟨x, rfl⟩ := (cut hL c).surjective j
  rcases x with k | k
  · by_cases h : k = i
    · subst h; simp [fl]
    · have : site c k ≠ site c i := fun h' => h (by
        have := (cut hL c).injective (a₁ := Sum.inl k) (a₂ := Sum.inl i) h'
        exact Sum.inl.inj this)
      simp [fl, Function.update_of_ne, h, this]
  · have : mir c k ≠ site c i := fun h' => by
      have := (cut hL c).injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) h'
      exact absurd this (by simp)
    simp [fl, Function.update_of_ne, this]

lemma cfg_fl_right : fl (mir c i) (cfg hL c (a, b)) = cfg hL c (a, fl i b) := by
  funext j
  obtain ⟨x, rfl⟩ := (cut hL c).surjective j
  rcases x with k | k
  · have : site c k ≠ mir c i := fun h' => by
      have := (cut hL c).injective (a₁ := Sum.inl k) (a₂ := Sum.inr i) h'
      exact absurd this (by simp)
    simp [fl, Function.update_of_ne, this]
  · by_cases h : k = i
    · subst h; simp [fl]
    · have : mir c k ≠ mir c i := fun h' => h (by
        have := (cut hL c).injective (a₁ := Sum.inr k) (a₂ := Sum.inr i) h'
        exact Sum.inr.inj this)
      simp [fl, Function.update_of_ne, h, this]
end

/-- Interaction inside one half. -/
def potH (lam : ℝ) (φ : Fin L → ℝ) (u : Fin (m + 1) → ℝ) (a : Fin (m + 1) → Bool) : ℝ :=
  lam * ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), φ (((i : ℕ) : Fin L) - ((k : ℕ) : Fin L)) * (zv a i + u i) * (zv a k + u k)

/-- The coupling across the cut. -/
def cross (φ : Fin L → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i k => φ (((i : ℕ) : Fin L) + ((k : ℕ) : Fin L) + 1)

lemma pot_cfg (hL : L = 2 * (m + 1)) (c : Fin L) (lam : ℝ) (φ : Fin L → ℝ)
    (hφ : ∀ r, φ (-r) = φ r) (u w : Fin (m + 1) → ℝ) (a b : Fin (m + 1) → Bool) :
    pot lam φ (glue hL c u fun i => -w i) (cfg hL c (a, b))
      = potH lam φ u a + potH lam φ w b
        - 2 * lam * ∑ i, ∑ k, cross φ i k * (zv a i + u i) * (zv b k + w k) := by
  have e1 : ∀ i k : Fin (m + 1), φ (site c i - site c k)
      = φ (((i : ℕ) : Fin L) - ((k : ℕ) : Fin L)) := fun i k => by
    congr 1; simp only [site]; ring
  have e2 : ∀ i k : Fin (m + 1), φ (mir c i - mir c k)
      = φ (((i : ℕ) : Fin L) - ((k : ℕ) : Fin L)) := fun i k => by
    rw [← hφ]; congr 1; simp only [mir]; ring
  have e3 : ∀ i k : Fin (m + 1), φ (site c i - mir c k) = cross φ i k := fun i k => by
    simp only [cross, of_apply]; congr 1; simp only [site, mir]; ring
  have e4 : ∀ i k : Fin (m + 1), φ (mir c i - site c k) = cross φ k i := fun i k => by
    rw [← hφ]; simp only [cross, of_apply]; congr 1; simp only [site, mir]; ring
  unfold pot potH
  rw [sum_cut hL c]
  simp_rw [sum_cut hL c (fun k => φ (_ - k) * _ * _)]
  simp only [glue_site, glue_mir, zv_cfg_site, zv_cfg_mir, e1, e2, e3, e4, sum_add_distrib]
  have s1 : ∑ i, ∑ k, cross φ i k * (zv a i + u i) * (-zv b k + -w k)
      = -∑ i, ∑ k, cross φ i k * (zv a i + u i) * (zv b k + w k) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_
    ring
  have s2 : ∑ i, ∑ k, cross φ k i * (-zv b i + -w i) * (zv a k + u k)
      = -∑ i, ∑ k, cross φ i k * (zv a i + u i) * (zv b k + w k) := by
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_
    ring
  have s3 : ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), φ (((i : ℕ) : Fin L) - ((k : ℕ) : Fin L))
        * (-zv b i + -w i) * (-zv b k + -w k)
      = ∑ i : Fin (m + 1), ∑ k : Fin (m + 1), φ (((i : ℕ) : Fin L) - ((k : ℕ) : Fin L))
        * (zv b i + w i) * (zv b k + w k) :=
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [s1, s2, s3]
  ring

lemma lin_cfg (hL : L = 2 * (m + 1)) (c : Fin L) (v w : Fin (m + 1) → ℝ)
    (a b : Fin (m + 1) → Bool) :
    ∑ j, ((glue hL c v w j : ℝ) : ℂ) * zv (cfg hL c (a, b)) j
      = ∑ i, (v i : ℂ) * zv a i - ∑ i, (w i : ℂ) * zv b i := by
  rw [sum_cut hL c, sub_eq_add_neg, ← sum_neg_distrib]
  simp

/-- Bonds inside one half. -/
def bondsH : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℝ :=
  ∑ i : Fin m, fl2 i.castSucc i.succ

/-- One flip. -/
def fl1 (i : Fin (m + 1)) : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
  Matrix.of fun a a' => if a' = fl i a then 1 else 0

lemma fl_comm {ι : Type*} [DecidableEq ι] {p q : ι} (h : p ≠ q) (σ : ι → Bool) :
    fl p (fl q σ) = fl q (fl p σ) := by
  funext j
  by_cases h1 : j = p <;> by_cases h2 : j = q
  · exact absurd (h1.symm.trans h2) h
  · simp [fl, h1, Function.update_of_ne, h]
  · simp [fl, h2, Function.update_of_ne, Ne.symm h]
  · simp [fl, Function.update_of_ne, h1, h2]

lemma fl2_cfg_left (hL : L = 2 * (m + 1)) (c : Fin L) (i k : Fin (m + 1))
    (a b a' b' : Fin (m + 1) → Bool) :
    fl2 (site c i) (site c k) (cfg hL c (a, b)) (cfg hL c (a', b'))
      = fl2 i k a a' * (if b = b' then 1 else 0) := by
  simp only [fl2, of_apply, cfg_fl_left, (cfg hL c).injective.eq_iff, Prod.mk.injEq]
  rcases eq_or_ne b b' with rfl | h2
  · simp
  · simp [h2, h2.symm]

lemma fl2_cfg_right (hL : L = 2 * (m + 1)) (c : Fin L) (i k : Fin (m + 1))
    (a b a' b' : Fin (m + 1) → Bool) :
    fl2 (mir c i) (mir c k) (cfg hL c (a, b)) (cfg hL c (a', b'))
      = (if a = a' then 1 else 0) * fl2 i k b b' := by
  simp only [fl2, of_apply, cfg_fl_right, (cfg hL c).injective.eq_iff, Prod.mk.injEq]
  rcases eq_or_ne a a' with rfl | h2
  · simp
  · simp [h2, h2.symm]

lemma fl2_cfg_cross (hL : L = 2 * (m + 1)) (c : Fin L) (i k : Fin (m + 1))
    (a b a' b' : Fin (m + 1) → Bool) :
    ((fl2 (site c i) (mir c k) (cfg hL c (a, b)) (cfg hL c (a', b')) : ℝ) : ℂ)
      = fl1 i a a' * conj (fl1 k b b') := by
  simp only [fl2, fl1, of_apply, cfg_fl_right, cfg_fl_left, (cfg hL c).injective.eq_iff,
    Prod.mk.injEq]
  by_cases h1 : a' = fl i a <;> by_cases h2 : b' = fl k b <;> simp [h1, h2]

lemma fl2_cfg_cross' (hL : L = 2 * (m + 1)) (c : Fin L) (i k : Fin (m + 1))
    (a b a' b' : Fin (m + 1) → Bool) :
    ((fl2 (mir c k) (site c i) (cfg hL c (a, b)) (cfg hL c (a', b')) : ℝ) : ℂ)
      = fl1 i a a' * conj (fl1 k b b') := by
  simp only [fl2, fl1, of_apply, cfg_fl_right, cfg_fl_left, (cfg hL c).injective.eq_iff,
    Prod.mk.injEq]
  by_cases h1 : a' = fl i a <;> by_cases h2 : b' = fl k b <;> simp [h1, h2]

lemma fl2_symm_args {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι} (h : p ≠ q) :
    fl2 p q = fl2 q p := by
  ext σ τ
  simp only [fl2, of_apply, fl_comm h]

lemma bonds_cfg (hL : L = 2 * (m + 1)) (c : Fin L) (a b a' b' : Fin (m + 1) → Bool) :
    ((bonds (cfg hL c (a, b)) (cfg hL c (a', b')) : ℝ) : ℂ)
      = ((bondsH a a' : ℝ) : ℂ) * (if b = b' then 1 else 0)
        + (if a = a' then 1 else 0) * ((bondsH b b' : ℝ) : ℂ)
        + (fl1 (Fin.last m) a a' * conj (fl1 (Fin.last m) b b')
          + fl1 0 a a' * conj (fl1 0 b b')) := by
  have h1 : bonds (cfg hL c (a, b)) (cfg hL c (a', b'))
      = ∑ j, fl2 j (j + 1) (cfg hL c (a, b)) (cfg hL c (a', b')) := by
    unfold bonds; rw [Matrix.sum_apply]
  have h2 : ∀ x y : Fin (m + 1) → Bool, bondsH x y = ∑ i : Fin m, fl2 i.castSucc i.succ x y := by
    intro x y; unfold bondsH; rw [Matrix.sum_apply]
  have h3 : ∀ i : Fin m, fl2 i.succ i.castSucc b b' = fl2 i.castSucc i.succ b b' := fun i => by
    rw [fl2_symm_args (Fin.castSucc_lt_succ).ne']
  rw [h1, sum_bonds hL c (fun p q => fl2 p q (cfg hL c (a, b)) (cfg hL c (a', b')))]
  simp only [fl2_cfg_left, fl2_cfg_right, h3]
  push_cast
  rw [fl2_cfg_cross, fl2_cfg_cross', h2, h2]
  have e1 : ∀ p : Prop, ∀ [Decidable p], ((if p then (1 : ℝ) else 0 : ℝ) : ℂ) = if p then 1 else 0 :=
    fun p _ => by split_ifs <;> simp
  push_cast [e1]
  rw [sum_mul, mul_sum]
  have : ∀ x y z w : ℂ, x + y + (z + w) = x + w + (y + z) := fun x y z w => by ring
  rw [this]

/-! ### Reindexing -/

section Reindex
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma pow_submatrix (e : α ≃ β) (M : Matrix β β ℂ) (k : ℕ) :
    (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]

lemma exp_submatrix (e : α ≃ β) (M : Matrix β β ℂ) :
    exp (M.submatrix e e) = (exp M).submatrix e e := by
  ext i j
  have h1 := expC_hasSum_apply (M.submatrix e e) i j
  have h2 := expC_hasSum_apply M (e i) (e j)
  refine h1.unique ?_
  convert h2 using 1
  · funext k
    rw [pow_submatrix, submatrix_apply]
  · rfl

lemma trace_submatrix (e : α ≃ β) (M : Matrix β β ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e fun i => M i i

end Reindex

/-- Generator of one half. -/
noncomputable def halfGen (lam : ℝ) (φ : Fin L → ℝ) (u v : Bool → Fin (m + 1) → ℝ) (s : Bool) :
    Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
  (bondsH (m := m)).map (algebraMap ℝ ℂ)
    + diagonal fun a => -(potH lam φ (u s) a : ℂ) - Complex.I * ∑ i, (v s i : ℂ) * zv a i

/-- The part of the generator that couples the halves through the interaction. -/
noncomputable def crossGen (lam : ℝ) (φ : Fin L → ℝ) (u : Bool → Fin (m + 1) → ℝ) (s t : Bool) :
    Matrix ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool))
      ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 then
    ((2 * lam * ∑ i, ∑ k, cross φ i k * (zv p.1 i + u s i) * (zv p.2 k + u t k) : ℝ) : ℂ) else 0

lemma gen_cfg (hL : L = 2 * (m + 1)) (c : Fin L) (lam : ℝ) (φ : Fin L → ℝ)
    (hφ : ∀ r, φ (-r) = φ r) (u v : Bool → Fin (m + 1) → ℝ) (s t : Bool) :
    (gen lam φ (glue hL c (u s) fun i => -u t i) (glue hL c (v s) (v t))).submatrix
        (cfg hL c) (cfg hL c)
      = tsum2 (halfGen lam φ u v) s t
        + (tens (fun _ => fl1 (Fin.last m)) s t + tens (fun _ => fl1 0) s t
          + crossGen lam φ u s t) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, gen, Matrix.add_apply, map_apply, tsum2, tens, halfGen, crossGen,
    of_apply]
  have hb := bonds_cfg hL c a b a' b'
  rw [Complex.coe_algebraMap, hb]
  by_cases h1 : a = a' <;> by_cases h2 : b = b'
  · subst h1; subst h2
    simp only [diagonal_apply_eq, if_true, and_self]
    rw [pot_cfg hL c lam φ hφ, lin_cfg hL c]
    simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_sum]
    push_cast
    ring
  · have : cfg hL c (a, b) ≠ cfg hL c (a', b') := fun h => h2 (Prod.mk.inj ((cfg hL c).injective h)).2
    rw [diagonal_apply_ne _ this]
    simp [h1, h2]
  · have : cfg hL c (a, b) ≠ cfg hL c (a', b') := fun h => h1 (Prod.mk.inj ((cfg hL c).injective h)).1
    rw [diagonal_apply_ne _ this]
    simp [h1, h2]
  · have : cfg hL c (a, b) ≠ cfg hL c (a', b') := fun h => h1 (Prod.mk.inj ((cfg hL c).injective h)).1
    rw [diagonal_apply_ne _ this]
    simp [h1, h2]

lemma quad_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (B : κ → ι → ℝ) (x y : ι → ℝ) :
    ∑ i, ∑ k, (∑ l, B l i * B l k) * x i * y k
      = ∑ l, (∑ i, B l i * x i) * ∑ k, B l k * y k := by
  simp_rw [sum_mul_sum, sum_mul]
  have h1 : ∀ i, ∑ k, ∑ l, B l i * B l k * x i * y k = ∑ l, ∑ k, B l i * x i * (B l k * y k) :=
    fun i => by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [sum_comm]

lemma psd_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) : ∃ B : Matrix ι ι ℝ, ∀ i k, K i k = ∑ l, B l i * B l k := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  refine ⟨B, fun i k => ?_⟩
  rw [hB, mul_apply]
  simp [star_apply]

lemma crossGen_rp {lam : ℝ} (hlam : 0 ≤ lam) {φ : Fin L → ℝ}
    (hK : (cross (m := m) φ).PosSemidef) (u : Bool → Fin (m + 1) → ℝ) :
    RP (crossGen lam φ u) := by
  obtain ⟨B, hB'⟩ := psd_factor hK
  have h1 : RP fun s t => ∑ l, (((2 * lam : ℝ)) : ℂ) •
      tens (fun s => diagonal fun a : Fin (m + 1) → Bool =>
        ((∑ i, B l i * (zv a i + u s i) : ℝ) : ℂ)) s t :=
    RP.sum _ fun l _ => (rp_tens _).smul (by positivity)
  convert h1 using 1
  funext s t
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.sum_apply]
  simp only [crossGen, of_apply, Matrix.smul_apply, tens, smul_eq_mul]
  by_cases h1 : a = a' <;> by_cases h2 : b = b'
  · subst h1; subst h2
    simp only [and_self, if_true, diagonal_apply_eq, Complex.conj_ofReal]
    norm_cast
    rw [← mul_sum]
    congr 1
    simp_rw [hB']
    exact quad_sum B (fun i => zv a i + u s i) (fun k => zv b k + u t k)
  · simp [h2, diagonal_apply_ne]
  · simp [h1, diagonal_apply_ne]
  · simp [h1, diagonal_apply_ne]

/-- The twisted partition function. -/
noncomputable def Zf (lam : ℝ) (φ θ h η : Fin L → ℝ) (T T' : ℝ) : ℂ :=
  (phase θ * exp ((T : ℂ) • gen lam φ h η) * exp ((T' : ℂ) • gen lam φ 0 0)).trace

/-- **Reflection positivity of the ring**, with twists and fields. -/
theorem ring_rp (hL : L = 2 * (m + 1)) (c : Fin L) {lam : ℝ} (hlam : 0 ≤ lam) {φ : Fin L → ℝ}
    (hφ : ∀ r, φ (-r) = φ r) (hK : (cross (m := m) φ).PosSemidef) {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (w u v : Bool → Fin (m + 1) → ℝ) :
    let Y := fun s t => Zf lam φ (glue hL c (w s) (w t)) (glue hL c (u s) fun i => -u t i)
      (glue hL c (v s) (v t)) T T'
    (∀ s t, ‖Y s t‖ ^ 2 ≤ ‖Y s s‖ * ‖Y t t‖) ∧ ∀ s, 0 ≤ Y s s := by
  intro Y
  have r1 : RP fun s t => (phase (glue hL c (w s) (w t))).submatrix (cfg hL c) (cfg hL c) := by
    have h := rp_tens (S := Bool) fun s => diagonal fun a : Fin (m + 1) → Bool =>
      Complex.exp (Complex.I * ∑ i, (w s i : ℂ) * zv a i)
    convert h using 1
    funext s t
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [submatrix_apply, phase, tens, of_apply, diagonal_apply,
      (cfg hL c).injective.eq_iff, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : b = b'
    · simp only [h1, h2, and_self, if_true]
      rw [lin_cfg hL c, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal]
      ring
    · simp [h2]
    · simp [h1]
    · simp [h1]
  have r2 : ∀ (u v : Bool → Fin (m + 1) → ℝ) (T : ℝ), 0 ≤ T →
      RP fun s t => (exp ((T : ℂ) • gen lam φ (glue hL c (u s) fun i => -u t i)
        (glue hL c (v s) (v t)))).submatrix (cfg hL c) (cfg hL c) := by
    intro u v T hT
    have h := RP.exp_gen (fun s => (T : ℂ) • halfGen lam φ u v s)
      ((((rp_tens fun _ : Bool => fl1 (Fin.last m)).add (rp_tens fun _ => fl1 0)).add
        (crossGen_rp hlam hK u)).smul hT)
    convert h using 3 with s t
    rw [← exp_submatrix]
    congr 1
    have h2 := gen_cfg hL c lam φ hφ u v s t
    rw [show ((T : ℂ) • gen lam φ (glue hL c (u s) fun i => -u t i)
        (glue hL c (v s) (v t))).submatrix (cfg hL c) (cfg hL c)
      = (T : ℂ) • (gen lam φ (glue hL c (u s) fun i => -u t i)
        (glue hL c (v s) (v t))).submatrix (cfg hL c) (cfg hL c) from rfl, h2, smul_add]
    congr 1
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [tsum2, Matrix.smul_apply, of_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have r3 := r2 (fun _ _ => 0) (fun _ _ => 0) T' hT'
  have hz : glue hL c (fun _ => 0) (fun _ => 0) = 0 := by
    funext j
    obtain ⟨x, rfl⟩ := (cut hL c).surjective j
    rcases x with i | i <;> simp
  simp only [neg_zero, hz] at r3
  have r := (r1.mul (r2 u v T hT)).mul r3
  have hY : ∀ s t, Y s t = ((phase (glue hL c (w s) (w t))).submatrix (cfg hL c) (cfg hL c)
      * (exp ((T : ℂ) • gen lam φ (glue hL c (u s) fun i => -u t i)
        (glue hL c (v s) (v t)))).submatrix (cfg hL c) (cfg hL c)
      * (exp ((T' : ℂ) • gen lam φ 0 0)).submatrix (cfg hL c) (cfg hL c)).trace := by
    intro s t
    rw [submatrix_mul_equiv, submatrix_mul_equiv, trace_submatrix]
    rfl
  refine ⟨fun s t => ?_, fun s => ?_⟩
  · rw [hY, hY, hY]; exact r.trace_sq_le s t
  · rw [hY]; exact r.trace_nonneg s

end Gen

end IsingRing

end RGen

/-! ## Part 5: Two consequences of the chessboard estimate

`gaussian_domination`: a uniform real field does not increase the twisted partition function.
`one_site`: the twist on all sites is bounded below through the twist on one site. -/

section RTwist

open Finset Matrix ComplexConjugate
open NormedSpace (exp)
open scoped ComplexOrder Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

section Twist

variable {L m : ℕ} [NeZero L]

/-- Hypotheses on the ring and on the profile `φ` (a function on the ring, `φ 0` included). -/
structure Ring (L m : ℕ) [NeZero L] (lam : ℝ) (φ : Fin L → ℝ) : Prop where
  even : L = 2 * (m + 1)
  lam_nonneg : 0 ≤ lam
  symm : ∀ r, φ (-r) = φ r
  psd : (cross (m := m) φ).PosSemidef

lemma glue_eta (hL : L = 2 * (m + 1)) (c : Fin L) (f : Fin L → ℝ) :
    glue hL c (fun i => f (site c i)) (fun i => f (mir c i)) = f := by
  funext j
  obtain ⟨x, rfl⟩ := (cut hL c).surjective j
  rcases x with i | i <;> simp

/-- Reflection positivity in terms of functions on the whole ring. `x` is any configuration,
and the twist, field and imaginary field at `j` depend on `x j` (and, for the field, change sign
with the parity of `j`). -/
theorem rp_local {lam : ℝ} {φ : Fin L → ℝ} (H : Ring L m lam φ) {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (p : Fin L → ℝ) (hp : ∀ j, p (j + 1) = -p j) (w u v : Bool → ℝ) (c : Fin L)
    (σ : Fin L → Bool) :
    let F := fun σ : Fin L → Bool =>
      Zf lam φ (fun j => w (σ j)) (fun j => p j * u (σ j)) (fun j => v (σ j)) T T'
    ‖F σ‖ ^ 2 ≤ ‖F (dblL H.even c σ)‖ * ‖F (dblR H.even c σ)‖ ∧
      0 ≤ F (dblL H.even c σ) := by
  intro F
  have hL := H.even
  have hpm : ∀ i : Fin (m + 1), p (mir c i) = -p (site c i) := by
    have hs : ∀ k : ℕ, p (c + (k : Fin L)) = (-1) ^ k * p c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc, hp, ih, pow_succ]; ring
    have hs' : ∀ k : ℕ, p (c - 1 - (k : Fin L)) = -((-1) ^ k * p c) := by
      intro k
      induction k with
      | zero =>
        have := hp (c - 1)
        rw [sub_add_cancel] at this
        simp [this]
      | succ k ih =>
        have := hp (c - 1 - ((k + 1 : ℕ) : Fin L))
        have e : c - 1 - ((k + 1 : ℕ) : Fin L) + 1 = c - 1 - (k : Fin L) := by push_cast; ring
        rw [e, ih] at this
        rw [pow_succ]; linarith
    intro i
    rw [mir, site, hs, hs']
  set Y : Bool → Bool → ℂ := fun s t => Zf lam φ
      (glue hL c (fun i => if s then w (σ (site (m := m) c i)) else w (σ (mir c i)))
        (fun i => if t then w (σ (site (m := m) c i)) else w (σ (mir c i))))
      (glue hL c (fun i => if s then p (site (m := m) c i) * u (σ (site c i))
          else p (site c i) * u (σ (mir c i)))
        (fun i => -if t then p (site (m := m) c i) * u (σ (site c i))
          else p (site c i) * u (σ (mir c i))))
      (glue hL c (fun i => if s then v (σ (site (m := m) c i)) else v (σ (mir c i)))
        (fun i => if t then v (σ (site (m := m) c i)) else v (σ (mir c i)))) T T' with hY
  have h12 : (∀ s t, ‖Y s t‖ ^ 2 ≤ ‖Y s s‖ * ‖Y t t‖) ∧ ∀ s, 0 ≤ Y s s :=
    ring_rp hL c H.lam_nonneg H.symm H.psd hT hT'
      (fun s i => if s then w (σ (site c i)) else w (σ (mir c i)))
      (fun s i => if s then p (site c i) * u (σ (site c i)) else p (site c i) * u (σ (mir c i)))
      (fun s i => if s then v (σ (site c i)) else v (σ (mir c i)))
  have eq : ∀ f g : Fin L → ℝ, (∀ i, f (site (m := m) c i) = g (site c i)) →
      (∀ i, f (mir (m := m) c i) = g (mir c i)) → f = g := by
    intro f g h1 h2
    funext j
    obtain ⟨x, rfl⟩ := (cut hL c).surjective j
    rcases x with i | i
    · exact h1 i
    · exact h2 i
  have hσ : F σ = Y true false := by
    simp only [F, hY]
    congr 1 <;> refine eq _ _ (fun i => ?_) (fun i => ?_) <;> simp [hpm]
  have hl : F (dblL hL c σ) = Y true true := by
    simp only [F, hY]
    congr 1 <;> refine eq _ _ (fun i => ?_) (fun i => ?_) <;> simp [hpm]
  have hr : F (dblR hL c σ) = Y false false := by
    simp only [F, hY]
    congr 1 <;> refine eq _ _ (fun i => ?_) (fun i => ?_) <;> simp [hpm]
  rw [hσ, hl, hr]
  exact ⟨h12.1 true false, h12.2 true⟩

/-- `(-1)^j`. -/
def par (j : Fin L) : ℝ := (-1) ^ (j : ℕ)

lemma par_add (hL : L = 2 * (m + 1)) (i j : Fin L) : par (i + j) = par i * par j := by
  unfold par
  rw [Fin.val_add, ← pow_add]
  have h := Nat.div_add_mod (i.val + j.val) L
  have hLp : (-1 : ℝ) ^ L = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
  conv_rhs => rw [← h, pow_add, pow_mul, hLp, one_pow, one_mul]

lemma par_one (hL : L = 2 * (m + 1)) : par (1 : Fin L) = -1 := by
  unfold par
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  norm_num

lemma par_succ (hL : L = 2 * (m + 1)) (j : Fin L) : par (j + 1) = -par j := by
  rw [par_add hL, par_one hL]; ring

lemma par_sq (j : Fin L) : par j * par j = 1 := by
  unfold par; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma par_sub (hL : L = 2 * (m + 1)) (i j : Fin L) : par (i - j) = par i * par j := by
  have h := par_add hL (i - j) j
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, par_sq, mul_one]

lemma par_values (j : Fin L) : par j = 1 ∨ par j = -1 := by
  unfold par; exact neg_one_pow_eq_or ℝ _

lemma sum_conv (φ g : Fin L → ℝ) (i : Fin L) : ∑ k, φ (i - k) * g k = ∑ r, φ r * g (i - r) :=
  Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k => by simp

/-- Expansion of the interaction in the field. -/
lemma pot_expand (lam : ℝ) (φ h : Fin L → ℝ) (hφ : ∀ r, φ (-r) = φ r) (σ : Fin L → Bool) :
    pot lam φ h σ = pot lam φ 0 σ + lam * (2 * ∑ i, zv σ i * ∑ k, φ (i - k) * h k
      + ∑ i, h i * ∑ k, φ (i - k) * h k) := by
  unfold pot
  rw [← mul_add]
  congr 1
  have e : ∑ i, ∑ k, φ (i - k) * h i * zv σ k = ∑ i, zv σ i * ∑ k, φ (i - k) * h k := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← hφ (i - k), neg_sub]; ring
  have e1 : ∀ i k, φ (i - k) * (zv σ i + h i) * (zv σ k + h k)
      = φ (i - k) * (zv σ i + (0 : Fin L → ℝ) i) * (zv σ k + (0 : Fin L → ℝ) k)
        + zv σ i * (φ (i - k) * h k) + φ (i - k) * h i * zv σ k + h i * (φ (i - k) * h k) := by
    intro i k; simp only [Pi.zero_apply]; ring
  simp_rw [e1, sum_add_distrib, e, ← mul_sum]
  ring

/-- A field proportional to `(-1)^j` drops out if `∑_r (-1)^r φ r = 0`. -/
lemma gen_stag {lam : ℝ} {φ : Fin L → ℝ} (hL : L = 2 * (m + 1)) (hs : ∑ r, par r * φ r = 0)
    (hφ : ∀ r, φ (-r) = φ r) (b : ℝ) (η : Fin L → ℝ) :
    gen lam φ (fun j => par j * b) η = gen lam φ 0 η := by
  have h0 : ∀ i, ∑ k, φ (i - k) * (par k * b) = 0 := by
    intro i
    rw [sum_conv φ (fun k => par k * b)]
    have : ∀ r, φ r * (par (i - r) * b) = par i * b * (par r * φ r) := fun r => by
      rw [par_sub hL]; ring
    simp_rw [this, ← mul_sum, hs, mul_zero]
  unfold gen
  congr 2
  funext σ
  rw [pot_expand lam φ (fun j => par j * b) hφ]
  simp [h0]

lemma nonneg_iff_norm {z : ℂ} (h : 0 ≤ z) : z = (‖z‖ : ℂ) := (Complex.norm_of_nonneg' h).symm

/-- **Gaussian domination with twists.** -/
theorem gaussian_domination {lam : ℝ} {φ : Fin L → ℝ} (H : Ring L m lam φ)
    (hs : ∑ r, par r * φ r = 0) {T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (w u v : ℝ) :
    ‖Zf lam φ (fun _ => w) (fun _ => u) (fun _ => v) T T'‖
      ≤ ‖Zf lam φ (fun _ => w) 0 (fun _ => v) T T'‖ ∧
    0 ≤ Zf lam φ (fun _ => w) 0 (fun _ => v) T T' := by
  set F : (Fin L → Bool) → ℂ := fun σ => Zf lam φ (fun _ => w)
    (fun j => par j * (if σ j then u else -u)) (fun _ => v) T T' with hF
  have hrp := fun c σ => rp_local H hT hT' par (par_succ H.even) (fun _ => w)
    (fun b => if b then u else -u) (fun _ => v) c σ
  have hconst : ∀ b : Bool, F (fun _ => b) = Zf lam φ (fun _ => w) 0 (fun _ => v) T T' := by
    intro b
    simp only [hF, Zf]
    rw [gen_stag H.even hs H.symm]
  constructor
  · obtain ⟨b, hb⟩ := chessboard H.even (fun σ => ‖F σ‖) (fun σ => norm_nonneg _)
      (fun c σ => (hrp c σ).1) (fun j => decide (par j = 1))
    have e : F (fun j => decide (par j = 1)) = Zf lam φ (fun _ => w) (fun _ => u) (fun _ => v) T T' := by
      simp only [hF]
      congr 1
      funext j
      rcases par_values j with h | h
      · simp [h]
      · simp only [h]; norm_num
    simp only [e, hconst] at hb
    exact hb
  · have h := (hrp 0 fun _ => true).2
    have e : dblL H.even (0 : Fin L) (fun _ => true) = fun _ => true := by
      funext j
      obtain ⟨x, rfl⟩ := (cut H.even 0).surjective j
      rcases x with i | i <;> simp
    rw [e] at h
    exact (hconst true) ▸ h

/-- Number of marked sites. -/
def cnt (σ : Fin L → Bool) : ℕ := ∑ j, if σ j then 1 else 0

lemma cnt_dbl (hL : L = 2 * (m + 1)) (c : Fin L) (σ : Fin L → Bool) :
    cnt (dblL hL c σ) + cnt (dblR hL c σ) = 2 * cnt σ := by
  unfold cnt
  rw [sum_cut hL c, sum_cut hL c (fun j => if dblR hL c σ j then 1 else 0),
    sum_cut hL c (fun j => if σ j then 1 else 0)]
  simp only [dblL_site, dblL_mir, dblR_site, dblR_mir]
  ring

lemma weight_step (x y z r : ℝ) (a b c : ℕ) (hr : 0 ≤ r) (h : x ^ 2 ≤ y * z) (hc : b + c = 2 * a) :
    (x * r ^ a) ^ 2 ≤ y * r ^ b * (z * r ^ c) := by
  have e1 : (x * r ^ a) ^ 2 = x ^ 2 * r ^ (2 * a) := by rw [mul_pow, ← pow_mul, mul_comm a]
  have e2 : y * r ^ b * (z * r ^ c) = y * z * r ^ (2 * a) := by rw [← hc, pow_add]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hr _)

/-- Twisted partition function with the twist only on the marked sites. -/
noncomputable def Wf (lam : ℝ) (φ : Fin L → ℝ) (w v T T' : ℝ) (σ : Fin L → Bool) : ℂ :=
  Zf lam φ (fun j => if σ j then w else 0) 0 (fun j => if σ j then v else 0) T T'

/-- **From one site to all sites.** If the twist on one site keeps at least a fraction `ρ`,
the twist on all sites keeps at least `ρ ^ L`. -/
theorem one_site {lam : ℝ} {φ : Fin L → ℝ} (H : Ring L m lam φ) {T T' : ℝ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (w v ρ : ℝ) (hρ : 0 < ρ)
    (h : ρ * ‖Wf lam φ w v T T' fun _ => false‖ ≤ ‖Wf lam φ w v T T' fun j => decide (j = 0)‖)
    (hZ : 0 < ‖Wf lam φ w v T T' fun _ => false‖) :
    ρ ^ L * ‖Wf lam φ w v T T' fun _ => false‖ ≤ ‖Wf lam φ w v T T' fun _ => true‖ := by
  set F : (Fin L → Bool) → ℂ := Wf lam φ w v T T' with hF
  have hrp : ∀ c σ, ‖F σ‖ ^ 2 ≤ ‖F (dblL H.even c σ)‖ * ‖F (dblR H.even c σ)‖ := by
    intro c σ
    have h := (rp_local H hT hT' par (par_succ H.even) (fun b => if b then w else 0)
      (fun _ => 0) (fun b => if b then v else 0) c σ).1
    simp only [mul_zero] at h
    exact h
  have hL0 : L ≠ 0 := NeZero.ne L
  by_contra hlt
  push Not at hlt
  -- choose `τ < ρ` with `‖F all‖ ≤ τ ^ L * Z`
  obtain ⟨τ, hτ0, hτρ, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < ρ ∧ ‖F fun _ => true‖ ≤ τ ^ L * ‖F fun _ => false‖ := by
    have hc : Filter.Tendsto (fun τ : ℝ => τ ^ L * ‖F fun _ => false‖) (nhdsWithin ρ (Set.Iio ρ))
        (nhds (ρ ^ L * ‖F fun _ => false‖)) :=
      (((continuous_pow L).mul continuous_const).tendsto ρ).mono_left nhdsWithin_le_nhds
    have h1 := (hc.eventually (lt_mem_nhds hlt)).and
      ((eventually_nhdsWithin_of_forall fun x hx => hx).and
        (nhdsWithin_le_nhds (lt_mem_nhds hρ)))
    obtain ⟨τ, h1, h2, h3⟩ := h1.exists
    exact ⟨τ, h3, h2, h1.le⟩
  obtain ⟨b, hb⟩ := chessboard H.even (fun σ => ‖F σ‖ * (τ⁻¹) ^ cnt σ)
    (fun σ => mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hτ0.le) _))
    (fun c σ => weight_step _ _ _ _ _ _ _ (inv_nonneg.mpr hτ0.le) (hrp c σ) (cnt_dbl H.even c σ))
    (fun j => decide (j = 0))
  have c1 : cnt (fun j : Fin L => decide (j = 0)) = 1 := by simp [cnt]
  have c2 : cnt (fun _ : Fin L => true) = L := by simp [cnt]
  have c3 : cnt (fun _ : Fin L => false) = 0 := by simp [cnt]
  have hb' : ‖F fun j => decide (j = 0)‖ * τ⁻¹ ≤ ‖F fun _ => false‖ := by
    have h0 : ‖F fun j => decide (j = 0)‖ * τ⁻¹ ^ cnt (fun j : Fin L => decide (j = 0))
        ≤ ‖F fun _ => b‖ * τ⁻¹ ^ cnt (fun _ : Fin L => b) := hb
    rw [c1, pow_one] at h0
    refine h0.trans ?_
    cases b with
    | false => rw [c3]; simp
    | true =>
      rw [c2, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
      exact hτ
  rw [← div_eq_mul_inv, div_le_iff₀ hτ0] at hb'
  nlinarith

end Twist

end IsingRing

end RTwist

/-! ## Part 6: The twist on one site, and the bound by the partition function -/

section RSite

open Finset Matrix ComplexConjugate
open NormedSpace (exp)
open scoped ComplexOrder Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

section Site

variable {L m : ℕ} [NeZero L]

/-- Minus the Hamiltonian, as a real matrix. -/
def genR (lam : ℝ) (φ : Fin L → ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  bonds + diagonal fun σ => -pot lam φ 0 σ

lemma smul_gen (lam : ℝ) (φ η : Fin L → ℝ) (T : ℝ) :
    (T : ℂ) • gen lam φ 0 η = (T • bonds (L := L)).map (algebraMap ℝ ℂ)
      + diagonal fun σ => ((T * -pot lam φ 0 σ : ℝ) : ℂ)
        + ((-(T * ∑ j, η j * zv σ j) : ℝ) : ℂ) * Complex.I := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp only [gen, Matrix.smul_apply, Matrix.add_apply, map_apply, diagonal_apply_eq, smul_eq_mul]
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  · simp [gen, h]

lemma smul_genR (lam : ℝ) (φ : Fin L → ℝ) (T : ℝ) :
    T • genR lam φ = T • bonds (L := L) + diagonal fun σ => T * -pot lam φ 0 σ := by
  unfold genR
  rw [smul_add, ← diagonal_smul]
  rfl

lemma smul_gen_zero (lam : ℝ) (φ : Fin L → ℝ) (T : ℝ) :
    (T : ℂ) • gen lam φ 0 0 = (T • genR lam φ).map (algebraMap ℝ ℂ) := by
  rw [smul_gen, smul_genR]
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp
  · simp [h]

lemma fl2_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) (σ τ : ι → Bool) :
    0 ≤ fl2 p q σ τ := by
  simp only [fl2, of_apply]; split_ifs <;> norm_num

lemma bonds_nonneg (σ τ : Fin L → Bool) : 0 ≤ bonds (L := L) σ τ := by
  unfold bonds; rw [Matrix.sum_apply]; exact sum_nonneg fun j _ => fl2_nonneg _ _ _ _

lemma expgenR_nonneg (lam : ℝ) (φ : Fin L → ℝ) {T : ℝ} (hT : 0 ≤ T) (σ τ : Fin L → Bool) :
    0 ≤ exp (T • genR lam φ) σ τ := by
  rw [smul_genR]
  refine (norm_nonneg _).trans (exp_phase_entry_le (P := T • bonds (L := L)) _ (fun _ => 0)
    (fun i j => ?_) σ τ)
  exact mul_nonneg hT (bonds_nonneg i j)

lemma norm_trace_le {n : Type*} [Fintype n] [DecidableEq n] {E K : Matrix n n ℂ}
    {E' K' : Matrix n n ℝ} (hE : ∀ i j, ‖E i j‖ ≤ E' i j) (hK : ∀ i j, ‖K i j‖ ≤ K' i j) :
    ‖(E * K).trace‖ ≤ (E' * K').trace := by
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  exact mul_le_mul (hE i j) (hK j i) (norm_nonneg _) ((norm_nonneg _).trans (hE i j))

lemma norm_phase (θ : Fin L → ℝ) (σ : Fin L → Bool) :
    ‖Complex.exp (Complex.I * ∑ j, (θ j : ℂ) * zv σ j)‖ = 1 := by
  have : Complex.I * ∑ j, (θ j : ℂ) * zv σ j = ((∑ j, θ j * zv σ j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma phase_mul_norm (θ : Fin L → ℝ) (M : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) (σ τ) :
    ‖(phase θ * M) σ τ‖ = ‖M σ τ‖ := by
  unfold phase
  rw [diagonal_mul, norm_mul, norm_phase, one_mul]

lemma exp_add_real (lam : ℝ) (φ : Fin L → ℝ) (T T' : ℝ) :
    exp (T • genR lam φ) * exp (T' • genR lam φ) = exp ((T + T') • genR lam φ) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl _).smul_left T).smul_right T'

/-- The partition function `Tr e^{-NH}`. -/
noncomputable def Zr (lam : ℝ) (φ : Fin L → ℝ) (N : ℝ) : ℝ := (exp (N • genR lam φ)).trace

lemma norm_expK (lam : ℝ) (φ : Fin L → ℝ) {T' : ℝ} (hT' : 0 ≤ T') (σ τ : Fin L → Bool) :
    ‖exp ((T' : ℂ) • gen lam φ 0 0) σ τ‖ ≤ exp (T' • genR lam φ) σ τ := by
  rw [smul_gen_zero, exp_map_real, map_apply]
  simp [abs_of_nonneg (expgenR_nonneg lam φ hT' σ τ)]

/-- Twists do not increase the partition function. -/
theorem Zf_le (lam : ℝ) (φ θ η : Fin L → ℝ) {T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T') :
    ‖Zf lam φ θ 0 η T T'‖ ≤ Zr lam φ (T + T') := by
  unfold Zf Zr
  rw [← exp_add_real]
  refine norm_trace_le (fun σ τ => ?_) (norm_expK lam φ hT')
  rw [phase_mul_norm, smul_gen, smul_genR]
  exact exp_phase_entry_le (P := T • bonds (L := L)) _ _
    (fun i j => mul_nonneg hT (bonds_nonneg i j)) σ τ

lemma Zf_zero (lam : ℝ) (φ : Fin L → ℝ) (T T' : ℝ) :
    Zf lam φ 0 0 0 T T' = (Zr lam φ (T + T') : ℂ) := by
  have h1 : phase (0 : Fin L → ℝ) = 1 := by
    unfold phase; simp
  unfold Zf Zr
  rw [h1, one_mul, smul_gen_zero, smul_gen_zero, exp_map_real, exp_map_real, ← Matrix.map_mul,
    exp_add_real]
  simp [Matrix.trace]

/-! ### One flip pair in the thermal state -/

lemma fl_fl {ι : Type*} [DecidableEq ι] (p : ι) (σ : ι → Bool) : fl p (fl p σ) = σ := by
  funext j
  by_cases h : j = p
  · subst h; simp [fl]
  · simp [fl, Function.update_of_ne, h]

lemma fl2_invol {ι : Type*} [DecidableEq ι] (p q : ι) (σ : ι → Bool) :
    fl p (fl q (fl p (fl q σ))) = σ := by
  by_cases h : p = q
  · subst h; rw [fl_fl, fl_fl]
  · rw [fl_comm h (fl p (fl q σ)), fl_fl, fl_fl]

lemma fl2_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) (σ τ : ι → Bool) :
    fl2 p q σ τ = fl2 p q τ σ := by
  simp only [fl2, of_apply]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, fl2_invol]
  · rw [h, fl2_invol]

lemma fl2_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) :
    fl2 p q * fl2 p q = 1 := by
  ext σ τ
  rw [mul_apply, Finset.sum_eq_single (fl p (fl q σ))]
  · simp only [fl2, of_apply, if_true, one_mul, fl2_invol, one_apply, eq_comm]
  · intro ρ _ hρ; simp [fl2, hρ]
  · simp

lemma genR_symm (lam : ℝ) (φ : Fin L → ℝ) : (genR lam φ).IsHermitian := by
  ext σ τ
  rw [conjTranspose_apply, star_trivial]
  unfold genR bonds
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  · exact sum_congr rfl fun j _ => fl2_symm _ _ _ _
  · by_cases h : σ = τ
    · rw [h]
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

lemma expgenR_psd (lam : ℝ) (φ : Fin L → ℝ) (N : ℝ) : (exp (N • genR lam φ)).PosSemidef := by
  have h1 : (exp ((N / 2) • genR lam φ)).IsHermitian :=
    Matrix.IsHermitian.exp ((genR_symm lam φ).smul (by simp [IsSelfAdjoint]))
  have h2 := posSemidef_self_mul_conjTranspose (exp ((N / 2) • genR lam φ))
  rw [h1.eq, exp_add_real, add_halves] at h2
  exact h2

lemma trace_fl2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix (ι → Bool) (ι → Bool) ℝ} (hX : X.PosSemidef) (p q : ι) :
    (fl2 p q * X).trace ≤ X.trace := by
  have h := (hX.mul_mul_conjTranspose_same (1 - fl2 p q)).trace_nonneg
  have hs : (1 - fl2 p q : Matrix (ι → Bool) (ι → Bool) ℝ)ᴴ = 1 - fl2 p q := by
    ext σ τ
    rw [conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.sub_apply, fl2_symm p q τ σ]
    congr 1
    simp only [one_apply, eq_comm]
  rw [hs, trace_mul_comm, ← mul_assoc] at h
  have e : (1 - fl2 p q : Matrix (ι → Bool) (ι → Bool) ℝ) * (1 - fl2 p q)
      = (2 : ℝ) • (1 - fl2 p q) := by
    rw [sub_mul, mul_sub, mul_sub, fl2_mul_self]
    simp only [one_mul, mul_one]
    rw [two_smul]; abel
  rw [e, smul_mul_assoc, trace_smul, sub_mul, one_mul, trace_sub, smul_eq_mul] at h
  linarith

/-! ### The bonds at site `0` -/

/-- Bonds that do not contain site `0`. -/
def bondsAway : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin L => j ≠ 0 ∧ j + 1 ≠ 0), fl2 j (j + 1)

/-- Bonds that contain site `0`. -/
def bondsAt : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin L => ¬ (j ≠ 0 ∧ j + 1 ≠ 0)), fl2 j (j + 1)

lemma bonds_split : bonds (L := L) = bondsAway + bondsAt := by
  unfold bonds bondsAway bondsAt
  rw [sum_filter_add_sum_filter_not]

lemma bondsAway_nonneg (σ τ : Fin L → Bool) : 0 ≤ bondsAway (L := L) σ τ := by
  unfold bondsAway; rw [Matrix.sum_apply]; exact sum_nonneg fun j _ => fl2_nonneg _ _ _ _

lemma bondsAt_nonneg (σ τ : Fin L → Bool) : 0 ≤ bondsAt (L := L) σ τ := by
  unfold bondsAt; rw [Matrix.sum_apply]; exact sum_nonneg fun j _ => fl2_nonneg _ _ _ _

lemma trace_bondsAt_le {X : Matrix (Fin L → Bool) (Fin L → Bool) ℝ} (hX : X.PosSemidef) :
    (bondsAt * X).trace ≤ 2 * X.trace := by
  unfold bondsAt
  rw [sum_mul, trace_sum]
  refine (sum_le_card_nsmul _ _ X.trace fun j _ => trace_fl2_le hX _ _).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hX.trace_nonneg
  have : (univ.filter fun j : Fin L => ¬ (j ≠ 0 ∧ j + 1 ≠ 0)) ⊆ {0, -1} := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hj
    simp only [mem_insert, mem_singleton]
    exact hj.imp id eq_neg_of_add_eq_zero_left
  exact_mod_cast (card_le_card this).trans card_le_two

/-- A diagonal matrix that only depends on spin `0` commutes with the bonds away from `0`. -/
lemma bondsAway_comm (g : Bool → ℂ) :
    Commute (diagonal fun σ : Fin L → Bool => g (σ 0))
      ((bondsAway (L := L)).map (algebraMap ℝ ℂ)) := by
  ext σ τ
  rw [diagonal_mul, mul_diagonal, map_apply]
  by_cases h : σ 0 = τ 0
  · rw [h, mul_comm]
  · have : bondsAway (L := L) σ τ = 0 := by
      unfold bondsAway
      rw [Matrix.sum_apply]
      refine sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [fl2, of_apply]
      rw [if_neg]
      intro h'
      apply h
      rw [h']
      simp [fl, Function.update_of_ne, hj.1.symm, hj.2.symm]
    simp [this]

/-- **One site.** Spreading a half turn of one spin over the time `T` costs at most `4T`. -/
theorem one_site_bound (lam : ℝ) (φ : Fin L → ℝ) {T T' a : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (ha : T * a = Real.pi / 2) :
    (1 - 4 * T) * Zr lam φ (T + T') ≤
      ‖Wf lam φ (Real.pi / 2) a T T' fun j => decide (j = 0)‖ := by
  set d : (Fin L → Bool) → ℝ := fun σ => T * -pot lam φ 0 σ with hd
  set e : (Fin L → Bool) → ℝ := fun σ => -(Real.pi / 2 * zv σ 0) with he
  set P := T • bondsAway (L := L) with hP
  set C := T • bondsAt (L := L) with hC
  set K := exp (T' • genR lam φ) with hK
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => mul_nonneg hT (bondsAway_nonneg i j)
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j => mul_nonneg hT (bondsAt_nonneg i j)
  have hK0 : ∀ i j, 0 ≤ K i j := expgenR_nonneg lam φ hT'
  have hfull : P + diagonal d + C = T • genR lam φ := by
    rw [smul_genR, bonds_split, smul_add]; abel
  -- the exponent splits
  set A : Matrix (Fin L → Bool) (Fin L → Bool) ℂ := P.map (algebraMap ℝ ℂ)
    + diagonal fun σ => (d σ : ℂ) + (e σ : ℂ) * Complex.I with hA
  set θ : Fin L → ℝ := fun j => if decide (j = 0) = true then Real.pi / 2 else 0 with hθ
  have hθs : ∀ σ : Fin L → Bool, ∑ j, (θ j : ℂ) * zv σ j = (Real.pi / 2 : ℝ) * zv σ 0 := by
    intro σ
    rw [Finset.sum_eq_single 0]
    · simp [hθ]
    · intro j _ hj; simp [hθ, hj]
    · simp
  have hgen : (T : ℂ) • gen lam φ 0 (fun j => if decide (j = 0) = true then a else 0)
      = A + C.map (algebraMap ℝ ℂ) := by
    rw [smul_gen, bonds_split]
    have h1 : ∀ σ : Fin L → Bool, -(T * ∑ j, (if decide (j = 0) = true then a else 0) * zv σ j)
        = e σ := by
      intro σ
      rw [Finset.sum_eq_single 0]
      · simp only [decide_true, if_true, he]; rw [← ha]; ring
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [h1]
    ext σ τ
    simp only [hA, hP, hC, hd, Matrix.add_apply, map_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    ring
  -- without the bonds at `0`, the twist cancels
  have hcancel : phase θ * exp A = (exp (P + diagonal d)).map (algebraMap ℝ ℂ) := by
    have h1 : A = (diagonal fun σ => (e σ : ℂ) * Complex.I)
        + (P + diagonal d).map (algebraMap ℝ ℂ) := by
      ext σ τ
      by_cases h : σ = τ
      · subst h; simp [hA]; ring
      · simp [hA, h]
    have h2 : Commute (diagonal fun σ : Fin L → Bool => (e σ : ℂ) * Complex.I)
        ((P + diagonal d).map (algebraMap ℝ ℂ)) := by
      have e1 : (P + diagonal d).map (algebraMap ℝ ℂ)
          = (T : ℂ) • (bondsAway (L := L)).map (algebraMap ℝ ℂ)
            + diagonal fun σ => (d σ : ℂ) := by
        ext σ τ
        by_cases h : σ = τ
        · subst h; simp [hP]
        · simp [hP, h]
      rw [e1]
      refine Commute.add_right (Commute.smul_right ?_ _) (commute_diagonal _ _)
      exact bondsAway_comm fun b => ((-(Real.pi / 2 * if b then -1 else 1) : ℝ) : ℂ) * Complex.I
    rw [h1, Matrix.exp_add_of_commute _ _ h2, Matrix.exp_diagonal, ← mul_assoc, exp_map_real]
    have h3 : phase θ * diagonal (exp fun σ => (e σ : ℂ) * Complex.I) = 1 := by
      unfold phase
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext σ
      have : (exp fun σ => (e σ : ℂ) * Complex.I) σ = Complex.exp ((e σ : ℂ) * Complex.I) := by
        rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
      rw [this, ← Complex.exp_add, hθs, he]
      push_cast
      rw [show Complex.I * ((Real.pi : ℂ) / 2 * zv σ 0) + -((Real.pi : ℂ) / 2 * zv σ 0) * Complex.I = 0 by ring,
        Complex.exp_zero]
    rw [h3, one_mul]
  -- the rest is entrywise small
  have hΔ := exp_phase_diff_le d e hP0 hC0
  have hW : Wf lam φ (Real.pi / 2) a T T' (fun j => decide (j = 0))
      = ((exp (P + diagonal d) * K).trace : ℂ)
        + (phase θ * (exp (A + C.map (algebraMap ℝ ℂ)) - exp A)
            * exp ((T' : ℂ) • gen lam φ 0 0)).trace := by
    unfold Wf Zf
    rw [hgen]
    have : phase θ * exp (A + C.map (algebraMap ℝ ℂ)) = (exp (P + diagonal d)).map (algebraMap ℝ ℂ)
        + phase θ * (exp (A + C.map (algebraMap ℝ ℂ)) - exp A) := by
      rw [mul_sub, hcancel]; abel
    rw [this, add_mul, trace_add]
    congr 1
    rw [smul_gen_zero, exp_map_real, ← Matrix.map_mul]
    simp [Matrix.trace, hK]
  have hsmall : ‖(phase θ * (exp (A + C.map (algebraMap ℝ ℂ)) - exp A)
      * exp ((T' : ℂ) • gen lam φ 0 0)).trace‖
      ≤ ((exp (P + diagonal d + C) - exp (P + diagonal d)) * K).trace := by
    refine norm_trace_le (fun σ τ => ?_) (norm_expK lam φ hT')
    rw [phase_mul_norm]
    exact hΔ σ τ
  have hcomm : (P + diagonal d + C) * K = K * (P + diagonal d + C) := by
    rw [hfull]
    exact (((Commute.refl (genR lam φ)).smul_right T').exp_right.smul_left T).eq
  have hfirst := trace_exp_diag_sub_le d hP0 hC0 hK0 hcomm
  have hb : (C * (exp (P + diagonal d + C) * K)).trace ≤ 2 * T * Zr lam φ (T + T') := by
    rw [hfull, hK, exp_add_real, hC, smul_mul_assoc, trace_smul, smul_eq_mul]
    have := trace_bondsAt_le (expgenR_psd lam φ (T + T'))
    unfold Zr
    nlinarith
  have hZ : ((exp (P + diagonal d + C) - exp (P + diagonal d)) * K).trace
      = Zr lam φ (T + T') - (exp (P + diagonal d) * K).trace := by
    rw [sub_mul, trace_sub, hfull, hK, exp_add_real]; rfl
  have hBK : 0 ≤ (exp (P + diagonal d) * K).trace := by
    simp only [Matrix.trace, diag_apply, mul_apply]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg ?_ (hK0 j i)
    exact (norm_nonneg _).trans (exp_phase_entry_le d (fun _ => 0) hP0 i j)
  rw [hW]
  have h1 := norm_sub_norm_le ((exp (P + diagonal d) * K).trace : ℂ)
    (-(phase θ * (exp (A + C.map (algebraMap ℝ ℂ)) - exp A)
      * exp ((T' : ℂ) • gen lam φ 0 0)).trace)
  rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBK] at h1
  linarith

end Site

end IsingRing

end RSite

/-! ## Part 7: The lower bound on the twisted trace (Theorem 1)

An entire function joins the twisted trace to the trace of the parity; the three-lines theorem
turns Gaussian domination into convexity. -/

section RMain

open Finset Matrix ComplexConjugate Filter Topology
open NormedSpace (exp)
open scoped ComplexOrder Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

/-- Midpoint form of the three-lines theorem for a function that decreases away from the real
axis on the lines `Re z = 0`, `Re z = 2` and is bounded in between. -/
lemma three_lines {Φ : ℂ → ℂ} (hd : Differentiable ℂ Φ) {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖Φ z‖ ≤ a) (h2 : ∀ z : ℂ, z.re = 2 → ‖Φ z‖ ≤ b)
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → ‖Φ z‖ ≤ B) : ‖Φ 1‖ ^ 2 ≤ a * b := by
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := Φ) (z := 1) (a := a) (b := b) (l := 0) (u := 2) (by norm_num)
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip])
    hd.diffContOnCl
    ⟨B, by
      rintro _ ⟨z, hz, rfl⟩
      exact hB z hz.1 hz.2⟩
    (fun z hz => h0 z hz) (fun z hz => h2 z hz)
  have e : (1 : ℝ) - ((1 : ℂ).re - 0) / (2 - 0) = 1 / 2 := by norm_num
  have e' : ((1 : ℂ).re - 0) / (2 - 0) = (1 / 2 : ℝ) := by norm_num
  rw [e, e', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha] at h
  calc ‖Φ 1‖ ^ 2 ≤ Real.sqrt (a * b) ^ 2 := by gcongr
    _ = a * b := Real.sq_sqrt (mul_nonneg ha hb)

section Main

variable {L m : ℕ} [NeZero L]

/-- `x = λ ∑_r φ r` (with `φ 0 = -∑ (-1)^r φ r` it is `2 λ ∑_{r odd} f r`). -/
def xpar (lam : ℝ) (φ : Fin L → ℝ) : ℝ := lam * ∑ r, φ r

/-- `Ψ z = Tr e^{iπM/2} exp(T (genR - i z a M)) e^{T' genR}`. -/
noncomputable def Psi (lam : ℝ) (φ : Fin L → ℝ) (T T' a : ℝ) (z : ℂ) : ℂ :=
  (phase (fun _ => Real.pi / 2) * exp ((T : ℂ) • gen lam φ 0 0
      + z • diagonal fun σ : Fin L → Bool => -(Complex.I * T * a * ∑ j, (zv σ j : ℂ)))
    * exp ((T' : ℂ) • gen lam φ 0 0)).trace

lemma Psi_differentiable (lam : ℝ) (φ : Fin L → ℝ) (T T' a : ℝ) :
    Differentiable ℂ (Psi lam φ T T' a) := by
  open scoped Matrix.Norms.Operator in
  have h1 : Differentiable ℂ (exp : Matrix (Fin L → Bool) (Fin L → Bool) ℂ → _) := fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
  set D : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    diagonal fun σ : Fin L → Bool => -(Complex.I * T * a * ∑ j, (zv σ j : ℂ)) with hD
  have h2 : Differentiable ℂ fun z : ℂ => (T : ℂ) • gen lam φ 0 0 + z • D :=
    (differentiable_const _).add (differentiable_id.smul_const D)
  have h3 : Differentiable ℂ fun z : ℂ => phase (fun _ => Real.pi / 2)
      * exp ((T : ℂ) • gen lam φ 0 0 + z • D) * exp ((T' : ℂ) • gen lam φ 0 0) :=
    ((h1.comp h2).const_mul _).mul_const _
  exact (LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin L → Bool) ℂ ℂ)).differentiable.comp h3

lemma pot_uniform (lam : ℝ) (φ : Fin L → ℝ) (hφ : ∀ r, φ (-r) = φ r) (h : ℝ)
    (σ : Fin L → Bool) :
    pot lam φ (fun _ => h) σ
      = pot lam φ 0 σ + 2 * xpar lam φ * h * ∑ j, zv σ j + xpar lam φ * h ^ 2 * L := by
  rw [pot_expand lam φ _ hφ]
  have e : ∀ i, ∑ k, φ (i - k) * h = (∑ r, φ r) * h := fun i => by
    rw [sum_conv φ (fun _ => h), sum_mul]
  simp_rw [e, ← sum_mul]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold xpar
  ring

/-- For real `x`, `Ψ (x + i v)` is a twisted partition function with a uniform real field. -/
lemma Psi_eq {lam : ℝ} {φ : Fin L → ℝ} (hφ : ∀ r, φ (-r) = φ r) (hx : xpar lam φ ≠ 0)
    (T T' a x v : ℝ) :
    Psi lam φ T T' a (x + v * Complex.I)
      = Complex.exp ((T * a ^ 2 * L / (4 * xpar lam φ) * v ^ 2 : ℝ) : ℂ) *
        Zf lam φ (fun _ => Real.pi / 2) (fun _ => -(v * a / (2 * xpar lam φ)))
          (fun _ => x * a) T T' := by
  have hxC : ((xpar lam φ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have key : (T : ℂ) • gen lam φ 0 0 + ((x : ℂ) + v * Complex.I) •
      (diagonal fun σ : Fin L → Bool => -(Complex.I * T * a * ∑ j, (zv σ j : ℂ)))
      = ((T * a ^ 2 * L / (4 * xpar lam φ) * v ^ 2 : ℝ) : ℂ)
          • (1 : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        + (T : ℂ) • gen lam φ (fun _ => -(v * a / (2 * xpar lam φ))) (fun _ => x * a) := by
    ext σ τ
    by_cases h : σ = τ
    · subst h
      simp only [gen, Matrix.add_apply, Matrix.smul_apply, map_apply, diagonal_apply_eq,
        one_apply_eq, smul_eq_mul, pot_uniform lam φ hφ, Pi.zero_apply]
      have hsum : ∑ j, (((x * a : ℝ) : ℂ) * (zv σ j : ℂ)) = x * a * ∑ j, (zv σ j : ℂ) := by
        rw [← mul_sum]; push_cast; ring
      rw [hsum]
      simp only [Complex.ofReal_zero, zero_mul, sum_const_zero]
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp [gen, h]
  unfold Psi Zf
  rw [key, exp_smul_one_add, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]

lemma Zf_split (lam : ℝ) (φ θ : Fin L → ℝ) (T T' : ℝ) :
    Zf lam φ θ 0 0 T T' = Zf lam φ θ 0 0 0 (T + T') := by
  unfold Zf
  rw [mul_assoc, mul_assoc, smul_gen_zero, smul_gen_zero, smul_gen_zero, smul_gen_zero,
    exp_map_real, exp_map_real, exp_map_real, exp_map_real, ← Matrix.map_mul, ← Matrix.map_mul,
    exp_add_real, exp_add_real, zero_add]

lemma Zr_pos (lam : ℝ) (φ : Fin L → ℝ) (N : ℝ) : 0 < Zr lam φ N := by
  have h := expgenR_psd lam φ N
  refine lt_of_le_of_ne h.trace_nonneg fun h0 => ?_
  have h1 : exp (N • genR lam φ) = 0 := h.trace_eq_zero_iff.mp h0.symm
  have h2 := Matrix.isUnit_exp (N • genR lam φ)
  rw [h1] at h2
  exact not_isUnit_zero h2

/-- The bound before the choice of `T`. -/
theorem lower_bound_T {lam : ℝ} {φ : Fin L → ℝ} (H : Ring L m lam φ) (hs : ∑ r, par r * φ r = 0)
    {T T' : ℝ} (hT : 0 < T) (hT4 : 4 * T < 1) (hT' : 0 ≤ T') (hx : 0 < xpar lam φ) :
    (1 - 4 * T) ^ (2 * L) * Real.exp (-(2 * (Real.pi ^ 2 * L / (16 * xpar lam φ * T))))
        * Zr lam φ (T + T')
      ≤ ‖Zf lam φ (fun _ => Real.pi / 2) 0 0 T T'‖ := by
  set X := xpar lam φ with hX
  set a : ℝ := Real.pi / (2 * T) with ha
  have hTa : T * a = Real.pi / 2 := by rw [ha]; field_simp
  set Z := Zr lam φ (T + T') with hZ
  have hZ0 : 0 < Z := Zr_pos _ _ _
  set κ : ℝ := T * a ^ 2 * L / (4 * X) with hκ
  have hκ' : κ = Real.pi ^ 2 * L / (16 * X * T) := by
    rw [hκ, ha]; field_simp; ring
  have hκ0 : 0 ≤ κ := by positivity
  set Φ : ℂ → ℂ := fun z => Psi lam φ T T' a z * Complex.exp (κ * z ^ 2) with hΦ
  -- decrease away from the real axis
  have hdec : ∀ z : ℂ, ‖Φ z‖ ≤ ‖Zf lam φ (fun _ => Real.pi / 2) 0 (fun _ => z.re * a) T T'‖
      * Real.exp (κ * z.re ^ 2) := by
    intro z
    have h1 := Psi_eq H.symm hx.ne' T T' a z.re z.im
    rw [Complex.re_add_im] at h1
    have h2 := (gaussian_domination H hs hT.le hT' (Real.pi / 2)
      (-(z.im * a / (2 * X))) (z.re * a)).1
    have h3 : ‖Complex.exp (κ * z ^ 2)‖ = Real.exp (κ * (z.re ^ 2 - z.im ^ 2)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [sq]
    simp only [hΦ]
    rw [norm_mul, h1, h3, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
    calc Real.exp (κ * z.im ^ 2) * ‖Zf lam φ (fun _ => Real.pi / 2)
            (fun _ => -(z.im * a / (2 * X))) (fun _ => z.re * a) T T'‖
          * Real.exp (κ * (z.re ^ 2 - z.im ^ 2))
        = ‖Zf lam φ (fun _ => Real.pi / 2)
            (fun _ => -(z.im * a / (2 * X))) (fun _ => z.re * a) T T'‖
          * (Real.exp (κ * z.im ^ 2) * Real.exp (κ * (z.re ^ 2 - z.im ^ 2))) := by ring
      _ = ‖Zf lam φ (fun _ => Real.pi / 2)
            (fun _ => -(z.im * a / (2 * X))) (fun _ => z.re * a) T T'‖
          * Real.exp (κ * z.re ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hup : ∀ x : ℝ, ‖Zf lam φ (fun _ => Real.pi / 2) 0 (fun _ => x * a) T T'‖ ≤ Z :=
    fun x => Zf_le lam φ _ _ hT.le hT'
  set G := ‖Zf lam φ (fun _ => Real.pi / 2) 0 0 T T'‖ with hG
  have hdiff : Differentiable ℂ Φ := by
    refine (Psi_differentiable lam φ T T' a).mul ?_
    fun_prop
  have h3 := three_lines (Φ := Φ) hdiff (a := G) (b := Z * Real.exp (4 * κ))
    (B := Z * Real.exp (4 * κ)) (norm_nonneg _) (by positivity)
    (fun z hz => by
      have := hdec z
      rw [hz] at this
      simpa [hG, Pi.zero_def] using this)
    (fun z hz => by
      refine (hdec z).trans ?_
      rw [hz, show κ * (2 : ℝ) ^ 2 = 4 * κ by ring]
      exact mul_le_mul_of_nonneg_right (hup 2) (Real.exp_pos _).le)
    (fun z h0 h2 => by
      refine (hdec z).trans ?_
      refine mul_le_mul (hup _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hZ0.le
      have : z.re ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hκ0])
  -- the value at `1`
  have hΦ1 : ‖Φ 1‖ = ‖Wf lam φ (Real.pi / 2) a T T' fun _ => true‖ * Real.exp κ := by
    have h1 := Psi_eq H.symm hx.ne' T T' a 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Complex.exp_zero, one_mul,
      zero_div, neg_zero] at h1
    simp only [hΦ]
    rw [h1, norm_mul, one_pow, mul_one, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
    simp [Wf, Pi.zero_def]
  have hW0 : ‖Wf lam φ (Real.pi / 2) a T T' fun _ => false‖ = Z := by
    have : Wf lam φ (Real.pi / 2) a T T' (fun _ => false) = Zf lam φ 0 0 0 T T' := by
      simp [Wf, Pi.zero_def]
    rw [this, Zf_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ0]
  have h1 := one_site H hT.le hT' (Real.pi / 2) a (1 - 4 * T) (by linarith)
    (by rw [hW0]; exact one_site_bound lam φ hT.le hT' hTa) (by rw [hW0]; exact hZ0)
  rw [hW0] at h1
  -- conclusion
  rw [hΦ1] at h3
  set W := ‖Wf lam φ (Real.pi / 2) a T T' fun _ => true‖ with hW
  set ρ := 1 - 4 * T with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have h4 : (ρ ^ L * Z) ^ 2 ≤ W ^ 2 := by
    have : 0 ≤ ρ ^ L * Z := by positivity
    gcongr
  have h5 : (ρ ^ L * Z) ^ 2 * Real.exp κ ^ 2 ≤ G * (Z * Real.exp (4 * κ)) :=
    (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans (by rw [← mul_pow]; exact h3)
  rw [← hκ']
  have e1 : Real.exp (4 * κ) = Real.exp κ ^ 2 * Real.exp (2 * κ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp (-(2 * κ)) * Real.exp (2 * κ) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1] at h5
  have hE := Real.exp_pos κ
  have h6 : (Z * Real.exp κ ^ 2) * (ρ ^ (2 * L) * Z) ≤ (Z * Real.exp κ ^ 2) * (G * Real.exp (2 * κ)) := by
    calc _ = (ρ ^ L * Z) ^ 2 * Real.exp κ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm L 2]; ring
      _ ≤ _ := h5
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  calc ρ ^ (2 * L) * Real.exp (-(2 * κ)) * Z = (ρ ^ (2 * L) * Z) * Real.exp (-(2 * κ)) := by ring
    _ ≤ G * Real.exp (2 * κ) * Real.exp (-(2 * κ)) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = G * (Real.exp (-(2 * κ)) * Real.exp (2 * κ)) := by ring
    _ = G := by rw [e2, mul_one]

lemma rho_bound {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 0.0492) : Real.exp (-(4.5 * T)) ≤ 1 - 4 * T := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 4.5 * T) (by positivity)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-- **Theorem 1**, in the `X` basis. -/
theorem lower_bound {lam : ℝ} {φ : Fin L → ℝ} (H : Ring L m lam φ) (hs : ∑ r, par r * φ r = 0)
    {N : ℝ} (hN : 1 / 20 ≤ N) (hx : 57 ≤ xpar lam φ) :
    0 ≤ Zf lam φ (fun _ => Real.pi / 2) 0 0 0 N ∧
    Real.exp (-(6.67 * L / Real.sqrt (xpar lam φ))) * Zr lam φ N
      ≤ ‖Zf lam φ (fun _ => Real.pi / 2) 0 0 0 N‖ := by
  refine ⟨(gaussian_domination H hs le_rfl (by linarith) (Real.pi / 2) 0 0).2, ?_⟩
  set X := xpar lam φ with hX
  have hX0 : 0 < X := by linarith
  set s := Real.sqrt X with hsX
  have hs2 : s ^ 2 = X := Real.sq_sqrt hX0.le
  have hs0 : 7.54 ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num; linarith
  set r := Real.sqrt 72 with hr
  have hr2 : r ^ 2 = 72 := Real.sq_sqrt (by norm_num)
  have hr0 : 8.485 ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d4
  set T := Real.pi / (r * s) with hT
  have hrs : 0 < r * s := by positivity
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 0.0492 := by
    rw [hT, div_le_iff₀ hrs]
    nlinarith
  have h := lower_bound_T H hs (T := T) (T' := N - T) hT0 (by linarith) (by linarith) hX0
  rw [Zf_split, add_sub_cancel] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right ?_ (Zr_pos _ _ _).le
  have hκ : Real.pi ^ 2 * L / (16 * X * T) = 4.5 * T * L := by
    have : X = s ^ 2 := hs2.symm
    rw [this, hT]
    field_simp
    have : r ^ 2 = 72 := hr2
    nlinarith
  rw [← hX, hκ]
  have hρ := rho_bound hT0.le hT1
  have h1 : Real.exp (-(9 * T * L)) ≤ (1 - 4 * T) ^ (2 * L) := by
    calc Real.exp (-(9 * T * L)) = Real.exp (-(4.5 * T)) ^ (2 * L) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hρ _
  calc Real.exp (-(6.67 * L / s)) ≤ Real.exp (-(9 * T * L)) * Real.exp (-(2 * (4.5 * T * L))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hT18 : 18 * T ≤ 6.67 / s := by
          rw [hT, ← mul_div_assoc, div_le_div_iff₀ hrs (by linarith)]
          nlinarith
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have := mul_le_mul_of_nonneg_right hT18 hL
        have e : 6.67 / s * L = 6.67 * L / s := by ring
        rw [e] at this
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end Main

end IsingRing

end RMain

/-! ## Part 8: From a bound on `Tr (S e^{-NH})` to the splitting (Theorem 2) -/

section RSpec

open Finset Matrix
open NormedSpace (exp)

set_option linter.unusedSectionVars false

namespace IsingRing

open IsingSplitting

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the map `S`. -/
def permM (S : ι → ι) : Matrix ι ι ℝ := Matrix.of fun a b => if b = S a then 1 else 0

lemma permM_mulVec (S : ι → ι) (v : ι → ℝ) (a : ι) : (permM S *ᵥ v) a = v (S a) := by
  simp [permM, mulVec, dotProduct]

lemma exp_mulVec {M : Matrix ι ι ℝ} {v : ι → ℝ} {c : ℝ} (h : M *ᵥ v = c • v) :
    exp M *ᵥ v = Real.exp c • v := by
  have hp : ∀ k : ℕ, (M ^ k) *ᵥ v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  funext i
  have h1 := (expR_hasSum M).map ({ toFun := fun X : Matrix ι ι ℝ => (X *ᵥ v) i
                                    map_zero' := by simp
                                    map_add' := by simp [add_mulVec] } : Matrix ι ι ℝ →+ ℝ)
    (by
      show Continuous fun X : Matrix ι ι ℝ => (X *ᵥ v) i
      exact (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))
  have h2 : HasSum (fun k : ℕ => c ^ k / (k.factorial : ℝ) * v i) (Real.exp c * v i) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) c).mul_right (v i)
    rwa [← Real.exp_eq_exp_ℝ] at this
  refine h1.unique ?_
  convert h2 using 1
  · funext k
    show (((k.factorial : ℝ)⁻¹ • M ^ k) *ᵥ v) i = _
    rw [smul_mulVec, hp]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- Trace in an orthonormal basis. -/
lemma trace_eq_sum {κ : Type*} [Fintype κ] {b : κ → ι → ℝ}
    (hpars : ∀ u v : ι → ℝ, u ⬝ᵥ v = ∑ k, (b k ⬝ᵥ u) * (b k ⬝ᵥ v)) (A : Matrix ι ι ℝ) :
    A.trace = ∑ k, b k ⬝ᵥ (A *ᵥ b k) := by
  have h1 : ∀ i, A i i = ∑ k, b k i * (b k ⬝ᵥ fun j => A j i) := by
    intro i
    have := hpars (Pi.single i 1) (fun j => A j i)
    simpa using this
  simp only [Matrix.trace, diag_apply]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Theorem 2**, abstract form. `s` is the favoured sector. -/
theorem splitting_of_trace {H : Matrix ι ι ℝ} {S : ι → ι} (hH : H.IsHermitian)
    (hS : Function.Involutive S) (hcomm : ∀ a b, H (S a) (S b) = H a b)
    (h3 : 2 < Fintype.card ι) {g : ℝ} (hg : 0 < g) (hgap : level H 0 + g ≤ level H 2)
    {s Ee Eo : ℝ} (hs : s ^ 2 = 1) {ψe ψo : ι → ℝ} (he : IsSectorLowest H S s Ee ψe)
    (ho : IsSectorLowest H S (-s) Eo ψo) {N q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (htr : q * (exp (-N • H)).trace ≤ s * (permM S * exp (-N • H)).trace)
    (hN1 : (Fintype.card ι : ℝ) * Real.exp (-(N * g)) ≤ q / 2) (hN2 : q / (2 * N) ≤ g) :
    q / (2 * N) ≤ Eo - Ee := by
  classical
  have hsymm := symm_of_isHermitian hH
  obtain ⟨b, heig, horth, hpars⟩ := exists_eigenbasis hH
  set l : Fin (Fintype.card ι) → ℝ := fun k => level H k with hl
  set e : Fin (Fintype.card ι) → ℝ := fun k => Real.exp (-N * l k) with hedef
  have he0 : ∀ k, 0 < e k := fun k => Real.exp_pos _
  have hsum : ∀ F : ι → ℝ, ∑ a, F (S a) = ∑ a, F a := fun F => Equiv.sum_comp (hS.toPerm _) F
  -- the parts of `b k` in the two sectors
  set u : Fin (Fintype.card ι) → ι → ℝ := fun k a => (b k a + s * b k (S a)) / 2 with hu
  set w : Fin (Fintype.card ι) → ι → ℝ := fun k a => (b k a - s * b k (S a)) / 2 with hw
  have hbn : ∀ k, ∑ a, b k a * b k a = 1 := fun k => by
    have := horth k k; simpa [dotProduct] using this
  set t : Fin (Fintype.card ι) → ℝ := fun k => ∑ a, b k a * b k (S a) with ht
  have hbn' : ∀ k, ∑ a, b k (S a) * b k (S a) = 1 := fun k => by
    rw [hsum fun a => b k a * b k a, hbn]
  have hx : ∀ k, u k ⬝ᵥ u k = (1 + s * t k) / 2 := fun k => by
    have : u k ⬝ᵥ u k = (∑ a, b k a * b k a + 2 * s * ∑ a, b k a * b k (S a)
        + s ^ 2 * ∑ a, b k (S a) * b k (S a)) / 4 := by
      simp only [dotProduct, hu, mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [this, hbn, hbn', hs]; ring
  have hy : ∀ k, w k ⬝ᵥ w k = (1 - s * t k) / 2 := fun k => by
    have : w k ⬝ᵥ w k = (∑ a, b k a * b k a - 2 * s * ∑ a, b k a * b k (S a)
        + s ^ 2 * ∑ a, b k (S a) * b k (S a)) / 4 := by
      simp only [dotProduct, hw, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [this, hbn, hbn', hs]; ring
  have hx0 : ∀ k, 0 ≤ u k ⬝ᵥ u k := fun k => sum_nonneg fun a _ => mul_self_nonneg _
  have hy0 : ∀ k, 0 ≤ w k ⬝ᵥ w k := fun k => sum_nonneg fun a _ => mul_self_nonneg _
  have hu_sec : ∀ k, InSector S s (u k) := fun k a => by
    simp only [hu, hS a]
    linear_combination (-(b k (S a)) / 2) * hs
  -- `u k` is an eigenvector
  have hflip : ∀ k, H *ᵥ (fun a => b k (S a)) = l k • fun a => b k (S a) := fun k => by
    funext a
    rw [mulVec_flip H S hS hcomm, heig]
    rfl
  have hu_eig : ∀ k, H *ᵥ u k = l k • u k := fun k => by
    have : u k = (1 / 2 : ℝ) • b k + (s / 2) • fun a => b k (S a) := by
      funext a; simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, mulVec_add, mulVec_smul, mulVec_smul, heig, hflip, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, mul_comm, mul_comm (s / 2)]
  have hEe : ∀ k, Ee * (u k ⬝ᵥ u k) ≤ l k * (u k ⬝ᵥ u k) := fun k => by
    have := he.lowest (u k) (hu_sec k)
    rwa [hu_eig, dotProduct_smul, smul_eq_mul] at this
  have hterm : ∀ k, e k * (u k ⬝ᵥ u k) ≤ Real.exp (-N * Ee) * (u k ⬝ᵥ u k) := fun k => by
    rcases (hx0 k).eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h.le
      have := le_of_mul_le_mul_right (hEe k) h
      nlinarith
  -- traces
  have hexp : ∀ k, exp (-N • H) *ᵥ b k = e k • b k := fun k => by
    refine exp_mulVec ?_
    rw [smul_mulVec, heig, smul_smul]
  have htr1 : (exp (-N • H)).trace = ∑ k, e k := by
    rw [trace_eq_sum hpars]
    refine sum_congr rfl fun k _ => ?_
    rw [hexp, dotProduct_smul, horth]; simp
  have htr2 : s * (permM S * exp (-N • H)).trace
      = ∑ k, e k * (u k ⬝ᵥ u k) - ∑ k, e k * (w k ⬝ᵥ w k) := by
    rw [trace_eq_sum hpars, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : b k ⬝ᵥ ((permM S * exp (-N • H)) *ᵥ b k) = e k * t k := by
      rw [← mulVec_mulVec, hexp, mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, permM_mulVec, ht]
    rw [this, hx, hy]; ring
  -- the state `ψo`
  have hβw : ∀ k, b k ⬝ᵥ ψo = w k ⬝ᵥ ψo := fun k => by
    have h1 : ∑ a, b k (S a) * ψo a = -s * ∑ a, b k a * ψo a := by
      rw [← hsum fun a => b k (S a) * ψo a, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hS a, ho.sector a]; ring
    have h2 : w k ⬝ᵥ ψo = (∑ a, b k a * ψo a - s * ∑ a, b k (S a) * ψo a) / 2 := by
      simp only [dotProduct, hw, mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [h2, h1]
    simp only [dotProduct]
    linear_combination (-(∑ a, b k a * ψo a) / 2) * hs
  have hβ : ∀ k, (b k ⬝ᵥ ψo) ^ 2 ≤ w k ⬝ᵥ w k := fun k => by
    rw [hβw]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (w k) ψo
    have h2 : ∑ a, ψo a ^ 2 = 1 := by
      have := ho.norm_one; simpa [dotProduct, sq] using this
    rw [h2, mul_one] at h1
    simpa [dotProduct, sq] using h1
  have hβe : ∀ k, (l k - Eo) * (b k ⬝ᵥ ψo) = 0 := fun k => by
    have h1 : b k ⬝ᵥ (H *ᵥ ψo) = l k * (b k ⬝ᵥ ψo) := by
      rw [dot_mulVec_comm hsymm, heig, smul_dotProduct, smul_eq_mul]
    rw [ho.eigen, dotProduct_smul, smul_eq_mul] at h1
    linarith
  have hβ1 : ∑ k, (b k ⬝ᵥ ψo) ^ 2 = 1 := by
    have := hpars ψo ψo
    rw [ho.norm_one] at this
    simp only [sq]; exact this.symm
  have hB : Real.exp (-N * Eo) ≤ ∑ k, e k * (w k ⬝ᵥ w k) := by
    calc Real.exp (-N * Eo) = ∑ k, Real.exp (-N * Eo) * (b k ⬝ᵥ ψo) ^ 2 := by
          rw [← mul_sum, hβ1, mul_one]
      _ ≤ _ := sum_le_sum fun k _ => by
          rcases mul_eq_zero.mp (hβe k) with h | h
          · have : Eo = l k := by linarith
            rw [this]
            exact mul_le_mul_of_nonneg_left (hβ k) (he0 k).le
          · rw [h]; simpa using mul_nonneg (he0 k).le (hy0 k)
  -- lowest level
  have hl0e : level H 0 ≤ Ee := by
    have := level_zero_le hH ψe
    rwa [he.norm_one, he.eigen, dotProduct_smul, he.norm_one, smul_eq_mul, mul_one, mul_one] at this
  have low : Ee ≤ level H 0 ∨ Eo ≤ level H 0 := by
    have hc : 0 < Fintype.card ι := by omega
    have hs' : s = 1 ∨ s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hs' with h | h
    · subst h
      exact sector_le_level_zero hH hS hcomm hc he ho
    · subst h
      rw [neg_neg] at ho
      exact (sector_le_level_zero hH hS hcomm hc ho he).symm
  rcases le_or_gt (level H 0 + g) Eo with hcase | hcase
  · rcases low with h | h <;> linarith
  -- main case
  set i0 : Fin (Fintype.card ι) := ⟨0, by omega⟩ with hi0
  set i1 : Fin (Fintype.card ι) := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [hi0, hi1]
  have high : ∀ k, k ≠ i0 → k ≠ i1 → level H 0 + g ≤ l k := by
    intro k k0 k1
    refine hgap.trans (level_mono hH ?_ k.isLt)
    have a : k.val ≠ 0 := fun h => k0 (Fin.ext h)
    have b : k.val ≠ 1 := fun h => k1 (Fin.ext h)
    omega
  have two : ∀ F : Fin (Fintype.card ι) → ℝ, (∀ k, k ≠ i0 → k ≠ i1 → F k = 0) →
      ∑ k, F k = F i0 + F i1 := by
    intro F hF
    rw [← sum_pair h01]
    refine (sum_subset (subset_univ _) fun k _ hk => hF k ?_ ?_).symm
    · rintro rfl; simp at hk
    · rintro rfl; simp at hk
  have hy01 : 1 ≤ w i0 ⬝ᵥ w i0 + w i1 ⬝ᵥ w i1 := by
    rw [two _ fun k k0 k1 => ?_] at hβ1
    · linarith [hβ i0, hβ i1]
    · rcases mul_eq_zero.mp (hβe k) with h | h
      · have := high k k0 k1; linarith
      · rw [h]; norm_num
  have hxy : ∀ k, u k ⬝ᵥ u k + w k ⬝ᵥ w k = 1 := fun k => by rw [hx, hy]; ring
  have hx1 : ∀ k, u k ⬝ᵥ u k ≤ 1 := fun k => by linarith [hxy k, hy0 k]
  set R := Real.exp (-N * (level H 0 + g)) with hR
  have hA : ∑ k, e k * (u k ⬝ᵥ u k) ≤ Real.exp (-N * Ee) + Fintype.card ι * R := by
    calc ∑ k, e k * (u k ⬝ᵥ u k)
        ≤ ∑ k, ((if k = i0 ∨ k = i1 then Real.exp (-N * Ee) * (u k ⬝ᵥ u k) else 0) + R) := by
          refine sum_le_sum fun k _ => ?_
          split_ifs with h
          · linarith [hterm k, Real.exp_pos (-N * (level H 0 + g))]
          · push Not at h
            have h1 : e k ≤ R := Real.exp_le_exp.mpr (by nlinarith [high k h.1 h.2])
            have := mul_le_mul h1 (hx1 k) (hx0 k) (Real.exp_pos _).le
            linarith
      _ = Real.exp (-N * Ee) * (u i0 ⬝ᵥ u i0 + u i1 ⬝ᵥ u i1) + Fintype.card ι * R := by
          rw [sum_add_distrib, two _ fun k k0 k1 => by simp [k0, k1]]
          simp only [true_or, or_true, if_true, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have : u i0 ⬝ᵥ u i0 + u i1 ⬝ᵥ u i1 ≤ 1 := by linarith [hxy i0, hxy i1]
          nlinarith [Real.exp_pos (-N * Ee)]
  have hZ : e i0 ≤ (exp (-N • H)).trace := by
    rw [htr1]; exact single_le_sum (fun k _ => (he0 k).le) (mem_univ i0)
  have hR' : Fintype.card ι * R ≤ q / 2 * e i0 := by
    have : R = Real.exp (-(N * g)) * e i0 := by
      simp only [hR, hedef, hl, hi0]; rw [← Real.exp_add]; ring_nf
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN1 (he0 i0).le
  rw [htr2] at htr
  have h1 : q / 2 * e i0 ≤ Real.exp (-N * Ee) - Real.exp (-N * Eo) := by
    nlinarith [mul_le_mul_of_nonneg_left hZ hq.le]
  have h2 : Real.exp (-N * Ee) ≤ e i0 := Real.exp_le_exp.mpr (by
    simp only [hl, hi0]; nlinarith)
  have h3 : Real.exp (-N * Eo) = Real.exp (-N * Ee) * Real.exp (-(N * (Eo - Ee))) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : q / 2 * Real.exp (-N * Ee) ≤ Real.exp (-N * Ee) * (N * (Eo - Ee)) := by
    have h5 := Real.add_one_le_exp (-(N * (Eo - Ee)))
    rw [h3] at h1
    nlinarith [Real.exp_pos (-N * Ee)]
  have h6 : q / 2 ≤ N * (Eo - Ee) := by
    have := Real.exp_pos (-N * Ee)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

end Spec

end IsingRing

end RSpec

/-! ## Part 9: Change of basis: the chain in the `Z` basis and the generator in the `X` basis -/

section RBasis

open Finset Matrix
open NormedSpace (exp)
open scoped Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

open IsingSplitting

section Basis

variable {L : ℕ}

/-- `2^(L/2)` times the change of basis. -/
def Wh : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  Matrix.of fun σ τ => ∏ i, if σ i && τ i then -1 else 1

lemma zv_eq_z (σ : Fin L → Bool) (i : Fin L) : zv σ i = z σ i := rfl

lemma fl_eq (i : Fin L) (σ : Fin L → Bool) : fl i σ = flipAt i σ := rfl

lemma Wh_symm (σ τ : Fin L → Bool) : Wh σ τ = Wh τ σ := by
  simp only [Wh, of_apply, Bool.and_comm]

lemma Wh_fl (p : Fin L) (σ τ : Fin L → Bool) : Wh (fl p σ) τ = zv τ p * Wh σ τ := by
  simp only [Wh, of_apply]
  rw [← mul_prod_erase univ _ (mem_univ p),
    ← mul_prod_erase univ (fun i => if σ i && τ i then (-1 : ℝ) else 1) (mem_univ p), ← mul_assoc]
  congr 1
  · unfold zv fl
    rw [Function.update_self]
    cases σ p <;> cases τ p <;> simp
  · refine prod_congr rfl fun i hi => ?_
    unfold fl
    rw [Function.update_of_ne (ne_of_mem_erase hi)]

lemma Wh_flipAll (σ τ : Fin L → Bool) : Wh σ (flipAll τ) = (∏ i, zv σ i) * Wh σ τ := by
  simp only [Wh, of_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold zv flipAll
  cases σ i <;> cases τ i <;> simp

lemma Wh_mul_self : Wh (L := L) * Wh = ((2 : ℝ) ^ L) • 1 := by
  ext σ ρ
  rw [mul_apply]
  simp only [Wh, of_apply, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
    (fun i b => (if σ i && b then (-1 : ℝ) else 1) * if b && ρ i then -1 else 1)]
  have h : ∀ i, (∑ b : Bool, (if σ i && b then (-1 : ℝ) else 1) * if b && ρ i then -1 else 1)
      = if σ i = ρ i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases σ i <;> cases ρ i <;> norm_num
  simp_rw [h]
  rw [Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hσ : σ = ρ
  · subst hσ; simp
  · rw [if_neg hσ, mul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable [NeZero L]

/-- The profile as a function on the ring; the value at `0` makes the alternating sum vanish. -/
noncomputable def ringF (f : ℕ → ℝ) (r : Fin L) : ℝ :=
  if r = 0 then -∑ r ∈ univ.erase (0 : Fin L), par r * f (min r.val (L - r.val))
  else f (min r.val (L - r.val))

lemma ringF_sub (f : ℕ → ℝ) {i j : Fin L} (h : i ≠ j) : ringF f (j - i) = f (ringDist i j) := by
  unfold ringF
  rw [if_neg (sub_ne_zero.mpr h.symm), ringDist_eq]

lemma ringF_neg (f : ℕ → ℝ) (r : Fin L) : ringF f (-r) = ringF f r := by
  by_cases h : r = 0
  · rw [h, neg_zero]
  · have h1 : ringF f (r - 0) = f (ringDist 0 r) := ringF_sub f (Ne.symm h)
    have h2 : ringF f (0 - r) = f (ringDist r 0) := ringF_sub f h
    rw [sub_zero] at h1
    rw [zero_sub] at h2
    rw [h1, h2]
    unfold ringDist
    rw [Nat.dist_comm]

lemma ringF_alt (f : ℕ → ℝ) : ∑ r : Fin L, par r * ringF f r = 0 := by
  rw [← add_sum_erase univ _ (mem_univ (0 : Fin L))]
  have h0 : par (0 : Fin L) = 1 := by simp [par]
  have h1 : ∑ r ∈ univ.erase (0 : Fin L), par r * ringF f r
      = ∑ r ∈ univ.erase (0 : Fin L), par r * f (min r.val (L - r.val)) :=
    sum_congr rfl fun r hr => by
      unfold ringF; rw [if_neg (ne_of_mem_erase hr)]
  rw [h0, one_mul, h1]
  unfold ringF
  rw [if_pos rfl]
  ring

/-- Constant that comes from the diagonal terms `X_i² = 1`. -/
noncomputable def shiftC (lam : ℝ) (f : ℕ → ℝ) : ℝ := lam * (L * ringF (L := L) f 0)

lemma pot_zero (lam : ℝ) (f : ℕ → ℝ) (σ : Fin L → Bool) :
    pot lam (ringF f) 0 σ
      = lam * (∑ i, ∑ j, if i ≠ j then f (ringDist i j) * (z σ i * z σ j) else 0)
        + shiftC (L := L) lam f := by
  unfold pot shiftC
  rw [← mul_add]
  congr 1
  have h1 : (L : ℝ) * ringF (L := L) f 0 = ∑ i : Fin L, ∑ j : Fin L,
      if i = j then ringF (L := L) f 0 else 0 := by simp
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    have := z_mul_self σ i
    simp only [sub_self, Pi.zero_apply, add_zero, ne_eq, not_true_eq_false, if_false, if_true,
      zero_add, zv_eq_z]
    rw [mul_assoc, this, mul_one]
  · rw [← ringF_sub f h, ← ringF_neg f (j - i), neg_sub]
    simp only [Pi.zero_apply, add_zero, ne_eq, h, not_false_eq_true, if_true, if_false, zv_eq_z]
    ring

lemma Wh_mul_flip (σ τ : Fin L → Bool) (i j : Fin L) :
    ∑ ρ, Wh σ ρ * (if τ = flipAt i (flipAt j ρ) then (1 : ℝ) else 0)
      = z σ i * z σ j * Wh σ τ := by
  have e : ∀ ρ, (τ = flipAt i (flipAt j ρ)) ↔ ρ = fl i (fl j τ) := by
    intro ρ
    constructor
    · intro h; rw [h]; exact (fl2_invol i j ρ).symm
    · intro h; rw [h]; exact (fl2_invol i j τ).symm
  simp_rw [e]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [Wh_symm, Wh_fl, Wh_fl, Wh_symm τ σ, zv_eq_z, zv_eq_z]
  ring

/-- **Change of basis.** -/
theorem intertwine (lam : ℝ) (f : ℕ → ℝ) :
    Wh * (-(chainH (L := L) lam f) - shiftC (L := L) lam f • 1) = genR lam (ringF f) * Wh := by
  ext σ τ
  -- right-hand side
  have hr : (genR lam (ringF f) * Wh : Matrix (Fin L → Bool) (Fin L → Bool) ℝ) σ τ
      = (∑ j, z τ j * z τ (j + 1)) * Wh σ τ - pot lam (ringF f) 0 σ * Wh σ τ := by
    unfold genR
    rw [add_mul, Matrix.add_apply, diagonal_mul, neg_mul, ← sub_eq_add_neg]
    congr 1
    unfold bonds
    rw [Finset.sum_mul, Matrix.sum_apply, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_apply]
    simp only [fl2, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [Wh_fl, Wh_fl, zv_eq_z, zv_eq_z]
    ring
  -- left-hand side
  have hl : (Wh * (-(chainH (L := L) lam f) - shiftC (L := L) lam f • 1) :
      Matrix (Fin L → Bool) (Fin L → Bool) ℝ) σ τ
      = (∑ j, z τ j * z τ (j + 1)) * Wh σ τ
        - lam * (∑ i, ∑ j, if i ≠ j then f (ringDist i j) * (z σ i * z σ j) else 0) * Wh σ τ
        - shiftC (L := L) lam f * Wh σ τ := by
    rw [mul_sub, Matrix.sub_apply, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [mul_apply]
    have h1 : ∀ ρ, Wh σ ρ * (-(chainH (L := L) lam f)) ρ τ
        = (if ρ = τ then Wh σ ρ * ∑ j, z ρ j * z ρ (j + 1) else 0)
          - lam * ∑ i, ∑ j, if i ≠ j then f (ringDist i j) *
              (Wh σ ρ * (if τ = flipAt i (flipAt j ρ) then (1 : ℝ) else 0)) else 0 := by
      intro ρ
      have h2 : ∀ i j, (if i ≠ j then f (ringDist i j) *
              (Wh σ ρ * (if τ = flipAt i (flipAt j ρ) then (1 : ℝ) else 0)) else 0)
          = Wh σ ρ * if i ≠ j ∧ τ = flipAt i (flipAt j ρ) then f (ringDist i j) else 0 := by
        intro i j
        by_cases h3 : i ≠ j <;> by_cases h4 : τ = flipAt i (flipAt j ρ) <;> simp [h3, h4, mul_comm]
      simp_rw [h2, ← mul_sum]
      simp only [Matrix.neg_apply, chainH, of_apply]
      split_ifs <;> ring
    simp_rw [h1]
    rw [sum_sub_distrib, sum_ite_eq' univ τ (fun ρ => Wh σ ρ * ∑ j, z ρ j * z ρ (j + 1)),
      if_pos (mem_univ _), mul_comm, ← mul_sum, mul_assoc]
    congr 2
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i ≠ j
    · simp only [if_pos h]
      rw [← mul_sum, Wh_mul_flip]; ring
    · simp only [if_neg h]; simp
  rw [hl, hr, pot_zero]
  ring

/-- Consequence for the partition functions. -/
lemma exp_intertwine (lam : ℝ) (f : ℕ → ℝ) (N : ℝ) :
    Wh * exp (-N • chainH (L := L) lam f)
      = Real.exp (N * shiftC (L := L) lam f) • (exp (N • genR lam (ringF f)) * Wh) := by
  have h1 := intertwine (L := L) lam f
  set A := -(chainH (L := L) lam f) - shiftC (L := L) lam f • (1 : Matrix _ _ ℝ) with hA
  have h2 : SemiconjBy (Wh (L := L)) (N • A) (N • genR lam (ringF f)) := by
    show Wh * (N • A) = (N • genR lam (ringF f)) * Wh
    rw [mul_smul_comm, h1, smul_mul_assoc]
  have h3 : Wh * exp (N • A) = exp (N • genR lam (ringF f)) * Wh := by
    open scoped Matrix.Norms.Operator in
    exact h2.exp_right
  have h4 : -N • chainH (L := L) lam f
      = (N * shiftC (L := L) lam f) • (1 : Matrix _ _ ℝ) + N • A := by
    rw [hA, smul_sub, smul_smul, neg_smul, smul_neg]; abel
  rw [h4, exp_smul_one_addR, mul_smul_comm, h3]

lemma trace_conj {A B : Matrix (Fin L → Bool) (Fin L → Bool) ℝ} (h : Wh * A = B * Wh) :
    A.trace = B.trace := by
  have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
  have h1 : (Wh * (Wh * A)).trace = (2 : ℝ) ^ L * A.trace := by
    rw [← mul_assoc, Wh_mul_self, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  rw [h, trace_mul_comm, mul_assoc, Wh_mul_self, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul] at h1
  exact (mul_left_cancel₀ h2 h1).symm

lemma trace_chain (lam : ℝ) (f : ℕ → ℝ) (N : ℝ) :
    (exp (-N • chainH (L := L) lam f)).trace
      = Real.exp (N * shiftC (L := L) lam f) * Zr lam (ringF (L := L) f) N := by
  have h := trace_conj (L := L) (A := exp (-N • chainH (L := L) lam f))
    (B := Real.exp (N * shiftC (L := L) lam f) • exp (N • genR lam (ringF f)))
    (by rw [exp_intertwine, smul_mul_assoc])
  rw [h, trace_smul, smul_eq_mul]; rfl

lemma Wh_permM : Wh (L := L) * permM flipAll = (diagonal fun σ => ∏ i, zv σ i) * Wh := by
  ext σ τ
  rw [diagonal_mul, mul_apply]
  have e : ∀ ρ : Fin L → Bool, (τ = flipAll ρ) ↔ ρ = flipAll τ := fun ρ =>
    ⟨fun h => by rw [h, flipAll_flipAll], fun h => by rw [h, flipAll_flipAll]⟩
  simp only [permM, of_apply, e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  exact Wh_flipAll σ τ

lemma trace_parity (lam : ℝ) (f : ℕ → ℝ) (N : ℝ) :
    (permM flipAll * exp (-N • chainH (L := L) lam f)).trace
      = Real.exp (N * shiftC (L := L) lam f)
        * ((diagonal fun σ : Fin L → Bool => ∏ i, zv σ i) * exp (N • genR lam (ringF f))).trace := by
  have h := trace_conj (L := L) (A := permM flipAll * exp (-N • chainH (L := L) lam f))
    (B := Real.exp (N * shiftC (L := L) lam f) •
      ((diagonal fun σ : Fin L → Bool => ∏ i, zv σ i) * exp (N • genR lam (ringF f))))
    (by rw [← mul_assoc, Wh_permM, mul_assoc, exp_intertwine, mul_smul_comm, smul_mul_assoc,
          mul_assoc])
  rw [h, trace_smul, smul_eq_mul]

/-- A quarter turn of all spins is the parity, up to the sign `(-1)^(L/2)`. -/
lemma phase_quarter {m : ℕ} (hL : L = 2 * (m + 1)) :
    phase (fun _ : Fin L => Real.pi / 2)
      = (diagonal fun σ : Fin L → Bool => (-1) ^ (m + 1) * ∏ i, zv σ i).map (algebraMap ℝ ℂ) := by
  unfold phase
  rw [diagonal_map (by simp)]
  congr 1
  funext σ
  have h1 : ∀ j, Complex.exp (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) * (zv σ j : ℂ)))
      = Complex.I * (zv σ j : ℂ) := by
    intro j
    unfold zv
    cases σ j
    · simp only [Bool.false_eq_true, if_false, Complex.ofReal_one, mul_one]
      push_cast
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    · simp only [if_true]
      push_cast
      rw [show Complex.I * ((Real.pi : ℂ) / 2 * -1) = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
  rw [mul_sum, Complex.exp_sum]
  simp_rw [h1]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp only [map_mul, map_pow, map_neg, map_one, map_prod]
  congr 1
  rw [hL, pow_mul, Complex.I_sq]

/-- **Theorem 1 for the chain in the `Z` basis.** -/
theorem trace_bound {m : ℕ} (hL : L = 2 * (m + 1)) {lam : ℝ} (hlam : 0 ≤ lam) (f : ℕ → ℝ)
    (hK : (cross (m := m) (ringF (L := L) f)).PosSemidef) {N : ℝ} (hN : 1 / 20 ≤ N)
    (hx : 57 ≤ xpar lam (ringF (L := L) f)) :
    Real.exp (-(6.67 * L / Real.sqrt (xpar lam (ringF (L := L) f))))
        * (exp (-N • chainH (L := L) lam f)).trace
      ≤ (-1) ^ (m + 1) * (permM flipAll * exp (-N • chainH (L := L) lam f)).trace := by
  have H : Ring L m lam (ringF (L := L) f) := ⟨hL, hlam, ringF_neg f, hK⟩
  obtain ⟨h0, h1⟩ := lower_bound H (ringF_alt f) hN hx
  have e : Zf lam (ringF (L := L) f) (fun _ => Real.pi / 2) 0 0 0 N
      = (((-1) ^ (m + 1) * ((diagonal fun σ : Fin L → Bool => ∏ i, zv σ i)
          * exp (N • genR lam (ringF f))).trace : ℝ) : ℂ) := by
    unfold Zf
    have h2 : exp (((0 : ℝ) : ℂ) • gen lam (ringF (L := L) f) 0 0) = 1 := by
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    rw [h2, phase_quarter hL, mul_one, smul_gen_zero, exp_map_real, ← Matrix.map_mul]
    have : (diagonal fun σ : Fin L → Bool => (-1 : ℝ) ^ (m + 1) * ∏ i, zv σ i)
        = (-1 : ℝ) ^ (m + 1) • diagonal fun σ : Fin L → Bool => ∏ i, zv σ i := by
      rw [← diagonal_smul]; rfl
    have h3 : ∀ (c : ℝ) (X : Matrix (Fin L → Bool) (Fin L → Bool) ℝ),
        ((c • X).map (algebraMap ℝ ℂ)).trace = ((c * X.trace : ℝ) : ℂ) := by
      intro c X
      simp [Matrix.trace, mul_sum]
    rw [this, smul_mul_assoc, h3]
  rw [e] at h0 h1
  have h0' : (0 : ℝ) ≤ (-1) ^ (m + 1) * ((diagonal fun σ : Fin L → Bool => ∏ i, zv σ i)
          * exp (N • genR lam (ringF f))).trace := by exact_mod_cast h0
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0'] at h1
  rw [trace_chain, trace_parity]
  have hE := Real.exp_pos (N * shiftC (L := L) lam f)
  nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]

end Basis

end IsingRing

end RBasis

/-! ## Part 10: Theorem R: the finite-size statement, and the ring with chord distance -/

section RFinal

open Finset Matrix
open NormedSpace (exp)
open scoped Fin.CommRing

set_option linter.unusedSectionVars false

namespace IsingRing

open IsingSplitting

/-! ### The finite-size statement -/

/-- `K_ik = f(i+k+1)`, `0 ≤ i, k < M`, with `f` read as a function of the ring distance. -/
def couplingK (M : ℕ) (f : ℕ → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i k => f (min (i + k + 1 : ℕ) (2 * M - (i + k + 1)))

/-- `x = 2 λ ∑_{r odd} f(r)`, `r` over the odd numbers in `1..L-1`, `L = 2M`. -/
def xodd (M : ℕ) (lam : ℝ) (f : ℕ → ℝ) : ℝ :=
  2 * lam * ∑ k ∈ range M, f (min (2 * k + 1) (2 * M - (2 * k + 1)))

lemma sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    ∑ v ∈ range (2 * n), g v = ∑ k ∈ range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma xpar_eq (m : ℕ) (lam : ℝ) (f : ℕ → ℝ) :
    xpar lam (ringF (L := 2 * (m + 1)) f) = xodd (m + 1) lam f := by
  unfold xpar xodd
  have h1 : ∑ r : Fin (2 * (m + 1)), ringF f r
      = ∑ r : Fin (2 * (m + 1)), (1 - par r) * ringF f r := by
    simp_rw [sub_mul, one_mul]
    rw [sum_sub_distrib, ringF_alt, sub_zero]
  set c := ringF (L := 2 * (m + 1)) f 0 with hc
  set G : ℕ → ℝ := fun v => (1 - (-1) ^ v) *
    (if v = 0 then c else f (min v (2 * (m + 1) - v))) with hG
  have h2 : ∀ r : Fin (2 * (m + 1)), (1 - par r) * ringF f r = G r.val := by
    intro r
    simp only [hG, par]
    congr 1
    by_cases h : r = 0
    · subst h; simp [hc]
    · have : r.val ≠ 0 := fun h' => h (Fin.ext h')
      rw [if_neg this]
      unfold ringF; rw [if_neg h]
  rw [h1]
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range G, sum_range_two_mul]
  have h3 : ∀ k, G (2 * k) + G (2 * k + 1)
      = 2 * f (min (2 * k + 1) (2 * (m + 1) - (2 * k + 1))) := by
    intro k
    simp only [hG]
    rw [if_neg (by omega : 2 * k + 1 ≠ 0), pow_succ, pow_mul]
    norm_num
  simp_rw [h3, ← mul_sum]
  ring

lemma cross_eq (m : ℕ) (f : ℕ → ℝ) :
    cross (m := m) (ringF (L := 2 * (m + 1)) f) = couplingK (m + 1) f := by
  ext i k
  simp only [cross, couplingK, of_apply]
  have h1 : (((i : ℕ) : Fin (2 * (m + 1))) + ((k : ℕ) : Fin (2 * (m + 1))) + 1)
      = ((i.val + k.val + 1 : ℕ) : Fin (2 * (m + 1))) := by push_cast; ring
  have hv : (((i.val + k.val + 1 : ℕ) : Fin (2 * (m + 1)))).val = i.val + k.val + 1 := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  unfold ringF
  rw [if_neg, hv]
  intro h
  rw [h] at hv
  simp at hv

/-- Both sectors have a lowest state, so the statements below are about existing objects. -/
theorem exists_sector_states (M : ℕ) [NeZero M] (f : ℕ → ℝ) (lam : ℝ) :
    ∃ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH (L := 2 * M) lam f) flipAll 1 Ep ψp ∧
      IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-1) Em ψm := by
  have h := fun s hne => exists_sectorLowest (chainH (L := 2 * M) lam f) flipAll
    (chainH_symm lam f) flipAll_flipAll (chainH_flipAll lam f) s hne
  obtain ⟨Ep, ψp, hp⟩ := h 1 ⟨fun _ => 1, fun h0 => by simpa using congrFun h0 fun _ => false,
    fun _ => by simp⟩
  obtain ⟨Em, ψm, hm⟩ := h (-1) ⟨fun σ => z σ 0, fun h0 => by
    simpa [z] using congrFun h0 fun _ => false, fun σ => by simp [z_flipAll]⟩
  exact ⟨Ep, Em, ψp, ψm, hp, hm⟩

/-- **The trace of the parity.** Ring of `L = 2M` spins, coupling `f` of the ring distance, with
`K = (f(i+k+1))` positive semidefinite and `x ≥ 57`. For `N ≥ 1/20`,
`(-1)^M Tr (S e^{-NH}) ≥ exp(-6.67 L/√x) Tr e^{-NH}`. No gap is assumed. -/
theorem theoremR_trace (M : ℕ) [NeZero M] (f : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hK : (couplingK M f).PosSemidef) (hx : 57 ≤ xodd M lam f) (N : ℝ) (hN : 1 / 20 ≤ N) :
    Real.exp (-(6.67 * (2 * M : ℕ) / Real.sqrt (xodd M lam f)))
        * (exp (-N • chainH (L := 2 * M) lam f)).trace
      ≤ (-1) ^ M * (permM flipAll * exp (-N • chainH (L := 2 * M) lam f)).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := NeZero.ne M; omega⟩
  have ht := trace_bound (L := 2 * (m + 1)) (m := m) rfl hlam f (by rw [cross_eq]; exact hK)
    (N := N) hN (by rw [xpar_eq]; exact hx)
  rwa [xpar_eq] at ht

/-- **Theorem R, finite size.** Ring of `L = 2M` spins, coupling `f` of the ring distance, with
`K = (f(i+k+1))` positive semidefinite and `x ≥ 57`. If the third eigenvalue is at least `g` above
the lowest one, then `(-1)^M (E₋ - E₊) ≥ exp(-6.67 L/√x) / (2N)`. -/
theorem theoremR_finite (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (lam g : ℝ) (hlam : 0 ≤ lam)
    (hg : 0 < g) (hK : (couplingK M f).PosSemidef) (hx : 57 ≤ xodd M lam f)
    (hgap : level (chainH (L := 2 * M) lam f) 0 + g ≤ level (chainH (L := 2 * M) lam f) 2)
    (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ)
    (hp : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll 1 Ep ψp)
    (hm : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-1) Em ψm) (N : ℝ)
    (hN1 : 1 ≤ N) (hN : (2 * M : ℕ) * Real.log 2 + Real.log 2
      + 6.67 * (2 * M : ℕ) / Real.sqrt (xodd M lam f) ≤ N * g) :
    Real.exp (-(6.67 * (2 * M : ℕ) / Real.sqrt (xodd M lam f))) / (2 * N)
      ≤ (-1) ^ M * (Em - Ep) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  set H := chainH (L := 2 * (m + 1)) lam f with hH
  set y := 6.67 * ((2 * (m + 1) : ℕ) : ℝ) / Real.sqrt (xodd (m + 1) lam f) with hy
  have hy0 : 0 ≤ y := by positivity
  set q := Real.exp (-y) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hN0 : 0 < N := by linarith
  have ht := trace_bound (L := 2 * (m + 1)) (m := m) rfl hlam f (by rw [cross_eq]; exact hK)
    (N := N) (by linarith) (by rw [xpar_eq]; exact hx)
  rw [xpar_eq, ← hH, ← hy, ← hq] at ht
  have hl2 := Real.log_two_gt_d9
  have hcard : Fintype.card (Fin (2 * (m + 1)) → Bool) = 2 ^ (2 * (m + 1)) := by simp
  have hc3 : 2 < Fintype.card (Fin (2 * (m + 1)) → Bool) := by
    rw [hcard]
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * (m + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : (0 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have c1 : (Fintype.card (Fin (2 * (m + 1)) → Bool) : ℝ) * Real.exp (-(N * g)) ≤ q / 2 := by
    have e1 : (Fintype.card (Fin (2 * (m + 1)) → Bool) : ℝ)
        = Real.exp ((2 * (m + 1) : ℕ) * Real.log 2) := by
      rw [hcard, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      push_cast; rfl
    have e2 : q / 2 = Real.exp (-y - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e1, e2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have c2 : q / (2 * N) ≤ g := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * (m + 1))
    nlinarith
  have hs : ((-1 : ℝ) ^ (m + 1)) = 1 ∨ ((-1 : ℝ) ^ (m + 1)) = -1 := neg_one_pow_eq_or ℝ _
  have main := fun (s Ee Eo : ℝ) (ψe ψo) (hs : s ^ 2 = 1)
      (he : IsSectorLowest H flipAll s Ee ψe) (ho : IsSectorLowest H flipAll (-s) Eo ψo) h =>
    splitting_of_trace (chainH_isHermitian lam f) flipAll_flipAll (chainH_flipAll lam f) hc3 hg
      hgap hs he ho hN0 hq0 h c1 c2
  rcases hs with h | h
  · rw [h] at ht ⊢
    have := main 1 Ep Em ψp ψm (by norm_num) hp hm ht
    linarith
  · rw [h] at ht ⊢
    have := main (-1) Em Ep ψm ψp (by norm_num) hm (by rwa [neg_neg]) ht
    linarith

/-! ### The chord distance -/

/-- `f(r) = ((L/π) sin(π r/L))^(-α)`. -/
noncomputable def chord (L : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  ((L : ℝ) / Real.pi * Real.sin (Real.pi * r / L)) ^ (-α)

lemma chord_symm {L r : ℕ} (hL : 0 < L) (hr : r ≤ L) (α : ℝ) :
    chord L α (L - r) = chord L α r := by
  unfold chord
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have : Real.pi * ((L - r : ℕ) : ℝ) / L = Real.pi - Real.pi * r / L := by
    rw [Nat.cast_sub hr]; field_simp
  rw [this, Real.sin_pi_sub]

lemma chord_min {L r : ℕ} (hL : 0 < L) (hr : r ≤ L) (α : ℝ) :
    chord L α (min r (L - r)) = chord L α r := by
  rcases min_choice r (L - r) with h | h
  · rw [h]
  · rw [h, chord_symm hL hr]

/-- The chord is not longer than the arc. -/
lemma chord_ge {L r : ℕ} (h1 : 1 ≤ r) (h2 : r < L) {α : ℝ} (hα : 0 ≤ α) :
    (r : ℝ) ^ (-α) ≤ chord L α r := by
  unfold chord
  have hr : (0 : ℝ) < r := by exact_mod_cast h1
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpi := Real.pi_pos
  have h0 : 0 < Real.pi * r / L := by positivity
  have h3 : Real.pi * r / L < Real.pi := by
    rw [div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h2) hpi
  refine Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi h0 h3))
    ?_ (by linarith)
  calc (L : ℝ) / Real.pi * Real.sin (Real.pi * r / L) ≤ L / Real.pi * (Real.pi * r / L) :=
        mul_le_mul_of_nonneg_left (Real.sin_le h0.le) (by positivity)
    _ = r := by field_simp

lemma multichoose_nonneg {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 ≤ Ring.choose (α + n - 1) n := by
  have h1 : Ring.choose (α + n - 1) n = Ring.multichoose α n := by
    unfold Ring.choose; congr 1; ring
  rw [h1]
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer α n
  rw [Polynomial.ascPochhammer_smeval_eq_eval] at h2
  have h3 := ascPochhammer_pos n α hα
  rw [nsmul_eq_mul] at h2
  have h4 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  by_contra hneg
  push Not at hneg
  nlinarith [mul_neg_of_pos_of_neg h4 hneg]

lemma hasSum_one_sub {α : ℝ} {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => Ring.choose (α + n - 1) n * z ^ n) ((1 - z) ^ (-α)) := by
  have hz' : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast (show ‖z‖₊ < 1 from by rw [← NNReal.coe_lt_coe]; simpa using hz)
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero α).hasSum hz'
  have hpos : 0 ≤ 1 - z := by linarith [(abs_lt.mp hz).2]
  rw [zero_add, one_div, ← Real.rpow_neg hpos] at h
  have e : (fun n : ℕ => Ring.choose (α + n - 1) n * z ^ n)
      = fun n => (FormalMultilinearSeries.ofScalars ℝ
          (fun n : ℕ => Ring.choose (α + n - 1) n) n) fun _ => z := by
    funext n
    simp [FormalMultilinearSeries.ofScalars, mul_comm]
  rw [e]
  exact h

/-- `(1 - t_i t_k)^(-α)` is positive semidefinite. -/
lemma psd_one_sub {ι : Type*} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, |t i| < 1) {α : ℝ} (hα : 0 < α) :
    (Matrix.of fun i k => (1 - t i * t k) ^ (-α)).PosSemidef := by
  have htt : ∀ i k, |t i * t k| < 1 := fun i k => by
    rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (ht i) (ht k).le
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i k; simp [conjTranspose_apply, mul_comm], fun v => ?_⟩
  have h1 : HasSum (fun n : ℕ => ∑ i, ∑ k, v i * (Ring.choose (α + n - 1) n * (t i * t k) ^ n) * v k)
      (∑ i, ∑ k, v i * (1 - t i * t k) ^ (-α) * v k) :=
    hasSum_sum fun i _ => hasSum_sum fun k _ =>
      ((hasSum_one_sub (htt i k)).mul_left (v i)).mul_right (v k)
  have h2 : ∀ n : ℕ, 0 ≤ ∑ i, ∑ k, v i * (Ring.choose (α + n - 1) n * (t i * t k) ^ n) * v k := by
    intro n
    have : ∑ i, ∑ k, v i * (Ring.choose (α + n - 1) n * (t i * t k) ^ n) * v k
        = Ring.choose (α + n - 1) n * (∑ i, v i * t i ^ n) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
    rw [this]
    exact mul_nonneg (multichoose_nonneg hα n) (sq_nonneg _)
  have h3 := h1.nonneg h2
  have h4 : star v ⬝ᵥ ((Matrix.of fun i k => (1 - t i * t k) ^ (-α)) *ᵥ v)
      = ∑ i, ∑ k, v i * (1 - t i * t k) ^ (-α) * v k := by
    simp only [star_trivial, dotProduct, mulVec, of_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h4]
  exact h3

/-- **Hypothesis (K) for the chord distance.** -/
theorem chord_psd (M : ℕ) [NeZero M] {α : ℝ} (hα : 0 < α) :
    (couplingK M (chord (2 * M) α)).PosSemidef := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  set y : Fin M → ℝ := fun i => Real.pi / 4 - Real.pi * (2 * i + 1) / (4 * M) with hy
  have hylo : ∀ i, -(Real.pi / 4) < y i := fun i => by
    have h1 : (i : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    have h2 : Real.pi * (2 * i + 1) / (4 * M) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [hy]; linarith
  have hyhi : ∀ i, y i < Real.pi / 4 := fun i => by
    have : 0 < Real.pi * (2 * (i : ℝ) + 1) / (4 * M) := by positivity
    simp only [hy]; linarith
  have hcos : ∀ i, 0 < Real.cos (y i) := fun i =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hylo i], by linarith [hyhi i]⟩
  have htan : ∀ i, |Real.tan (y i)| < 1 := fun i => by
    rw [abs_lt]
    constructor
    · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := -(Real.pi / 4)) (y := y i)
        (by linarith) (by linarith [hyhi i]) (hylo i)
      rwa [Real.tan_neg, Real.tan_pi_div_four] at this
    · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := y i) (y := Real.pi / 4)
        (by linarith [hylo i]) (by linarith) (hyhi i)
      rwa [Real.tan_pi_div_four] at this
  set c : ℝ := (((2 * M : ℕ) : ℝ) / Real.pi) ^ (-α) with hc
  have hc0 : 0 ≤ c := by positivity
  have key : couplingK M (chord (2 * M) α)
      = c • ((diagonal fun i => Real.cos (y i) ^ (-α))
          * (Matrix.of fun i k => (1 - Real.tan (y i) * Real.tan (y k)) ^ (-α))
          * (diagonal fun i => Real.cos (y i) ^ (-α))ᴴ) := by
    ext i k
    have h1 : (0 : ℝ) < 1 - Real.tan (y i) * Real.tan (y k) := by
      have : |Real.tan (y i) * Real.tan (y k)| < 1 := by
        rw [abs_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (htan i) (htan k).le
      linarith [(abs_lt.mp this).2]
    have h2 : Real.sin (Real.pi * ((i.val + k.val + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
        = Real.cos (y i) * Real.cos (y k) * (1 - Real.tan (y i) * Real.tan (y k)) := by
      have e : Real.pi * ((i.val + k.val + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)
          = Real.pi / 2 - (y i + y k) := by
        simp only [hy]; push_cast; field_simp; ring
      rw [e, Real.sin_pi_div_two_sub, Real.cos_add, Real.tan_eq_sin_div_cos,
        Real.tan_eq_sin_div_cos]
      have := (hcos i).ne'; have := (hcos k).ne'
      field_simp
    rw [diagonal_conjTranspose, Matrix.smul_apply, mul_diagonal, diagonal_mul]
    simp only [couplingK, of_apply, smul_eq_mul, Pi.star_apply, star_trivial]
    rw [chord_min (by omega) (by omega)]
    unfold chord
    rw [h2, Real.mul_rpow (by positivity) (by have := hcos i; have := hcos k; positivity),
      Real.mul_rpow (by have := hcos i; have := hcos k; positivity) h1.le,
      Real.mul_rpow (hcos i).le (hcos k).le]
    ring
  rw [key]
  exact ((psd_one_sub htan hα).mul_mul_conjTranspose_same _).smul hc0

/-! ### Size of `x` and the final statements -/

lemma xodd_chord (M : ℕ) (hM : 0 < M) (lam α : ℝ) :
    xodd M lam (chord (2 * M) α) = 2 * lam * ∑ k ∈ range M, chord (2 * M) α (2 * k + 1) := by
  unfold xodd
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  exact chord_min (by omega) (by omega) α

/-- `x ≥ λ L^(1-α)`. -/
lemma xodd_ge_rpow (M : ℕ) (hM : 0 < M) {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    lam * ((2 * M : ℕ) : ℝ) ^ (1 - α) ≤ xodd M lam (chord (2 * M) α) := by
  rw [xodd_chord M hM]
  have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have h1 : (M : ℝ) * ((2 * M : ℕ) : ℝ) ^ (-α)
      ≤ ∑ k ∈ range M, chord (2 * M) α (2 * k + 1) := by
    calc (M : ℝ) * ((2 * M : ℕ) : ℝ) ^ (-α) = ∑ _k ∈ range M, ((2 * M : ℕ) : ℝ) ^ (-α) := by simp
      _ ≤ _ := sum_le_sum fun k hk => by
          rw [mem_range] at hk
          refine le_trans ?_ (chord_ge (by omega) (by omega) hα)
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * M)) (by linarith)
  have h2 : ((2 * M : ℕ) : ℝ) ^ (1 - α) = 2 * (M * ((2 * M : ℕ) : ℝ) ^ (-α)) := by
    rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]; push_cast; ring
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hlam]

/-- `x ≥ λ log L` for `α = 1`. -/
lemma xodd_ge_log (M : ℕ) (hM : 0 < M) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * Real.log ((2 * M : ℕ) : ℝ) ≤ xodd M lam (chord (2 * M) 1) := by
  rw [xodd_chord M hM]
  have hL : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have h1 : Real.log ((2 * M : ℕ) : ℝ) ≤ ((harmonic (2 * M) : ℚ) : ℝ) :=
    (Real.log_le_log hL (by push_cast; linarith)).trans (log_add_one_le_harmonic (2 * M))
  have h2 : ((harmonic (2 * M) : ℚ) : ℝ) ≤ 2 * ∑ k ∈ range M, chord (2 * M) 1 (2 * k + 1) := by
    unfold harmonic
    push_cast
    rw [sum_range_two_mul (fun v => ((v : ℝ) + 1)⁻¹), mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have h3 := chord_ge (L := 2 * M) (r := 2 * k + 1) (by omega) (by omega) (α := 1) zero_le_one
    rw [Real.rpow_neg_one] at h3
    have h4 : (((2 * k + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ (((2 * k + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h5 : (((2 * k : ℕ) : ℝ) + 1)⁻¹ = (((2 * k + 1 : ℕ) : ℝ))⁻¹ := by push_cast; rfl
    push_cast at h3 h4 h5 ⊢
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hlam]

lemma prefactor {g c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → 2 + 6 * L / g ≤ Real.exp (c * Real.sqrt L) := by
  refine ⟨max 1 (24 * (2 + 6 / g) / c ^ 4), fun L hL => ?_⟩
  have h1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have h2 : 24 * (2 + 6 / g) / c ^ 4 ≤ L := le_trans (le_max_right _ _) hL
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 := Real.pow_div_factorial_le_exp (c * Real.sqrt L) (by positivity) 4
  have h4 : (c * Real.sqrt L) ^ 4 = c ^ 4 * L ^ 2 := by
    rw [mul_pow, show Real.sqrt L ^ 4 = (Real.sqrt L ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)]
  rw [h4] at h3
  have h5 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h5] at h3
  refine le_trans ?_ h3
  rw [le_div_iff₀ (by norm_num)]
  have h6 : 6 * L / g = 6 / g * L := by ring
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ L)]

/-- The finite-size theorem with the prefactor absorbed. -/
lemma assemble (M : ℕ) [NeZero M] (hM : 2 ≤ M) (f : ℕ → ℝ) (lam g : ℝ) (hlam : 0 ≤ lam)
    (hg : 0 < g) (hK : (couplingK M f).PosSemidef) (hx : 57 ≤ xodd M lam f)
    (hgap : level (chainH (L := 2 * M) lam f) 0 + g ≤ level (chainH (L := 2 * M) lam f) 2)
    (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ)
    (hp : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll 1 Ep ψp)
    (hm : IsSectorLowest (chainH (L := 2 * M) lam f) flipAll (-1) Em ψm) (Y : ℝ)
    (hY : ((2 * M : ℕ) : ℝ) / Real.sqrt (xodd M lam f) ≤ Y)
    (hpre : 2 + 6 * ((2 * M : ℕ) : ℝ) / g ≤ Real.exp (0.33 * Y)) :
    Real.exp (-(7 * Y)) ≤ (-1) ^ M * (Em - Ep) := by
  set L : ℝ := ((2 * M : ℕ) : ℝ) with hLdef
  have hL : 4 ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 4 ≤ 2 * M)
  have hsq : 7.5 ≤ Real.sqrt (xodd M lam f) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs0 : 0 < Real.sqrt (xodd M lam f) := by linarith
  have hy : 6.67 * L / Real.sqrt (xodd M lam f) ≤ 0.9 * L := by
    rw [div_le_iff₀ hs0]; nlinarith
  have hl2 := Real.log_two_lt_d9
  have h := theoremR_finite M hM f lam g hlam hg hK hx hgap Ep Em ψp ψm hp hm (1 + 3 * L / g)
    (by have : 0 ≤ 3 * L / g := by positivity
        linarith)
    (by have : (1 + 3 * L / g) * g = g + 3 * L := by field_simp
        rw [this]; nlinarith)
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  have e1 : 2 * (1 + 3 * L / g) = 2 + 6 * L / g := by ring
  rw [e1]
  calc Real.exp (-(7 * Y)) * (2 + 6 * L / g) ≤ Real.exp (-(7 * Y)) * Real.exp (0.33 * Y) :=
        mul_le_mul_of_nonneg_left hpre (Real.exp_pos _).le
    _ = Real.exp (-(6.67 * Y)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : 6.67 * L / Real.sqrt (xodd M lam f) = 6.67 * (L / Real.sqrt (xodd M lam f)) := by
          ring
        rw [this]; linarith

/-- **Theorem R, `0 < α < 1`.** Ring of `L = 2M` spins with coupling `(chord distance)^(-α)`, any
`λ > 0`. If the third eigenvalue stays at least `g` above the lowest one, then for all large `M`
`(-1)^M (E₋ - E₊) ≥ exp(-7 L^((1+α)/2) / √λ)`. -/
theorem theoremR_powerLaw (α lam g : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (hg : 0 < g) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      level (chainH (L := 2 * M) lam (chord (2 * M) α)) 0 + g
        ≤ level (chainH (L := 2 * M) lam (chord (2 * M) α)) 2 →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam (chord (2 * M) α)) flipAll (-1) Em ψm →
      Real.exp (-(7 * ((2 * M : ℕ) : ℝ) ^ ((1 + α) / 2) / Real.sqrt lam))
        ≤ (-1) ^ M * (Em - Ep) := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  obtain ⟨L₁, h1⟩ := prefactor (g := g) (c := 0.33 / Real.sqrt lam) (by positivity)
  obtain ⟨L₂, h2⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - α)).eventually_ge_atTop (57 / lam))
  refine ⟨max 2 (max ⌈L₁⌉₊ ⌈L₂⌉₊), fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMr : ∀ x : ℝ, ⌈x⌉₊ ≤ M → x ≤ ((2 * M : ℕ) : ℝ) := fun x hx => by
    refine (Nat.le_ceil x).trans ?_
    exact_mod_cast (by omega : ⌈x⌉₊ ≤ 2 * M)
  have hL1 := hMr L₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have hL2 := hMr L₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  set L : ℝ := ((2 * M : ℕ) : ℝ) with hLdef
  have hL : 1 ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 1 ≤ 2 * M)
  have hL0 : 0 < L := by linarith
  have hx1 := xodd_ge_rpow M (by omega) hlam.le hα0.le
  rw [← hLdef] at hx1
  have hx : 57 ≤ xodd M lam (chord (2 * M) α) := by
    have := h2 L hL2
    rw [div_le_iff₀ hlam] at this
    linarith
  have hY : L / Real.sqrt (xodd M lam (chord (2 * M) α)) ≤ L ^ ((1 + α) / 2) / Real.sqrt lam := by
    have e1 : Real.sqrt (lam * L ^ (1 - α)) = Real.sqrt lam * L ^ ((1 - α) / 2) := by
      rw [Real.sqrt_mul hlam.le, Real.sqrt_eq_rpow (L ^ (1 - α)), ← Real.rpow_mul hL0.le]
      congr 2; ring
    have e2 : L = L ^ ((1 + α) / 2) * L ^ ((1 - α) / 2) := by
      rw [← Real.rpow_add hL0]
      rw [show (1 + α) / 2 + (1 - α) / 2 = 1 by ring, Real.rpow_one]
    calc L / Real.sqrt (xodd M lam (chord (2 * M) α)) ≤ L / Real.sqrt (lam * L ^ (1 - α)) :=
          div_le_div_of_nonneg_left hL0.le (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt hx1)
      _ = L ^ ((1 + α) / 2) / Real.sqrt lam := by
          rw [e1]
          nth_rewrite 1 [e2]
          have : L ^ ((1 - α) / 2) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
          field_simp
  have := assemble M hM2 _ lam g hlam.le hg (chord_psd M hα0) hx hgap Ep Em ψp ψm hp hm _ hY ?_
  · convert this using 3
    ring
  · refine (h1 L hL1).trans (Real.exp_le_exp.mpr ?_)
    have h3 : Real.sqrt L ≤ L ^ ((1 + α) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    calc 0.33 / Real.sqrt lam * Real.sqrt L ≤ 0.33 / Real.sqrt lam * L ^ ((1 + α) / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

/-- **Theorem R, `α = 1`.** `(-1)^M (E₋ - E₊) ≥ exp(-7 L / √(λ log L))`. -/
theorem theoremR_alphaOne (lam g : ℝ) (hlam : 0 < lam) (hg : 0 < g) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      level (chainH (L := 2 * M) lam (chord (2 * M) 1)) 0 + g
        ≤ level (chainH (L := 2 * M) lam (chord (2 * M) 1)) 2 →
      ∀ (Ep Em : ℝ) (ψp ψm : (Fin (2 * M) → Bool) → ℝ),
      IsSectorLowest (chainH lam (chord (2 * M) 1)) flipAll 1 Ep ψp →
      IsSectorLowest (chainH lam (chord (2 * M) 1)) flipAll (-1) Em ψm →
      Real.exp (-(7 * ((2 * M : ℕ) : ℝ) / Real.sqrt (lam * Real.log ((2 * M : ℕ) : ℝ))))
        ≤ (-1) ^ M * (Em - Ep) := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  obtain ⟨L₁, h1⟩ := prefactor (g := g) (c := 0.33 / Real.sqrt lam) (by positivity)
  obtain ⟨L₂, h2⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (57 / lam))
  refine ⟨max 2 (max ⌈L₁⌉₊ ⌈L₂⌉₊), fun M _ hM hgap Ep Em ψp ψm hp hm => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMr : ∀ x : ℝ, ⌈x⌉₊ ≤ M → x ≤ ((2 * M : ℕ) : ℝ) := fun x hx => by
    refine (Nat.le_ceil x).trans ?_
    exact_mod_cast (by omega : ⌈x⌉₊ ≤ 2 * M)
  have hL1 := hMr L₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have hL2 := hMr L₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  set L : ℝ := ((2 * M : ℕ) : ℝ) with hLdef
  have hL : 4 ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 4 ≤ 2 * M)
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hx1 := xodd_ge_log M (by omega) hlam.le
  rw [← hLdef] at hx1
  have hx : 57 ≤ xodd M lam (chord (2 * M) 1) := by
    have := h2 L hL2
    rw [div_le_iff₀ hlam] at this
    linarith
  have hY : L / Real.sqrt (xodd M lam (chord (2 * M) 1)) ≤ L / Real.sqrt (lam * Real.log L) :=
    div_le_div_of_nonneg_left hL0.le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hx1)
  have := assemble M hM2 _ lam g hlam.le hg (chord_psd M one_pos) hx hgap Ep Em ψp ψm hp hm _ hY ?_
  · convert this using 3
    ring
  · refine (h1 L hL1).trans (Real.exp_le_exp.mpr ?_)
    have h3 : Real.sqrt L / Real.sqrt lam ≤ L / Real.sqrt (lam * Real.log L) := by
      rw [Real.sqrt_mul hlam.le, div_le_div_iff₀ hsl (by positivity)]
      have h4 : Real.sqrt (Real.log L) ≤ Real.sqrt L :=
        Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hL0])
      have h5 := Real.mul_self_sqrt hL0.le
      nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (Real.sqrt_nonneg L) hsl.le)]
    calc 0.33 / Real.sqrt lam * Real.sqrt L = 0.33 * (Real.sqrt L / Real.sqrt lam) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)

end IsingRing

end RFinal

#print axioms IsingRing.exists_sector_states
#print axioms IsingRing.theoremR_trace
#print axioms IsingRing.theoremR_finite
#print axioms IsingRing.theoremR_powerLaw
#print axioms IsingRing.theoremR_alphaOne
