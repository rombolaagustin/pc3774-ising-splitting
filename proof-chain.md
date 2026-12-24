# Theorem A: a stretched-exponential upper bound for the posed chain

## Statement

Even periodic ring of L ≥ 4 spins,

H = −Σ_j Z_j Z_{j+1} + λV, V = Σ_{i≠j} f(d_ij) X_i X_j, with λ > 0, f ≥ 0 and d_ij the ring distance. In Theorem A f does not depend on L; Proposition 2 also allows profiles that do.

Let S = ∏_j X_j, let E_± be the lowest energies in the sectors S = ±1, δ = E_− − E_+, and F = Σ_{r=1}^{L−1} f(min(r, L−r)). Assumptions:

- **Profile.** f is nonincreasing and convex on {1, 2, 3, …}. Put b = 2f(1) − f(2). For f(r) = r^(−α) with 0 < α ≤ 1 this holds, with b = 2 − 2^(−α) ≤ 3/2.
- **Bulk gap.** The third eigenvalue of H, counted with multiplicity, is at least g above the second one, with g > 0 independent of L.
- **Weak coupling.** λb(4/g + 1/2) < 1.

How this compares with the problem statement:

- The gap is assumed there too. It is not proved here.
- "Weak coupling" is made explicit by the last line. If the gap has a lower bound uniform in small λ, it holds for all small enough λ. With the gaps measured by exact diagonalization up to L = 18 it holds at λ = 0.1 for α = 0.25, 0.5, 0.75 and 1; at λ = 0.3 it holds for α = 0.25 and 0.5, fails for α = 1, and for α = 0.75 fails
  from L = 16 (`scripts/gaps.py`). These are small sizes and not a proof.
- The profile is narrower than f(r) ~ r^(−α). Theorem A covers r^(−α) exactly (and c·r^(−α), by rescaling λ), not every asymptotically equivalent profile.

**Theorem A.** Under these assumptions there is c > 0 independent of L such that for all large even L

| Profile | Bound on \|δ\| |
|---|---|
| f(r) = r^(−α), 0 < α < 1 | exp(−c·L^(α/2)) |
| f(r) = 1/r | exp(−c·√(L/ln L)) |

The exponent α/2 is smaller than the conjectured (1+α)/2. The bound is compatible with the conjecture and does not prove it.

The proof has two parts.

**Proposition 1 (order from the gap).** Under the three assumptions, with ψ_± normalized real ground states of the two sectors:

- **(G)** in each sector E_± is a simple eigenvalue and the rest of the spectrum of that sector lies at least g above it;
- **(O)** ⟨ψ_±, (Σ_j Z_j)² ψ_±⟩ ≥ c₀L² with c₀ = 1 − 4λb/g > 0.

**Proposition 2 (splitting from gap and order).** Let f ≥ 0 be any profile, possibly depending on L, with F = o(L) and λFL/g ≥ 1 for which (G) and (O) hold with g, c₀ > 0 independent of L. Then there are C, c > 0 independent of L such that for all large L

|δ| ≤ C·(1+λFL)·exp(−c·√(gL/(λF))).

Theorem A follows, because F ~ L^(1−α) up to a constant for 0 < α < 1 and F ~ 2 ln L for α = 1. The prefactor is absorbed in c.

**Checked in Lean 4** (`lean/TheoremA.lean`). Theorem A, both rows of the table (`theoremA_powerLaw`, `theoremA_alphaOne`), Proposition 1 (`proposition1`) and Proposition 2 (`chain_theoremA` for each L, `chain_theoremA_littleO` for large L) are formalized completely. In Theorem A and Proposition 1 the bulk gap and weak coupling are hypotheses and the order
property is proved; Proposition 2 takes (G) and (O) as hypotheses. That a fixed λ > 0 has a gap uniform in L is not proved, here or in Lean.

**Explicit form** (`theoremA_finite`). For every even L ≥ 4 with g ≤ λFL and 1600·λF ≤ c₀gL, where c₀ = 1 − 4λb/g,

|δ| ≤ λFL·exp(−(ln 2/20)·√c₀·√(gL/(λF))).

It follows Steps 1–4 below with explicit constants; the derivation is in the Lean file. The constants are not optimized. For λ = 0.1 and g = 3 the right-hand side is below 1 from L ≈ 1.1·10¹⁰ at α = 0.5 and from L ≈ 1.3·10⁵ at α = 1.

## Proof of Proposition 1

**Step A (V is bounded below by −bL).** Put n = L/2, w(0) = b and w(d) = f(d) for 1 ≤ d ≤ n. Then w is nonincreasing and convex on {0, …, n}: at d = 1 the second difference is b − 2f(1) + f(2) = 0. Hence

w(d) = w(n) + Σ_{k=1}^{n} a_k·(k−d)_+, a_n = w(n−1) − w(n) ≥ 0, a_k = w(k−1) − 2w(k) + w(k+1) ≥ 0 for k < n.

For k ≤ L/2, (k−d_ij)_+ is the number of common sites of the arcs {i, …, i+k−1} and {j, …, j+k−1}, so [(k−d_ij)_+] is a Gram matrix. Since w(n) ≥ 0, the matrix W_ij = w(d_ij) is positive semidefinite. The X_i commute and have eigenvalues ±1, so
Σ_{i,j} W_ij X_iX_j ≥ 0, which is V + bL ≥ 0. (This is Pólya's criterion on the circle, T. Gneiting, arXiv:1111.7077, Theorem 4, applied to the piecewise-linear interpolation of w(d)/b at the angles 2πd/L.)

**Step B (the two lowest levels lie in different sectors).** Let ψ be a normalized state of lowest energy in the sector S = ±1. Z_aψ is a unit vector in the other sector, and

Z_a H Z_a = H − 4λ Σ_{j≠a} f(d_aj) X_aX_j,  Σ_a Σ_{j≠a} f(d_aj) X_aX_j = V.  (B)

Averaging the energy of Z_aψ over a gives E_∓ ≤ E_± − 4λ⟨V⟩_ψ/L ≤ E_± + 4λb. If the two lowest levels were in the same sector, the lowest energy of the other sector would be at least the third eigenvalue, that is, at least g above the lowest one. This contradicts 4λb < g, which follows
from weak coupling. So there is one in each sector. All other eigenvalues are at least g above both, which is (G).

**Step C (transition elements).** Let m_a = ⟨ψ_−, Z_aψ_+⟩, a real number. By (G) in the sector S = −1, ⟨Z_aψ_+, (H−E_−)Z_aψ_+⟩ ≥ g(1−m_a²). By (B), summing over a,

g·Σ_a(1−m_a²) ≤ L(E_+ − E_−) − 4λ⟨V⟩_+.

Exchange the sectors; the m_a do not change. Adding both inequalities and using Step A,

g·Σ_a(1−m_a²) ≤ −2λ(⟨V⟩_+ + ⟨V⟩_−) ≤ 4λbL.  (C)

**Step D (translations).** The translation T is a real orthogonal matrix that commutes with H and S. Since E_± is simple and ψ_± is real, Tψ_± = t_±ψ_± with t_± = ±1. Hence m_a = (t_+t_−)^a·m_0, and (C) gives m_0² ≥ 1 − 4λb/g.

*The case t_+t_− = −1 is impossible.* The states (|⇑⟩ ± |⇓⟩)/√2 lie in the sectors S = ±1 and have energy expectation −L, because V changes two spins and L ≥ 4. So E_+ ≤ −L, and ⟨Σ_jZ_jZ_{j+1}⟩_+ ≥ L + λ⟨V⟩_+ ≥ (1−λb)L. By translation invariance ⟨Z_0Z_1⟩_+ ≥ 1 − λb. Write
Z_aψ_+ = m_aψ_− + r_a with r_a ⊥ ψ_− and ‖r_a‖² = 1 − m_0². If m_1 = −m_0, then

⟨Z_0Z_1⟩_+ = ⟨Z_0ψ_+, Z_1ψ_+⟩ = −m_0² + ⟨r_0, r_1⟩ ≤ 1 − 2m_0² ≤ 8λb/g − 1.

Together with the lower bound this gives λb(4/g + 1/2) ≥ 1, against weak coupling.

So m_a = m_0 for every a, and ⟨ψ_±, (Σ_jZ_j)²ψ_±⟩ = ‖Σ_jZ_jψ_±‖² ≥ ⟨ψ_∓, Σ_jZ_jψ_±⟩² = L²m_0² ≥ (1 − 4λb/g)L². This is (O). ∎

**Remarks.** The convexity of the profile is used only for V ≥ −bL; any f ≥ 0 with this property works. The asymptotic form f(r) ~ r^(−α) alone is not enough for it. Repulsion, λ > 0, is essential: for λ < 0 and non-summable f
there is a variational instability (M. F. Lapa and M. Levin, arXiv:2107.11396, Section II.D).

## Proof of Proposition 2

Work in the Z basis, σ ∈ {±1}^L. Let N be the number of down spins and k = min(N, L−N). S maps N to L−N. The ZZ term is diagonal and
X_iX_j changes N by 0 or ±2, so k changes by at most 2 in one step.

**Step 1 (cost of a cut-off).** Let h be a real function of N and Hψ = Eψ with ψ real. Then

⟨hψ, (H−E)hψ⟩ = −½⟨ψ, [h,[h,H]]ψ⟩ = −½ Σ_{σ,σ'} ψ_σ ψ_σ' H_σσ' (h_σ − h_σ')².

The off-diagonal elements are H_σσ' = 2λf(d_ij), where i, j are the two flipped spins, and Σ_{σ'≠σ} H_σσ' = λFL. If |h_σ − h_σ'| ≤ 2/ℓ in every step, then
with |ψ_σψ_σ'| ≤ ½(ψ_σ² + ψ_σ'²),

|⟨hψ, (H−E)hψ⟩| ≤ (2λFL/ℓ²)·P(zone),  (1)

where P is the probability ψ² and "zone" is the set of configurations joined by one step to a configuration with a different value of h.

**Step 2 (concentration).** If h(N) = h(L−N) and ψ = ψ_±, then hψ stays in the same sector, the left-hand side of (1) is non-negative without the modulus, and (G) gives

g(‖hψ‖² − ⟨ψ,hψ⟩²) ≤ ⟨hψ, (H−E)hψ⟩.  (2)

Take h = k, ℓ = 1: Var(k) ≤ 2λFL/g = o(L²). Since (ΣZ)² = (L−2k)², (O) gives (L−2k̄)² + 4Var(k) ≥ c₀L², with k̄ = ⟨k⟩. Hence
k̄ ≤ (1 − √c₀ + o(1))L/2, and by Chebyshev n₀ = ⌈k̄ + 2√(λFL/g)⌉ satisfies P(k ≥ n₀) ≤ ½.

**Step 3 (layers).** For n ≥ n₀ let h = min(1, max(0, (k−n)/ℓ)). By Cauchy–Schwarz, ⟨ψ,hψ⟩² ≤ ‖hψ‖²·P(k ≥ n) ≤ ½‖hψ‖². With (1) and (2),

P(k ≥ n+ℓ) ≤ ‖hψ‖² ≤ (4λFL/(gℓ²))·P(k ≥ n−2).

Choose ℓ = ⌈√(8λFL/g)⌉. Every layer of width ℓ+2 at least halves the probability. By Step 2 there are at least c'L/ℓ layers between n₀ and L/2 − 4, because
ℓ = o(L). Therefore

P(k ≥ L/2 − 4) ≤ C exp(−c·L/√(λFL/g)) = C exp(−c·√(gL/(λF))).  (3)

**Step 4 (trial state).** Let η(N) be odd under N → L−N, with η = 1 for N ≤ L/2 − 2, η = −1 for N ≥ L/2 + 2 and linear in between. Then ηψ_+ lies in the sector S = −1,
‖ηψ_+‖² ≥ P(k ≤ L/2 − 2) ≥ ½, and one step changes η by at most 1. By the variational principle

E_− − E_+ ≤ ⟨ηψ_+, (H−E_+)ηψ_+⟩/‖ηψ_+‖².

By (1) with ℓ = 2 the modulus of the numerator is at most (λFL/2)·P(k ≥ L/2 − 4). Hence

E_− − E_+ ≤ λFL·P(k ≥ L/2 − 4).

Exchanging the sectors gives the same bound for E_+ − E_−. With (3) the proposition follows. ∎

## Relation to known results

- **Proposition 1.** The classical theorems of Kaplan, Horsch and von der Linden and of Koma and Tasaki assume long-range order and deduce low-lying states and symmetry breaking (see H. Tasaki, arXiv:1807.05847, Section 2). Proposition 1 goes in the opposite direction: a gap and weak
  coupling imply the order. Controlling transition elements of a local observable by the gap and a double commutator is standard; see T. Koma and H. Tasaki, arXiv:cond-mat/9708132, Lemma B.3. Applied directly with Z_a it gives 1 − m_a² ≤ 4λF/g, which is useless when F
  diverges. Here expectation values replace norms, the average over a is bounded by Step A, and adding the two sectors cancels E_+ − E_−. We have not found this statement for non-summable interactions in the literature.

The technique of Proposition 2 is known; what is new here is its application to this splitting.

- **Concentration.** For unique gapped ground states of few-body Hamiltonians, the distribution of an additive observable decays as exp(−c·h·√(gap/L)) at distance h from its mean: T. Kuwahara, I. Arad, L. Amico and V. Vedral,
  arXiv:1502.05330, Theorem III.1 and Eq. (7). They assume a total interaction strength per spin of order one. If that strength, here of order λF, is kept in their Eq. (6), h ∝ L formally gives the same rate as (3). Steps 1–3 are elementary and work directly in one
  symmetry sector, with the symmetric observable k.
- **Trial state.** The double-commutator identity and trial states obtained by acting on the ground state with an odd observable go back to Horsch and von der Linden; see H. Tasaki, arXiv:1807.05847, Section 2.2, Eqs. (2.14)–(2.15).
- **Layers.** Layer-by-layer decay of the weight of eigenvectors across a bottleneck also appears in C. Yin and A. Lucas, arXiv:2603.13212, Theorem B.6, for perturbations of bounded local strength. The interaction here does not satisfy that condition when F diverges.

## The exponent α/2 is optimal for this method

The proof of Proposition 2 uses only (G), (O) and that the first term of H is diagonal in the Z basis and commutes with S. With this information alone α/2 cannot be improved. Let |⇑⟩, |⇓⟩ be the two ferromagnetic states and

H = g₀(1 − |⇑⟩⟨⇑| − |⇓⟩⟨⇓|) + aM², M = Σ_j X_j, a = λL^(−α).

Up to a constant the interaction is λ Σ_{i≠j} f X_iX_j with f = L^(−α), so F ~ L^(1−α).

- In the sector S = ±1, M runs over one class modulo 4 (L for +, L+2 for −), and the lowest energy solves 1 = g₀ Σ_M p_M/(g₀ − E + aM²), where p_M are the binomial weights normalized to 1 in the class. Choose g₀ = g₀(L) so that g₀ − E_+ = g.
- (G) holds: H is a rank-one negative perturbation of g₀ + aM² in each sector, so the second level is at least g₀.
- (O) holds: the ground state is a superposition of |⇑⟩ ± |⇓⟩ rotated about the X axis by angles of order √(a/g) → 0.
- The two sums differ by Poisson summation with spacing 4 and poles at M = ±i√(g/a). Hence −ln|δ| = (π/2)·√(gL^α/λ) + O(ln L).

This is a sketch. `scripts/saturation.py` solves the two equations exactly: for g = 2, λ = 0.3, α = 0.5 and L = 160, 640, 2560 it gives −ln|δ| = 11.25, 17.41, 25.96 against 14.43, 20.40, 28.85 from the leading term, with order
⟨(ΣZ)²⟩/L² ≥ 0.97. A better exponent therefore needs more information than the proof uses, for example the locality of −Σ_jZ_jZ_{j+1} or the dependence of f on the distance.

## Numerical check

`scripts/order.py SEED` tests Proposition 1 (Steps A to D, and the conclusion) on exact spectra with random λ and random convex profiles, L = 4 to 10. With seeds 1, 2 and 3 there are 456 cases, 274 of them with weak coupling, and no violation. The case t_+t_− = −1 did not occur. It does occur in the model with
+Σ_jZ_jZ_{j+1}; there the script checks the relations of Step D for that case, in 120 cases, without violation.

`scripts/prop2.py α λ L` tests Steps 1, 2 and 4 of Proposition 2 on exact ground states. It was run for (α, λ, L) = (0.25, 0.3, 10), (0.5, 0.3, 12), (1, 0.3, 12), (0.5, 0.6, 12) and
(1, 0.6, 12). All inequalities hold. In these cases the gap in each sector (states with odd N included) is between 1.10 and 3.07, and ⟨(ΣZ)²⟩/L² in the two sector ground states is between 0.58 and 0.94. This is not evidence that the gap
stays open for large L.
