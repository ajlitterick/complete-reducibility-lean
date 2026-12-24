/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.DominantCoroot
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.Weights.Orbits

/-!
# Modules with a large restricted highest weight

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, and let `V` be a rational module with restricted highest weight
`lam`.

* `IsHighest.two_mul_le_finrank_of_ge`: if `⟨lam, β^∨⟩ ≥ p` for some root `β`, then `dim V ≥ 2 p`. There is no condition on `p` or on the root system.

For the proof let `γ^∨` be a coroot of least height with `c = ⟨lam, γ^∨⟩ ≥ p`, and let `α` be a simple root with `m = ⟨α, γ^∨⟩ > 0`. All coroots of smaller height
have values less than `p` at `lam`, so their strings through `lam` consist of weights. The strings for `α` and one other root, and their images under the Weyl group,
contain at least `2 c` weights: these are two pairs of strings which are separated by `γ^∨` if `m = 1`, the boundary points of a rectangle if `m = 2`, and the
boundary points of a hexagon if `m = 3`.
-/

universe u

open CategoryTheory AlgebraicGeometry RootPairing ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme
section Counting

variable {X : Type*} [AddCommGroup X]

/-- Two strings `lam - i α` (`0 ≤ i ≤ a`), `lam - j δ` (`0 ≤ j ≤ d`) and their images under a map `s` with `f ∘ s = - f`, where `f` is positive on the strings. -/
theorem card_of_two_strings {S : Finset X} {lam α δ : X} {a d : ℕ} {s : X → X} (hs : Function.Injective s) (f : X →+ ℤ) (hfs : ∀ x, f (s x) = - f x)
    (hS : ∀ x ∈ S, s x ∈ S) (hind : ∀ i j : ℤ, i • α = j • δ → i = 0 ∧ j = 0) (h1 : ∀ i ≤ a, lam - i • α ∈ S ∧ 0 < f (lam - i • α))
    (h2 : ∀ j ≤ d, lam - j • δ ∈ S ∧ 0 < f (lam - j • δ)) : 2 * (a + d + 1) ≤ S.card := by
  classical
  let F₁ : Finset X := (Finset.range (a + 1)).image fun i => lam - i • α
  let F₂ : Finset X := (Finset.range d).image fun j => lam - (j + 1) • δ
  have c1 : F₁.card = a + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    have h3 : i • α = j • α := sub_right_injective h
    have := (hind ((i : ℤ) - j) 0 (by rw [zero_smul, sub_smul, natCast_zsmul, natCast_zsmul, h3, sub_self])).1
    omega
  have c2 : F₂.card = d := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    have h3 : (i + 1) • δ = (j + 1) • δ := sub_right_injective h
    have := (hind 0 (((i + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) (by rw [zero_smul, sub_smul, natCast_zsmul, natCast_zsmul, h3, sub_self])).2
    omega
  have hd : Disjoint F₁ F₂ := Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hy'
    have := (hind i (j + 1 : ℕ) (by rw [natCast_zsmul, natCast_zsmul]; exact (sub_right_injective h).symm)).2
    omega
  have hF : ∀ y ∈ F₁ ∪ F₂, y ∈ S ∧ 0 < f y := fun y hy => by
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact h1 i (by have := Finset.mem_range.1 hi; omega)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      exact h2 (j + 1) (by have := Finset.mem_range.1 hj; omega)
  have hd' : Disjoint (F₁ ∪ F₂) ((F₁ ∪ F₂).image s) := Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy'
    have h3 := (hF _ hy).2
    have h4 := (hF _ hz).2
    rw [hfs] at h3; omega
  have h3 := Finset.card_le_card (Finset.union_subset (fun y hy => (hF y hy).1) (Finset.image_subset_iff.2 fun y hy => hS _ (hF y hy).1) :
    (F₁ ∪ F₂) ∪ (F₁ ∪ F₂).image s ⊆ S)
  rw [Finset.card_union_of_disjoint hd', Finset.card_image_of_injective _ hs, Finset.card_union_of_disjoint hd, c1, c2] at h3
  omega

omit [AddCommGroup X] in
/-- The boundary points of a lattice polygon: the points `(i, B i)` and `(i, T i)` for `0 ≤ i ≤ N`, and the points between them for `i = 0` and `i = N`. -/
theorem card_of_boundary {S : Finset X} (f : ℕ → ℕ → X) (hf : ∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') {N : ℕ} (hN : 0 < N) (B T : ℕ → ℕ)
    (hBT : ∀ i ≤ N, B i < T i) (h1 : ∀ i ≤ N, f i (B i) ∈ S ∧ f i (T i) ∈ S) (h2 : ∀ j, B 0 ≤ j → j ≤ T 0 → f 0 j ∈ S)
    (h3 : ∀ j, B N ≤ j → j ≤ T N → f N j ∈ S) : 2 * N + (T 0 - B 0) + (T N - B N) ≤ S.card := by
  classical
  let F₁ : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image fun i => (i, B i)
  let F₂ : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image fun i => (i, T i)
  let F₃ : Finset (ℕ × ℕ) := (Finset.Ioo (B 0) (T 0)).image fun j => (0, j)
  let F₄ : Finset (ℕ × ℕ) := (Finset.Ioo (B N) (T N)).image fun j => (N, j)
  have c1 : F₁.card = N + 1 := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).1, Finset.card_range]
  have c2 : F₂.card = N + 1 := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).1, Finset.card_range]
  have c3 : F₃.card = T 0 - B 0 - 1 := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).2, Nat.card_Ioo]
  have c4 : F₄.card = T N - B N - 1 := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).2, Nat.card_Ioo]
  have d1 : Disjoint F₁ F₂ := Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hy'
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    have := hBT j (by have := Finset.mem_range.1 hi; dsimp at this; omega)
    dsimp at h; omega
  have d2 : Disjoint (F₁ ∪ F₂) F₃ := Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
    have hj := Finset.mem_Ioo.1 hj
    rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨i, -, h⟩ := Finset.mem_image.1 hy <;> obtain ⟨h0, h⟩ := Prod.ext_iff.1 h <;>
      dsimp at h0 h <;> subst h0 <;> omega
  have d3 : Disjoint (F₁ ∪ F₂ ∪ F₃) F₄ := Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
    have hj := Finset.mem_Ioo.1 hj
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨i, -, h⟩ := Finset.mem_image.1 hy <;> obtain ⟨h0, h⟩ := Prod.ext_iff.1 h <;>
      dsimp at h0 h <;> subst h0 <;> omega
    · obtain ⟨i, -, h⟩ := Finset.mem_image.1 hy
      have := (Prod.ext_iff.1 h).1
      dsimp at this; omega
  have hsub : (F₁ ∪ F₂ ∪ F₃ ∪ F₄).image (fun z => f z.1 z.2) ⊆ S := Finset.image_subset_iff.2 fun z hz => by
    simp only [Finset.mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    · exact (h1 i (by have := Finset.mem_range.1 hi; omega)).1
    · exact (h1 i (by have := Finset.mem_range.1 hi; omega)).2
    · exact h2 i (Finset.mem_Ioo.1 hi).1.le (Finset.mem_Ioo.1 hi).2.le
    · exact h3 i (Finset.mem_Ioo.1 hi).1.le (Finset.mem_Ioo.1 hi).2.le
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ fun z z' h => Prod.ext (hf _ _ _ _ h).1 (hf _ _ _ _ h).2, Finset.card_union_of_disjoint d3,
    Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, c2, c3, c4] at h4
  have := hBT 0 (Nat.zero_le _)
  have := hBT N le_rfl
  omega

variable {S : Finset X} {lam α β : X} {f g : X →+ ℤ} {a v : ℕ}

/-- **The rectangle.** Let `α, β` be orthogonal roots with coroots `f, g`, and let `a, v > 0` be the labels of `lam`. -/
theorem card_of_orthogonal (hfα : f α = 2) (hgβ : g β = 2) (hfβ : f β = 0) (hgα : g α = 0) (hs : ∀ x ∈ S, x - f x • α ∈ S) (ht : ∀ x ∈ S, x - g x • β ∈ S)
    (ha : f lam = a) (hv : g lam = v) (ha0 : 0 < a) (hv0 : 0 < v) (h1 : ∀ i ≤ a, lam - i • α ∈ S) (h2 : ∀ j ≤ v, lam - j • β ∈ S) : 2 * (a + v) ≤ S.card := by
  have h := card_of_boundary (S := S) (fun i j => lam - i • α - j • β) (fun i j i' j' h => ?_) ha0 (fun _ => 0) (fun _ => v) (fun _ _ => hv0)
    (fun i hi => ⟨by simpa using h1 i hi, ?_⟩) (fun j _ hj => by simpa using h2 j hj) fun j _ hj => ?_
  · omega
  · have e1 := congrArg f h
    have e2 := congrArg g h
    simp only [map_sub, map_nsmul, hfα, hgβ, hfβ, hgα, nsmul_eq_mul] at e1 e2
    omega
  · have h3 := ht _ (h1 i hi)
    rwa [show g (lam - i • α) = v by rw [map_sub, map_nsmul, hgα, hv, smul_zero, sub_zero], natCast_zsmul] at h3
  · have h3 := hs _ (h2 j hj)
    rw [show f (lam - j • β) = a by rw [map_sub, map_nsmul, hfβ, ha, smul_zero, sub_zero], natCast_zsmul] at h3
    rwa [sub_right_comm]

/-- **The hexagon.** Let `α, β` be simple roots of a root system of type `A₂` with coroots `f, g`, and let `a, v > 0` be the labels of `lam`. -/
theorem card_of_hexagon (hfα : f α = 2) (hgβ : g β = 2) (hfβ : f β = -1) (hgα : g α = -1) (hs : ∀ x ∈ S, x - f x • α ∈ S) (ht : ∀ x ∈ S, x - g x • β ∈ S)
    (ha : f lam = a) (hv : g lam = v) (ha0 : 0 < a) (hv0 : 0 < v) (h1 : ∀ i ≤ a, lam - i • α ∈ S) (h2 : ∀ j ≤ v, lam - j • β ∈ S) : 3 * (a + v) ≤ S.card := by
  have ev : ∀ i j : ℕ, f (lam - i • α - j • β) = a - 2 * i + j ∧ g (lam - i • α - j • β) = v + i - 2 * j := fun i j => by
    simp only [map_sub, map_nsmul, hfα, hgβ, hfβ, hgα, ha, hv, nsmul_eq_mul]
    constructor <;> ring
  -- the two reflections in coordinates
  have rα : ∀ i j i' : ℕ, i + i' = a + j → lam - i • α - j • β ∈ S → lam - i' • α - j • β ∈ S := fun i j i' h hS => by
    have h3 := hs _ hS
    rw [(ev i j).1, show (a : ℤ) - 2 * i + j = i' - i by omega] at h3
    convert h3 using 1
    simp only [← natCast_zsmul]; module
  have rβ : ∀ i j j' : ℕ, j + j' = v + i → lam - i • α - j • β ∈ S → lam - i • α - j' • β ∈ S := fun i j j' h hS => by
    have h3 := ht _ hS
    rw [(ev i j).2, show (v : ℤ) + i - 2 * j = j' - j by omega] at h3
    convert h3 using 1
    simp only [← natCast_zsmul]; module
  have s1 : ∀ i ≤ a, lam - i • α - 0 • β ∈ S := fun i hi => by simpa using h1 i hi
  have s2 : ∀ j ≤ v, lam - 0 • α - j • β ∈ S := fun j hj => by simpa using h2 j hj
  have s3 : ∀ j ≤ v, lam - (a + j) • α - j • β ∈ S := fun j hj => rα 0 j _ (by omega) (s2 j hj)
  have s4 : ∀ i ≤ a, lam - i • α - (v + i) • β ∈ S := fun i hi => rβ i 0 _ (by omega) (s1 i hi)
  have s5 : ∀ i ≤ a, lam - (a + v) • α - (v + i) • β ∈ S := fun i hi => rα i (v + i) _ (by omega) (s4 i hi)
  have s6 : ∀ j ≤ v, lam - (a + j) • α - (a + v) • β ∈ S := fun j hj => rβ (a + j) j _ (by omega) (s3 j hj)
  have h := card_of_boundary (S := S) (fun i j => lam - i • α - j • β) (fun i j i' j' h => ?_) (by omega : 0 < a + v) (fun i => i - a)
    (fun i => min (v + i) (a + v)) (fun i hi => by simp only [lt_min_iff]; omega) (fun i hi => ⟨?_, ?_⟩) (fun j _ hj => s2 j (by simpa using hj)) fun j hj hj' => ?_
  · rw [show min (v + 0) (a + v) = v by omega, show min (v + (a + v)) (a + v) = a + v by omega] at h
    omega
  · have e1 := congrArg f h
    have e2 := congrArg g h
    rw [(ev i j).1, (ev i' j').1] at e1
    rw [(ev i j).2, (ev i' j').2] at e2
    omega
  · rcases le_total i a with h3 | h3
    · rw [Nat.sub_eq_zero_of_le h3]; exact s1 i h3
    · have h4 := s3 (i - a) (by omega)
      rwa [show a + (i - a) = i by omega] at h4
  · rcases le_total i a with h3 | h3
    · rw [show min (v + i) (a + v) = v + i by omega]; exact s4 i h3
    · have h4 := s6 (i - a) (by omega)
      rwa [show a + (i - a) = i by omega, show a + v = min (v + i) (a + v) by omega] at h4
  · have h4 := s5 (j - v) (by omega)
    rwa [show v + (j - v) = j by omega] at h4

end Counting

section Group

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
  {b : (reductiveRootDatum I hred hT).Base}

/-- **Strings through the highest weight.** If `β` is a positive root and `n = ⟨lam, β^∨⟩ < p`, then `lam - i β` is a weight for `0 ≤ i ≤ n`. -/
theorem IsHighest.wt_sub_smul_ne_bot (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam)
    {β : rootSet I hT.isTorus} (hβ : b.IsPos β) {n : ℕ} (hn : (weylRootDatum I hred hT).coroot β.1 lam = n) (hnp : n < p) {i : ℕ} (hi : i ≤ n) :
    wt I ρ (lam - i • β.1) ≠ ⊥ := by
  refine GroupScheme.wt_sub_smul_ne_bot hred hT hρ β.2 h.ne_bot (fun l hl => ?_) hn fun h0 => ?_
  · by_contra h0
    obtain ⟨y, hy⟩ := exists_posOn b
    have h1 := (hy.nonneg (h.sub_mem _ h0)).1
    have h2 := hy.pos_of_isPos hβ
    rw [sub_add_cancel_left, map_neg, map_nsmul, nsmul_eq_mul] at h1
    have : (1 : ℤ) ≤ l := by exact_mod_cast hl
    nlinarith
  · have hd := (CharP.cast_eq_zero_iff k p _).1 h0
    have := (Fact.out : p.Prime).dvd_factorial.1 (hd.trans (Dvd.intro_left _ (by
      rw [← Nat.choose_mul_factorial_mul_factorial hi]; ring : (i.factorial * (n - i).factorial) * n.choose i = n.factorial)))
    omega

/-- **Large restricted highest weights.** Let `G` be connected reductive in characteristic `p` and let `V` be a rational module with restricted highest weight `lam`.
If `⟨lam, β^∨⟩ ≥ p` for some root `β`, then `dim V ≥ 2 p`. There is no condition on `p` or on the root system. -/
theorem IsHighest.two_mul_le_finrank_of_ge (p : ℕ) [Fact p.Prime] [CharP k p] (hρ : IsRational ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam)
    (hr : Restricted b p lam) {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (hge : p ≤ (weylRootDatum I hred hT).coroot β lam) :
    2 * p ≤ Module.finrank k V := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let D := weylRootDatum I hred hT
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  let S : Finset (CharLattice k I) := hfin.toFinset
  have hmem : ∀ μ, μ ∈ S ↔ wt I ρ μ ≠ ⊥ := fun μ => hfin.mem_toFinset
  have hrefl : ∀ {κ : CharLattice k I}, κ ∈ rootSet I hT.isTorus → ∀ x ∈ S, x - D.coroot κ x • κ ∈ S := fun {κ} hκ x hx => by
    rw [← D.s_smul hκ]; exact (hmem _).2 (wt_smul_ne_bot _ ((hmem _).1 hx))
  suffices hS : 2 * p ≤ S.card from hS.trans (card_le_finrank hT S fun μ hμ => (hmem μ).1 hμ)
  -- a root `γ` with `⟨lam, γ^∨⟩ ≥ p` for which `γ^∨` is as small as possible
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image {i : rootSet I hT.isTorus | (p : ℤ) ≤ D.coroot i.1 lam} (fun i => D.coroot i.1 (twoRho b)) (Set.toFinite _)
    ⟨⟨β, hβ⟩, hge⟩
  change (p : ℤ) ≤ D.coroot γ.1 lam at hγ
  have hsmall : ∀ κ : rootSet I hT.isTorus, D.coroot κ.1 (twoRho b) < D.coroot γ.1 (twoRho b) → D.coroot κ.1 lam < p := fun κ hκ =>
    not_le.1 fun h0 => absurd (hmin κ h0) (not_le.2 hκ)
  have hγpos : b.IsPos γ := isPos_of_coroot_pos hr.dominant (lt_of_lt_of_le hp0 hγ)
  obtain ⟨α, hα, hαγ⟩ := hγpos.exists_mem_support_pos_pairingIn
  have hpair : ∀ i j : rootSet I hT.isTorus, (reductiveRootDatum I hred hT).pairingIn ℤ i j = D.coroot j.1 i.1 := fun i j => by
    have h1 := (reductiveRootDatum I hred hT).algebraMap_pairingIn ℤ i j
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at h1
    exact h1
  have hγα : γ ≠ α := fun h0 => by
    have := (hr α hα).2
    rw [← h0] at this
    exact absurd hγ (not_le.2 this)
  have hαpos : b.IsPos α := RootPairing.Base.isPos_of_mem_support hα
  have hγα' : (reductiveRootDatum I hred hT).root α ≠ -(reductiveRootDatum I hred hT).root γ := fun h0 => by
    obtain ⟨y, hy⟩ := exists_posOn b
    have h1 := hy.pos_of_isPos hαpos
    have h2 := hy.pos_of_isPos hγpos
    have h3 : α.1 = -γ.1 := h0
    rw [h3, map_neg] at h1; omega
  have htab := (reductiveRootDatum I hred hT).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' (i := α) (j := γ)
    (fun h0 => hγα ((reductiveRootDatum I hred hT).root.injective h0).symm) hγα'
  rw [hpair, hpair] at htab
  rw [hpair] at hαγ
  obtain ⟨m, hm⟩ : ∃ m, D.coroot γ.1 α.1 = m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, D.coroot α.1 γ.1 = q := ⟨_, rfl⟩
  change (D.coroot γ.1 α.1, D.coroot α.1 γ.1) ∈ _ at htab
  change 0 < D.coroot γ.1 α.1 at hαγ
  have hα2 : D.coroot α.1 α.1 = 2 := D.coroot_self α.2
  have hγ2 : D.coroot γ.1 γ.1 = 2 := D.coroot_self γ.2
  have hρα : D.coroot α.1 (twoRho b) = 2 := coroot_twoRho hα
  -- the root `δ = s_α γ`
  let δ : rootSet I hT.isTorus := ⟨D.s α.1 • γ.1, D.smul_mem _ γ.2⟩
  have hδ : δ.1 = γ.1 - q • α.1 := by rw [← hq]; exact D.s_smul α.2 _
  have hδc : ∀ x, D.coroot δ.1 x = D.coroot γ.1 x - m * D.coroot α.1 x := fun x => by
    have h1 := DFunLike.congr_fun (D.coroot_s_smul α.2 γ.2) x
    rw [hm] at h1; exact h1
  rw [hm] at hαγ
  rw [hm, hq] at htab
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hr α hα).1
  have hap : a < p := by have := (hr α hα).2; rw [ha] at this; exact_mod_cast this
  change D.coroot α.1 lam = a at ha
  have hδp : D.coroot δ.1 lam < p := hsmall δ (by rw [hδc, hρα]; omega)
  have hδl := hδc lam
  rw [ha] at hδl
  have ha0 : 0 < a := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    rw [Nat.cast_zero, mul_zero] at hδl; omega
  have strα : ∀ i ≤ a, lam - i • α.1 ∈ S := fun i hi => (hmem _).2 (h.wt_sub_smul_ne_bot p hρ hαpos ha hap hi)
  have hδpos : b.IsPos δ := hγpos.reflectionPerm hα hγα
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (coroot_nonneg_of_dominant hr.dominant hδpos)
  change D.coroot δ.1 lam = d at hd
  rw [hd] at hδl hδp
  have hdp : d < p := by exact_mod_cast hδp
  by_cases hm1 : m = 1
  · subst hm1
    have hq0 : 0 < q ∧ q < 4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htab; omega
    have h1 := card_of_two_strings (S := S) (s := fun x => D.s γ.1 • x) (MulAction.injective _) (D.coroot γ.1)
      (fun x => by rw [D.s_smul γ.2, map_sub, map_zsmul, hγ2, smul_eq_mul]; ring) (fun x hx => (hmem _).2 (wt_smul_ne_bot _ ((hmem _).1 hx)))
      (lam := lam) (α := α.1) (δ := δ.1) (a := a) (d := d) (fun i j hij => ?_)
      (fun i hi => ⟨strα i hi, ?_⟩)
      fun j hj => ⟨(hmem _).2 (h.wt_sub_smul_ne_bot p hρ hδpos hd hdp hj), ?_⟩
    · omega
    · have e1 := congrArg (D.coroot α.1) hij
      have e2 := congrArg (D.coroot γ.1) hij
      rw [hδ] at e1 e2
      simp only [map_sub, map_zsmul, smul_eq_mul, hα2, hγ2, hm, hq] at e1 e2
      have e3 : j * (4 - q) = 0 := by linear_combination e1 - 2 * e2
      have e4 : j = 0 := (mul_eq_zero.1 e3).resolve_right (by omega)
      subst e4; omega
    · rw [map_sub, map_nsmul, hm, nsmul_eq_mul]; omega
    · rw [map_sub, map_nsmul, hδ, map_sub, map_zsmul, hγ2, hm, nsmul_eq_mul, smul_eq_mul]
      nlinarith
  -- the root `β = s_δ α`
  have hmq : q = 1 ∧ (m = 2 ∨ m = 3) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htab; omega
  obtain ⟨rfl, hm23⟩ := hmq
  let β : rootSet I hT.isTorus := ⟨D.s δ.1 • α.1, D.smul_mem _ α.2⟩
  have hδα : D.coroot α.1 δ.1 = -1 := by rw [hδ, map_sub, map_zsmul, hq, hα2]; norm_num
  have hβc : ∀ x, D.coroot β.1 x = D.coroot α.1 x + D.coroot δ.1 x := fun x => by
    have h1 := DFunLike.congr_fun (D.coroot_s_smul δ.2 α.2) x
    rw [hδα] at h1
    refine h1.trans ?_
    change D.coroot α.1 x - (-1) * D.coroot δ.1 x = _
    ring
  have hβ' : β.1 = α.1 + m • δ.1 := by
    have h1 : β.1 = α.1 - D.coroot δ.1 α.1 • δ.1 := D.s_smul δ.2 _
    rw [h1, hδc, hm, hα2, show m - m * 2 = -m by ring, neg_smul, sub_neg_eq_add]
  have hβl : D.coroot β.1 lam = (a + d : ℕ) := by rw [hβc, ha, hd]; push_cast; rfl
  have hβp : a + d < p := by
    have h1 := hsmall β (by rw [hβc, hδc, hρα]; omega)
    rw [hβl] at h1; exact_mod_cast h1
  have hβpos : b.IsPos β := isPos_of_coroot_pos hr.dominant (by change 0 < D.coroot β.1 lam; rw [hβl]; omega)
  have strβ : ∀ j ≤ a + d, lam - j • β.1 ∈ S := fun j hj => (hmem _).2 (h.wt_sub_smul_ne_bot p hρ hβpos hβl hβp hj)
  have e1 : D.coroot α.1 β.1 = 2 - m := by rw [hβ', map_add, map_zsmul, hα2, hδα, smul_eq_mul]; ring
  have e2 : D.coroot β.1 α.1 = 2 - m := by rw [hβc, hδc, hα2, hm]; ring
  rcases hm23 with rfl | rfl
  · have h1 := card_of_orthogonal hα2 (D.coroot_self β.2) e1 e2 (hrefl α.2) (hrefl β.2) ha hβl ha0 (by omega) strα strβ
    omega
  · have h1 := card_of_hexagon hα2 (D.coroot_self β.2) e1 e2 (hrefl α.2) (hrefl β.2) ha hβl ha0 (by omega) strα strβ
    omega

end Group
end GroupScheme
end AlgebraicGeometry
