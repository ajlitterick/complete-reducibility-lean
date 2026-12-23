/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.SubgroupRankBound

/-!
# Dimension bounds from the root system

`k` is an algebraically closed field, `H = Spec A` a connected reductive group and
`T = Spec (A ⧸ I)` a maximal torus of `H`.

## Main results

* `algDim_add_ncard_rootSet_le`: `dim T + |Φ(H, T)| ≤ dim H`, since
  `Lie H ⊇ Lie T ⊕ ⨁_{α ∈ Φ} 𝔤_α`, the root spaces are one-dimensional and `dim Lie H = dim H`
  (Springer, *Linear Algebraic Groups*, 2nd ed., 8.1.12(1)(b)).
* `six_le_card_of_pairing_ne_zero`: a root datum with two linearly independent, non-orthogonal
  roots `α, β` has at least six roots `±α, ±β, ±s_α(β)`.
* `six_le_card_of_two_le_rank_compDynkinType`: a root datum with an irreducible component of rank
  at least `2` has at least six roots.
* `eight_le_algDim_of_two_le_simpleFactorType_rank`: if `H` has a simple factor whose type has rank
  at least `2`, then `dim H ≥ 8` (`A₂`: 8, `B₂`: 10, `G₂`: 14).
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Independent

/-- The dimensions of independent subspaces add up to at most the dimension of the space. -/
lemma sum_finrank_le_finrank_of_iSupIndep {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] {W : ι → Submodule K M} (hW : iSupIndep W) (s : Finset ι) :
    ∑ i ∈ s, Module.finrank K (W i) ≤ Module.finrank K M := by
  classical
  suffices h : Module.finrank K ↥(⨆ i ∈ s, W i) = ∑ i ∈ s, Module.finrank K (W i) by
    rw [← h]; exact Submodule.finrank_le _
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert, ← ih]
    have hd : Disjoint (W a) (⨆ i ∈ s, W i) := by
      simpa using hW.disjoint_biSup (y := (s : Set ι)) (by simpa using ha)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    rw [hd.eq_bot, finrank_bot, add_zero] at h
    exact h

end Independent

section DimRoot

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsDomain A] in
/-- `Lie T ⊆ 𝔤_0`: the zero weight space has dimension at least `dim T`. -/
lemma algDim_le_finrank_pdWeightSpace_zero (hT : IsTorus k (Spec[k] (A ⧸ I))) :
    algDim (A ⧸ I) ≤ Module.finrank k (pdWeightSpace I hT 0) := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  rw [← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I),
    (pointDerivationQuotEquiv (k := k) I).finrank_eq, pdWeightSpace_zero I hT]
  apply Submodule.finrank_mono
  intro D hD x hx
  exact hD x (centraliserIdeal_le_self_of_isTorus I hT hx)

/-- **Dimension of a reductive group.** For a connected reductive group `H` with maximal torus
`T`, `dim T + |Φ(H, T)| ≤ dim H`. -/
theorem algDim_add_ncard_rootSet_le (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) :
    algDim (A ⧸ I) + (rootSet I hT.isTorus).ncard ≤ algDim A := by
  classical
  have hfin := finite_rootSet I hT.isTorus
  have h0 : (0 : CharLattice k I) ∉ hfin.toFinset := by
    simp [mem_rootSet_iff]
  have hsum := sum_finrank_le_finrank_of_iSupIndep (iSupIndep_pdWeightSpace I hT.isTorus)
    (insert 0 hfin.toFinset)
  rw [Finset.sum_insert h0, algDim_eq_finrank_pointDerivation (k := k) (A := A)] at hsum
  have hroots : ∑ α ∈ hfin.toFinset, Module.finrank k (pdWeightSpace I hT.isTorus α) =
      (rootSet I hT.isTorus).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun α hα => ?_
    exact finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α (hfin.mem_toFinset.mp hα)
  rw [hroots] at hsum
  have := algDim_le_finrank_pdWeightSpace_zero I hT.isTorus
  omega

end DimRoot

section SixRoots

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **Six roots.** If a root datum has two linearly independent roots `α = root i`, `β = root j`
with `⟨β, α^∨⟩ ≠ 0`, then it has at least six roots: `±α`, `±β`, `±(β - ⟨β, α^∨⟩ α)`. -/
lemma six_le_card_of_pairing_ne_zero [Finite ι] (P : RootDatum ι X Y) {i j : ι}
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (hij : P.pairing j i ≠ 0) :
    6 ≤ Nat.card ι := by
  set n := P.pairing j i with hn
  set l := P.reflectionPerm i j with hl
  let f : Fin 6 → ι :=
    ![i, j, P.reflectionPerm i i, P.reflectionPerm j j, l, P.reflectionPerm l l]
  let c : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1), (-n, 1), (n, -1)]
  have hroot : ∀ m, P.root (f m) = (c m).1 • P.root i + (c m).2 • P.root j := by
    have hlr : P.root l = P.root j - n • P.root i := by
      rw [hl, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root]
    intro m
    fin_cases m
    · simp [f, c]
    · simp [f, c]
    · simp [f, c]
    · simp [f, c]
    · show P.root l = (-n) • P.root i + (1 : ℤ) • P.root j
      rw [hlr]; module
    · show P.root (P.reflectionPerm l l) = n • P.root i + (-1 : ℤ) • P.root j
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hlr]; module
  have hc : Function.Injective c := by
    intro m m' h
    fin_cases m <;> fin_cases m' <;> simp_all [c, Prod.ext_iff]
  have hf : Function.Injective f := by
    intro m m' h
    apply hc
    have h' := congrArg P.root h
    rw [hroot, hroot] at h'
    have h'' : ((c m).1 - (c m').1) • P.root i + ((c m).2 - (c m').2) • P.root j = 0 := by
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at h'
      rw [← h']
      abel
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hli _ _ h''
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  simpa using Nat.card_le_card_of_injective f hf

/-- In a reflexive-transitive chain from `a` to `c ≠ a`, some step joins two distinct points. -/
lemma exists_ne_of_reflTransGen {α : Type*} {r : α → α → Prop} {a c : α}
    (h : Relation.ReflTransGen r a c) (hac : a ≠ c) : ∃ u v, u ≠ v ∧ r u v := by
  induction h with
  | refl => exact absurd rfl hac
  | @tail b' c' _ hbc ih =>
    by_cases hb : b' = c'
    · subst hb; exact ih hac
    · exact ⟨b', c', hb, hbc⟩

variable [Finite ι] {P : RootDatum ι X Y} (b : P.Base)

/-- An irreducible component of rank at least `2` contains two distinct, linked simple roots. -/
lemma exists_ne_cartanMatrix_ne_zero_of_two_le_rank (C : Component b)
    (h : 2 ≤ (compDynkinType b C).rank) :
    ∃ u v : b.support, u ≠ v ∧ b.cartanMatrix u v ≠ 0 := by
  rw [rank_compDynkinType_eq_card] at h
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h
  have hrel : cartanRel b x.1 y.1 := Quotient.exact (x.2.trans y.2.symm)
  exact exists_ne_of_reflTransGen hrel fun h' => hxy (Subtype.ext h')

/-- A root datum with an irreducible component of rank at least `2` has at least six roots. -/
lemma six_le_card_of_two_le_rank_compDynkinType (C : Component b)
    (h : 2 ≤ (compDynkinType b C).rank) : 6 ≤ Nat.card ι := by
  obtain ⟨u, v, huv, hc⟩ := exists_ne_cartanMatrix_ne_zero_of_two_le_rank b C h
  rw [Ne, RootPairing.Base.cartanMatrix_apply_eq_zero_iff_pairing] at hc
  exact six_le_card_of_pairing_ne_zero P (b.linearIndependent_pair_of_ne (Ne.symm huv)) hc

end SixRoots

section SimpleFactor

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- If some simple factor of `H` has type of rank at least `2`, then `H` has at least six roots. -/
theorem six_le_ncard_rootSet_of_two_le_simpleFactorType_rank
    (b : (reductiveRootDatum I hred hT).Base) (C : GroupRootComponent I hred hT)
    (h : 2 ≤ (simpleFactorType I hred hT b C).rank) : 6 ≤ (rootSet I hT.isTorus).ncard := by
  have := finite_rootSet_subtype I hT
  obtain ⟨D, hD⟩ := exists_simpleFactorType_eq_compDynkinType I hred hT b C
  rw [hD] at h
  rw [← Nat.card_coe_set_eq]
  exact six_le_card_of_two_le_rank_compDynkinType b D h

/-- **G4.** Let `H` be a connected reductive group with a simple factor whose type has rank at
least `2`. Then `dim H ≥ 8`: `dim T ≥ 2` and `|Φ(H, T)| ≥ 6`. -/
theorem eight_le_algDim_of_two_le_simpleFactorType_rank
    (b : (reductiveRootDatum I hred hT).Base) (C : GroupRootComponent I hred hT)
    (h : 2 ≤ (simpleFactorType I hred hT b C).rank) : 8 ≤ algDim A := by
  have h1 := algDim_add_ncard_rootSet_le I hred hT
  have h2 := six_le_ncard_rootSet_of_two_le_simpleFactorType_rank I hred hT b C h
  have h3 := simpleFactorType_rank_le_finrank_charLattice I hred hT b C
  rw [finrank_charLattice_eq_algDim I hT.isTorus] at h3
  omega

end SimpleFactor

end GroupScheme
end AlgebraicGeometry
