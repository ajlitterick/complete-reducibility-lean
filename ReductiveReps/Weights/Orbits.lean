/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Subquotients

/-!
# Semisimplicity from the Weyl group orbits of the weights

Let `ρ` be a rational representation of a connected reductive group on `V`.

* `mult_smul`: the weight multiplicities of a submodule are invariant under the Weyl group.
* `card_le_finrank`: there are at most `dim V` weights.
* `compl_of_separated`: an extension of simple subquotients splits if a set of weights which is closed under adding multiples of roots separates them.
* `isSemisimple_of_orbits`: if any two weights which differ by a multiple of a root are conjugate under the Weyl group, then `ρ` is semisimple.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

theorem mult_smul [FiniteDimensional k V] (w : WeylGroup k I) (μ : CharLattice k I) (X : Subrepresentation ρ) : mult (w • μ) X = mult μ X := by
  have key : ∀ (w : WeylGroup k I) (μ : CharLattice k I), mult μ X ≤ mult (w • μ) X := fun w μ => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    refine LinearMap.finrank_le_finrank_of_injective (f := (ρ n.1).restrict fun v hv => ⟨X.apply_mem_toSubmodule _ hv.1, rep_mem_wt_smul n hv.2⟩) fun x y h => ?_
    have h1 : ρ n.1⁻¹ (ρ n.1 x) = ρ n.1⁻¹ (ρ n.1 y) := congrArg (ρ n.1⁻¹) (congrArg Subtype.val h)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
    exact Subtype.ext h1
  refine le_antisymm ?_ (key w μ)
  have := key w⁻¹ (w • μ)
  rwa [inv_smul_smul] at this

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem wt_ne_bot_of_mult_lt [FiniteDimensional k V] {X Y : Subrepresentation ρ} {μ : CharLattice k I} (h : mult μ X < mult μ Y) : wt I ρ μ ≠ ⊥ := fun h0 => by
  have h1 : mult μ Y = 0 := by rw [mult, h0, inf_bot_eq, finrank_bot]
  omega

include hT in
theorem card_le_finrank [FiniteDimensional k V] (S : Finset (CharLattice k I)) (hS : ∀ μ ∈ S, wt I ρ μ ≠ ⊥) : S.card ≤ Module.finrank k V := by
  have := (finite_weights hT ρ).fintype
  have h1 : Fintype.card {μ // wt I ρ μ ≠ ⊥} ≤ _ := (iSupIndep_wt hT.isTorus (ρ := ρ)).subtype_ne_bot_le_finrank
  refine le_trans ?_ h1
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun μ : S => (⟨μ.1, hS _ μ.2⟩ : {μ // wt I ρ μ ≠ ⊥})) fun a b h => Subtype.ext (by simpa using h)

include hred in
/-- An extension of simple subquotients splits, if a set `S` of weights separates them, such that both `S` and its complement are closed under adding
multiples of roots. -/
theorem compl_of_separated [FiniteDimensional k V] (hρ : IsRational ρ) {X Y Z : Subrepresentation ρ} (hXY : X ⋖ Y) (hYZ : Y ⋖ Z) (S : Set (CharLattice k I))
    (hS : ∀ μ, ∀ α ∈ rootSet I hT.isTorus, ∀ n : ℕ, wt I ρ μ ≠ ⊥ → wt I ρ (μ + n • α) ≠ ⊥ → (μ ∈ S ↔ μ + n • α ∈ S))
    {μ ν : CharLattice k I} (h1 : mult μ X < mult μ Y) (hμ : μ ∈ S) (h2 : mult ν Y < mult ν Z) (hν : ν ∉ S) : Compl X Z := by
  have hXZ := hXY.le.trans hYZ.le
  have hρ' := isRational_subquot hρ X Z
  have hw : ∀ ν : CharLattice k I, wt I (subquotRep X Z) ν ≠ ⊥ → wt I ρ ν ≠ ⊥ := fun ν h => by
    refine wt_ne_bot_of_mult_lt (X := X) (Y := Z) ?_
    have := finrank_wt_subquot hT hρ hXZ ν
    rw [Ne, ← Submodule.finrank_eq_zero (R := k)] at h
    omega
  -- vectors of a given weight in the subquotient
  have hvec : ∀ {P Q : Subrepresentation ρ} (_ : X ≤ P) (hQZ : Q ≤ Z) {ν : CharLattice k I} (_ : mult ν P < mult ν Q),
      ∃ v : V, ∃ hv : v ∈ Q.toSubmodule, v ∉ P.toSubmodule ∧ (Submodule.Quotient.mk ⟨v, hQZ hv⟩ : Subquot X Z) ∈ wt I (subquotRep X Z) ν :=
    fun {P Q} hXP hQZ {ν} h => by
      obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Q.toSubmodule ⊓ wt I ρ ν, v ∉ P.toSubmodule := by
        by_contra! h0
        exact h.not_ge (Submodule.finrank_mono fun v hv => ⟨h0 v hv, hv.2⟩)
      refine ⟨v, hv.1, hv', fun t ht => ?_⟩
      exact congrArg (Submodule.mkQ (X.toSubmodule.comap Z.toSubmodule.subtype)) (Subtype.ext (hv.2 t ht) :
        (⟨ρ t v, Z.apply_mem_toSubmodule t (hQZ hv.1)⟩ : Z.toSubmodule) = torusPtChar I t ht (Multiplicative.ofAdd ν) • ⟨v, hQZ hv.1⟩)
  let S1 : Set (CharLattice k I) := {μ | μ ∈ S ∧ wt I (subquotRep X Z) μ ≠ ⊥}
  let S2 : Set (CharLattice k I) := {μ | μ ∉ S ∧ wt I (subquotRep X Z) μ ≠ ⊥}
  let N1 : Submodule k (Subquot X Z) := ⨆ μ ∈ S1, wt I (subquotRep X Z) μ
  let N2 : Submodule k (Subquot X Z) := ⨆ μ ∈ S2, wt I (subquotRep X Z) μ
  have hN1 : ∀ g, ∀ w ∈ N1, subquotRep X Z g w ∈ N1 := fun g => stable_iSup_wt hred hT hρ' S1 (fun μ hμ α hα n h =>
    ⟨(hS μ α hα n (hw _ hμ.2) (hw _ h)).1 hμ.1, h⟩) g
  have hN2 : ∀ g, ∀ w ∈ N2, subquotRep X Z g w ∈ N2 := fun g => stable_iSup_wt hred hT hρ' S2 (fun μ hμ α hα n h =>
    ⟨fun h0 => hμ.1 ((hS μ α hα n (hw _ hμ.2) (hw _ h)).2 h0), h⟩) g
  have hdis : N1 ⊓ N2 = ⊥ := ((iSupIndep_wt hT.isTorus (ρ := subquotRep X Z)).disjoint_biSup_biSup
    (s := S1) (t := S2) (Set.disjoint_left.2 fun μ h h' => h'.1 h.1)).eq_bot
  have hmem : ∀ {v : Subquot X Z} {μ : CharLattice k I} (_ : v ∈ wt I (subquotRep X Z) μ) (T : Set (CharLattice k I)) (_ : wt I (subquotRep X Z) μ ≠ ⊥ → μ ∈ T),
      v ∈ ⨆ μ ∈ T, wt I (subquotRep X Z) μ := fun {v μ} hv T h => by
    by_cases h0 : wt I (subquotRep X Z) μ = ⊥
    · rw [h0, Submodule.mem_bot] at hv; rw [hv]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (h h0) hv)
  let P1 := pullSub X Z N1 hN1
  let P2 := pullSub X Z N2 hN2
  have hY1 : Y ≤ P1 := by
    obtain ⟨v, hv, hvX, hvw⟩ := hvec le_rfl hYZ.le h1
    have h3 : v ∈ Y ⊓ P1 := ⟨hv, mem_pullSub.2 ⟨hYZ.le hv, hmem hvw S1 fun h => ⟨hμ, h⟩⟩⟩
    rcases hXY.eq_or_eq (le_inf hXY.le (le_pullSub hXZ N1 hN1)) inf_le_left with h4 | h4
    · rw [h4] at h3; exact absurd h3 hvX
    · exact inf_eq_left.1 h4
  have hinf : Y ⊓ P2 = X := by
    refine le_antisymm (fun v hv => ?_) (le_inf hXY.le (le_pullSub hXZ N2 hN2))
    obtain ⟨h3, h4⟩ := mem_pullSub.1 (hY1 hv.1)
    obtain ⟨h3', h5⟩ := mem_pullSub.1 hv.2
    have h6 : (Submodule.Quotient.mk ⟨v, h3⟩ : Subquot X Z) ∈ N1 ⊓ N2 := ⟨h4, h5⟩
    rw [hdis, Submodule.mem_bot] at h6
    exact mk_subquot_eq_zero.1 h6
  have hsup : Y ⊔ P2 = Z := by
    rcases hYZ.eq_or_eq le_sup_left (sup_le hYZ.le (pullSub_le N2 hN2)) with h3 | h3
    · obtain ⟨v, hv, hvY, hvw⟩ := hvec hXY.le le_rfl h2
      have h4 : v ∈ P2 := mem_pullSub.2 ⟨hv, hmem hvw S2 fun h => ⟨hν, h⟩⟩
      exact absurd ((le_sup_right.trans h3.le : P2 ≤ Y) h4) hvY
    · exact h3
  have h6 : X ⋖ P2 := by
    rw [← hinf]
    refine inf_covBy_of_covBy_sup_left ?_
    rw [hsup]; exact hYZ
  rw [← hsup]
  exact (compl_of_covBy hXY).sup hXY.le h6.le (compl_of_covBy h6)

include hred in
/-- If any two weights which differ by a multiple of a root are conjugate under the Weyl group, then the module is semisimple. -/
theorem isSemisimple_of_orbits [FiniteDimensional k V] (hρ : IsRational ρ) (hor : ∀ μ, ∀ α ∈ rootSet I hT.isTorus, ∀ n : ℕ, wt I ρ μ ≠ ⊥ → wt I ρ (μ + n • α) ≠ ⊥ →
    ∃ w : WeylGroup k I, w • μ = μ + n • α) : ρ.IsSemisimpleRepresentation := by
  refine isSemisimple_of_compl ?_
  by_contra hc
  obtain ⟨X, Y, Z, -, hXY, hYZ, -, hXZ⟩ := exists_covBy_covBy bot_le hc
  refine hXZ ?_
  obtain ⟨y, hy⟩ := exists_separates hT ρ
  obtain ⟨μ, h1, h2⟩ := exists_top_of_lt hT hρ hy hXY.lt
  obtain ⟨ν, h3, h4⟩ := exists_top_of_lt hT hρ hy hYZ.lt
  by_cases hμν : ν ∈ MulAction.orbit (WeylGroup k I) μ
  · -- both highest weights are the highest element of the orbit
    obtain ⟨w, rfl⟩ := hμν
    have h5 : w • μ = μ := by
      by_contra hne
      have h6 := h2 (w • μ) (by rwa [mult_smul, mult_smul]) hne
      have h7 := h4 μ (by rwa [← mult_smul w, ← mult_smul w μ Z]) (Ne.symm hne)
      exact lt_asymm h6 h7
    simp only [h5] at h3 h4
    refine compl_of_top hred hT hρ hy.1 hXY hYZ h1 h3 fun ν hν hne => ?_
    have h8 : mult ν X ≤ mult ν Y := mult_mono ν hXY.le
    rcases Nat.lt_or_ge (mult ν X) (mult ν Y) with h9 | h9
    · exact h2 ν h9 hne
    · exact h4 ν (by omega) hne
  · refine compl_of_separated hred hT hρ hXY hYZ (MulAction.orbit (WeylGroup k I) μ) (fun ν α hα n h5 h6 => ?_) h1 (MulAction.mem_orbit_self μ) h3 hμν
    obtain ⟨w, hw⟩ := hor ν α hα n h5 h6
    rw [← hw]
    exact ⟨fun h => MulAction.mem_orbit_of_mem_orbit w h, fun h => by
      have := MulAction.mem_orbit_of_mem_orbit w⁻¹ h
      rwa [inv_smul_smul] at this⟩

end GroupScheme
end AlgebraicGeometry
