import AlgGroups.Structure.Lie.Separability.InnerAction

/-! # Separability under finite extensions

The Lie algebra of the reduced centraliser of D = H ∩ J in K is
H-stable when J is normalised by H. Taking fixed points of H / D,
whose order is invertible, gives relative separability for H. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "C" H:max => centraliserPtsIdeal (k := k) H
local notation:max "L" I:max => pointDerivationKill (k := k) I

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private theorem reduced_centraliser_points (K : Ideal A) [K.IsHopfIdeal k]
    (D : Subgroup Pt) [(K ⊔ C D).radical.IsHopfIdeal k] :
    V ((K ⊔ C D).radical) = V K ⊓ centralizer D := by
  ext x
  rw [mem_killSubgroup_iff,mem_inf,mem_killSubgroup_iff,
    ← forall_ofConv_centraliserPtsIdeal_iff]
  change _ ↔ KillsIdeal k A K x ∧ KillsIdeal k A (C D) x
  rw [← CommutingCocharacters.killsIdeal_sup_iff]
  exact ⟨fun h a ha => h a (Ideal.le_radical ha),
    fun h a ⟨n,hn⟩ => eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow]; exact h _ hn)⟩

variable [_root_.IsReduced A] (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]

private theorem sep_extension (H J : Subgroup Pt)
    (hn : H ≤ normaliserPoints k K)
    (hj : H ≤ normalizer J) (hi : ((J.relIndex H : ℕ) : k) ≠ 0)
    (hd : IsSeparableFor K (H ⊓ J)) : IsSeparableFor K H := by
  let D := H ⊓ J
  let Y := (K ⊔ C D).radical
  have : Y.IsHopfIdeal k := relative_centraliser_hopf K D
  have : _root_.IsReduced (A ⧸ Y) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have he : V Y = V K ⊓ centralizer D := reduced_centraliser_points K D
  have hdc : H ⊓ J ≤ centraliserPoints k Y := by
    rw [centraliser_points_eq,he]
    intro x hx
    rw [mem_centralizer_iff]
    exact fun y hy => ((mem_centralizer_iff.mp hy.2) x hx).symm
  have hny : H ≤ normaliserPoints k Y := by
    rw [normaliser_points_eq,he]
    rw [normaliser_points_eq] at hn
    have hnd : H ≤ normalizer D := (le_inf H.le_normalizer hj).trans
      inf_normalizer_le_normalizer_inf
    have hnc := (normal_subgroupOf_iff_le_normalizer
      (centralizer_le_normalizer (D : Set Pt))).mp inferInstance
    exact (le_inf hn (hnd.trans hnc)).trans inf_normalizer_le_normalizer_inf
  have hr := radical_of_finite_action Y H J hny hj hdc hi
  have hle : (K ⊔ C H).radical ≤ Y ⊔ C H :=
    hr.radical_le_iff.mpr (sup_le_sup_right (le_sup_left.trans Ideal.le_radical) _)
  apply le_antisymm (relative_centraliser_lie_le K H)
  apply le_trans _ (pointDerivationKill_anti hle)
  rw [pointDerivationKill_sup,pointDerivationKill_centraliserPtsIdeal,
    show L Y = L K ⊓ lieFixed D from hd]
  exact fun _ hx => ⟨⟨hx.1,fun g hg => hx.2 g hg.1⟩,hx.2⟩

/-- The remaining input is separability for subgroups of the connected
actor in the absolute case. The intermediate normal subgroup acts on K
by inner automorphisms. -/
theorem separable_of_absolute
    (habs : ∀ X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k)), IsSeparablePts X)
    (H : Subgroup Pt) (hn : H ≤ normaliserPoints k K)
    (hi : (((V K ⊔ centraliserPoints k K : Subgroup Pt).relIndex H : ℕ) : k) ≠ 0) :
    IsSeparableFor K H := by
  let J := V K ⊔ centraliserPoints k K
  have hj : H ≤ normalizer J :=
    (le_inf (hn.trans (normaliser_points_eq K).le) (hn.trans (normalises_Z K))).trans
      (inf_normalizer_le_normalizer_sup _ _)
  exact sep_extension K H J hn hj hi (separable_of_inner K habs _ inf_le_right)

end AlgebraicGeometry.GroupScheme
