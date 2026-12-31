import AlgGroups.Structure.Dynamic.DynamicSmooth
import AlgGroups.Structure.Lie.Separability.IdentityComponent
import AlgGroups.Structure.Radical.UnipotentRadicalRelative

/-! # Fixed points of a finite quotient

The final fixed-point step in Theorem 5.4. Conjugation on a reduced
closed group Y factors through a quotient of H of invertible order.
Consequently its scheme-theoretic fixed subgroup in Y is reduced. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]

local notation:max "Pt" => WithConv (A →ₐ[k] k)

private theorem action_ideal (Y : Ideal A) [Y.IsHopfIdeal k] [_root_.IsReduced (A ⧸ Y)]
    (H : Subgroup Pt) (hn : H ≤ normaliserPoints k Y)
    {Q : Type u} (π : H → Q) (hs : Function.Surjective π)
    (ρ : Q → (A ⧸ Y →ₐc[k] A ⧸ Y))
    (hr : ∀ g : H, ρ (π g) = quotConj Y ⟨g.1,hn g.2⟩) :
    (centraliserPtsIdeal H).map (Ideal.Quotient.mk Y) =
      fixedIdeal k (A ⧸ Y) (fun g => (ρ g).toAlgHom) := by
  rw [centraliserPtsIdeal,Ideal.map_span,fixedIdeal]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨g,hg,b,rfl⟩,rfl⟩
    refine ⟨π ⟨g,hg⟩,Ideal.Quotient.mk Y b,?_⟩
    rw [map_sub,hr]
    rfl
  · rintro ⟨q,b,rfl⟩
    obtain ⟨g,rfl⟩ := hs q
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨_,⟨g.1,g.2,b,rfl⟩,?_⟩
    rw [map_sub,hr]
    rfl

theorem radical_of_finite_action (Y : Ideal A) [Y.IsHopfIdeal k] [_root_.IsReduced (A ⧸ Y)]
    (H L : Subgroup Pt) (hn : H ≤ normaliserPoints k Y)
    (hL : H ≤ normalizer L) (hC : H ⊓ L ≤ centraliserPoints k Y)
    (hi : ((L.relIndex H : ℕ) : k) ≠ 0) : (Y ⊔ centraliserPtsIdeal H).IsRadical := by
  classical
  let D := L.subgroupOf H
  have : D.Normal := normal_subgroupOf_iff_le_normalizer_inf.mpr
    ((le_inf hL H.le_normalizer).trans inf_normalizer_le_normalizer_inf)
  let Q := H ⧸ D
  let π : H →* Q := QuotientGroup.mk' D
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  choose r hr using (show Function.Surjective π from hs)
  let α : H →* normaliserPoints k Y := inclusion hn
  let ρ := fun q : Q => quotConj Y (α (r q))
  have lift (g : H) : ρ (π g) = quotConj Y (α g) := by
    have hd : g⁻¹ * r (π g) ∈ D := QuotientGroup.eq.mp (hr (π g)).symm
    have hc : (α (g⁻¹ * r (π g))).1 ∈ centraliserPoints k Y := hC ⟨(g⁻¹ * r (π g)).2,hd⟩
    apply BialgHom.ext
    intro a
    have e := quotConj_eq_self_of_mem_centraliserPoints Y _ hc (quotConj Y (α g) a)
    rw [← quotConj_mul,← map_mul,mul_inv_cancel_left] at e
    exact e
  have hone : ∀ a, ρ 1 a = a := by
    intro a
    rw [← map_one π,lift,map_one,quotConj_one]
  have hmul : ∀ g h : Q, ∀ a, ρ (g*h) a = ρ h (ρ g a) := by
    intro g h a
    obtain ⟨x,rfl⟩ := hs g
    obtain ⟨y,rfl⟩ := hs h
    rw [← map_mul,lift,lift,lift,map_mul,quotConj_mul]
  have hc : Nat.card Q ≠ 0 := fun he => hi (by change (Nat.card Q : k) = 0; rw [he,Nat.cast_zero])
  have : Finite Q := Nat.finite_of_card_ne_zero hc
  let := Fintype.ofFinite Q
  have hi' : (Fintype.card Q : k) ≠ 0 := by rw [← Nat.card_eq_fintype_card]; exact hi
  have : Algebra.Smooth k (A ⧸ Y) := smooth_of_reduced_hopfAlgebra
  have := formallySmooth_of_fixed_finite_p'_action hi' ρ hone hmul
  have hrad : (fixedIdeal k (A ⧸ Y) (fun q => (ρ q).toAlgHom)).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_formallySmooth (k := k))
  rw [← action_ideal Y H hn π hs ρ lift] at hrad
  have h := hrad.comap (Ideal.Quotient.mk Y)
  rw [comap_map_mk_eq_sup,sup_comm] at h
  exact h

end AlgebraicGeometry.GroupScheme
