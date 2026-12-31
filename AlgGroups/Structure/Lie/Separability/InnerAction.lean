import AlgGroups.Structure.Lie.Separability.FiniteAction
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # Relative separability for inner actions

For a group that acts on K by inner automorphisms, compare the defining
equations of the scheme centraliser with those of an actual subgroup
of K acting by conjugation. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "C" H:max => centraliserPtsIdeal (k := k) H
local notation:max "L" I:max => pointDerivationKill (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

variable (K : Ideal A) [K.IsHopfIdeal k]
local notation:max "Z" => centraliserPoints k K
local notation:max "N" => normaliserPoints k K

omit [IsAlgClosed k] [Algebra.FiniteType k A] [K.IsHopfIdeal k] in
theorem separable_iff_kill (H : Subgroup (Pt A)) :
    IsSeparableFor K H ↔ L ((K ⊔ C H).radical) = L (K ⊔ C H) := by
  rw [IsSeparableFor,pointDerivationKill_sup,pointDerivationKill_centraliserPtsIdeal]

variable [_root_.IsReduced (A ⧸ K)]

theorem normalises_Z : N ≤ normalizer Z := by
  rw [normaliser_points_eq,centraliser_points_eq]
  exact (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer _)).mp inferInstance

private theorem sep_inside (X : Subgroup (Pt (A ⧸ K))) (hx : IsSeparablePts X) :
    IsSeparableFor K (X.map (inc K)) := by
  let U := X.map (inc K)
  have : (K ⊔ C U).radical.IsHopfIdeal k := relative_centraliser_hopf K U
  have : _root_.IsReduced (A ⧸ (K ⊔ C U).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  apply Submodule.eq_of_le_of_finrank_eq (relative_centraliser_lie_le K U)
  rw [← (pointDerivationQuotEquiv (k := k) (K ⊔ C U).radical).finrank_eq,
    algDim_eq_finrank_pointDerivation,algDim_quotient_radical,inf_comm]
  exact ((isSeparablePts_quotient_iff K X).mp hx).symm

omit [K.IsHopfIdeal k] in
private theorem centraliser_equations {D H : Subgroup (Pt A)}
    (h : ∀ g ∈ D, ∃ x ∈ H, x⁻¹ * g ∈ Z) : K ⊔ C D ≤ K ⊔ C H := by
  apply sup_le le_sup_left
  apply Ideal.span_le.mpr
  rintro _ ⟨g,hg,a,rfl⟩
  obtain ⟨x,hx,hc⟩ := h g hg
  have h₁ := conjAlgEquiv_sub_mem_of_mem_centraliserPoints K hc (conjAlgEquiv x a)
  rw [← AlgEquiv.trans_apply,← conjAlgEquiv_mul_eq_trans,mul_inv_cancel_left] at h₁
  have h₂ : conjAlgEquiv x a - a ∈ C H := Ideal.subset_span ⟨x,hx,a,rfl⟩
  rw [← sub_add_sub_cancel (conjAlgEquiv g a) (conjAlgEquiv x a) a]
  exact Ideal.add_mem _ (Ideal.mem_sup_left h₁) (Ideal.mem_sup_right h₂)

/-- Transfer separability from K to a subgroup of the ambient group
acting on K by inner automorphisms. -/
theorem separable_of_inner
    (habs : ∀ X : Subgroup (Pt (A ⧸ K)), IsSeparablePts X)
    (D : Subgroup (Pt A)) (hd : D ≤ V K ⊔ Z) : IsSeparableFor K D := by
  let X := (D ⊔ Z : Subgroup (Pt A)).comap (inc K)
  have hk : V K ≤ N := by rw [normaliser_points_eq]; exact le_normalizer
  have hn : V K ⊔ Z ≤ N := sup_le hk (by
    rw [normaliser_points_eq,centraliser_points_eq]
    exact centralizer_le_normalizer _)
  have e : K ⊔ C D = K ⊔ C (X.map (inc K)) := by
    apply le_antisymm
    · apply centraliser_equations K
      intro g hg
      have hm : g ∈ (↑(V K ⊔ Z) : Set (Pt A)) := hd hg
      rw [coe_mul_of_left_le_normalizer_right _ _ (hk.trans (normalises_Z K))] at hm
      obtain ⟨z,hz,w,hw,rfl⟩ := hm
      obtain ⟨x,hx⟩ := exists_kPointsPullHom_mk_eq K ((mem_killSubgroup_iff _ _).mp hz)
      have hx' : x ∈ X := by
        change inc K x ∈ D ⊔ Z
        rw [hx]
        have hh := (D ⊔ Z : Subgroup (Pt A)).mul_mem (mem_sup_left hg) (mem_sup_right (inv_mem hw))
        simpa using hh
      exact ⟨z,⟨x,hx',hx⟩, by simpa using hw⟩
    · apply centraliser_equations K
      rintro _ ⟨x,hx,rfl⟩
      have hm : inc K x ∈ (↑(D ⊔ Z) : Set (Pt A)) := hx
      rw [coe_mul_of_left_le_normalizer_right _ _ ((hd.trans hn).trans (normalises_Z K))] at hm
      obtain ⟨z,hz,w,hw,he⟩ := hm
      exact ⟨z,hz,by rw [← he, inv_mul_cancel_left]; exact hw⟩
  rw [separable_iff_kill,e,← separable_iff_kill]
  exact sep_inside K X (habs X)

end AlgebraicGeometry.GroupScheme
