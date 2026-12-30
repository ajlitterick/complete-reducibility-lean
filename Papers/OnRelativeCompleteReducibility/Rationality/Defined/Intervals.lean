import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Opposite

/-! # Opposition on the family of defined overgroups

The geometric order isomorphism from Run 1 preserves definedness
above a defined opposite pair. For reconstruction it suffices to
take the meet in the geometric interval.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

variable {S T : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

/-- Every pair of opposite overgroups is aligned with the smaller
pair, since the common Levi of the smaller pair lies in the larger one. -/
theorem DefinedPartner.defined_above (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedPartner F K P Q) (hst : IsRelativeParabolicPartner k (k ⊗[F] A₀) K S T)
    (hp : P ≤ S) (hq : Q ≤ T) (hs : IsDefinedOver F S) : IsDefinedOver F T := by
  have := isReduced_of_isReductive hG
  obtain ⟨⟨a, rfl, rfl⟩, ha, hb⟩ := h
  obtain ⟨b, rfl, rfl⟩ := hst
  have hl := inf_le_inf hp hq
  rw [dynamicParabolic_inter_neg, dynamicParabolic_inter_neg] at hl
  have hc := cocharFactorsThrough_dynamicLevi_of_le hl (cocharFactorsThrough_dynamicLeviIdeal _)
  exact isDefinedOver_opposite hG hs (isDefinedOver_levi_of_le hG
    (isDefinedOver_levi_of_opposite ha hb) hs hp hc.levi_symm)

theorem DefinedPartner.above_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedPartner F K P Q) (hst : IsRelativeParabolicPartner k (k ⊗[F] A₀) K S T)
    (hp : P ≤ S) (hq : Q ≤ T) : IsDefinedOver F S ↔ IsDefinedOver F T :=
  ⟨h.defined_above hG hst hp hq, h.symm.defined_above hG hst.symm hq hp⟩

omit [Algebra.FiniteType F A₀] in
theorem DefinedPartner.top_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedPartner F K P Q) : Q = ⊤ ↔ P = ⊤ := by
  obtain ⟨⟨a, rfl, rfl⟩, -⟩ := h
  exact dynamicParabolic_neg_eq_top_iff hG _

theorem DefinedPartner.maximal (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedPartner F K P Q) (hp : IsMaximalDefinedParabolic F K P) :
    IsMaximalDefinedParabolic F K Q := by
  refine ⟨⟨h.right, mt (h.top_iff hG).mp hp.1.2⟩, ?_⟩
  rintro S ⟨⟨hs, hfs⟩, hn⟩ hle
  obtain ⟨T, ht, hpt, he, he'⟩ := h.1.exists_overgroup hG hs hle
  have hft := h.symm.defined_above hG ht hle hpt hfs
  exact he.mp (hp.le_of_ge ⟨⟨ht.right, hft⟩, mt he'.mp hn⟩ hpt)

set_option maxHeartbeats 500000 in
theorem DefinedPartner.reconstructed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : DefinedPartner F K P Q) (hp : IsReconstructedDefinedParabolic F K P) :
    IsReconstructedDefinedParabolic F K Q := by
  obtain ⟨f, hf⟩ := h.1.exists_orderIso hG
  let T : RelativeOvergroups k (k ⊗[F] A₀) K Q :=
    ⟨sInf (maximalDefinedOvergroups F K Q),
      h.1.right.sInf_of_le hG (fun _ h => ⟨h.1.prop.1.1, h.2⟩), le_sInf fun _ h => h.2⟩
  have hr : (f.symm T).val ≤ P := by
    refine le_trans ?_ hp.2.ge
    apply le_sInf
    rintro S ⟨hs, hle⟩
    let U : RelativeOvergroups k (k ⊗[F] A₀) K P := ⟨S, hs.prop.1.1, hle⟩
    have hst : DefinedPartner F K S (f U).val :=
      ⟨hf U, hs.1.1.2, h.defined_above (S := S) (T := (f U).val) hG (hf U) hle (f U).property.2 hs.1.1.2⟩
    change f.symm T ≤ U
    apply f.le_iff_le.mp
    rw [f.apply_symm_apply]
    exact sInf_le (show (f U).val ∈ maximalDefinedOvergroups F K Q from
      ⟨hst.maximal hG hs, (f U).property.2⟩)
  let V : RelativeOvergroups k (k ⊗[F] A₀) K Q := ⟨Q, h.1.right, le_rfl⟩
  have hle : T ≤ V := f.symm.le_iff_le.mp (hr.trans (f.symm V).property.2)
  exact ⟨h.right, le_antisymm T.property.2 hle⟩

end AlgebraicGeometry.GroupScheme
