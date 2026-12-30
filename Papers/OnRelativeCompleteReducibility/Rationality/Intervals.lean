import Papers.OnRelativeCompleteReducibility.Rationality.Meets
import Papers.OnRelativeCompleteReducibility.Rationality.Opposition

/-! # Rational overgroups of opposite parabolics -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section Families

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀)))

abbrev RationalOvergroups (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) :=
  {Q : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) // IsRationalParabolic F K Q ∧ P ≤ Q}

def IsMaximalRationalParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  Maximal (fun Q => IsRationalParabolic F K Q ∧ Q ≠ ⊤) P

def maximalRationalOvergroups (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) :=
  {Q | IsMaximalRationalParabolic F K Q ∧ P ≤ Q}

def IsReconstructedRationalParabolic (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  IsRationalParabolic F K P ∧ P = sInf (maximalRationalOvergroups F K P)

/-- In disconnected groups we can instead exclude all Levi members. -/
def IsMaximalRationalNonLevi (P : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  Maximal (fun Q => IsRationalParabolic F K Q ∧ ¬ IsRLevi k (k ⊗[F] A₀) Q) P

end Families

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsMaximalRationalParabolic.reconstructed (h : IsMaximalRationalParabolic F K P) :
    IsReconstructedRationalParabolic F K P :=
  ⟨h.prop.1, le_antisymm (le_sInf fun _ h => h.2)
    (sInf_le (show P ∈ maximalRationalOvergroups F K P from ⟨h, le_rfl⟩))⟩

variable [IsAlgClosed k]

theorem RationalPartner.top_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) : Q = ⊤ ↔ P = ⊤ := by
  obtain ⟨a, -, rfl, rfl⟩ := h
  exact dynamicParabolic_neg_eq_top_iff hG _

variable [Algebra.FiniteType F A₀]

set_option maxHeartbeats 600000 in
/-- Rational opposition induces an order isomorphism of the entire
overgroup intervals. The isomorphism pairs rational opposites. -/
theorem RationalPartner.exists_orderIso (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) :
    ∃ f : RationalOvergroups F K P ≃o RationalOvergroups F K Q,
      ∀ S, RationalPartner F K S.val (f S).val := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  let X := RationalOvergroups F K (dynamicParabolic k (k ⊗[F] A₀) c)
  let Z := RationalOvergroups F K (dynamicParabolic k (k ⊗[F] A₀) c.neg)
  let r : X → Z → Prop := fun S T =>
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ S.val = dynamicParabolic k (k ⊗[F] A₀) d ∧
      T.val = dynamicParabolic k (k ⊗[F] A₀) d.neg ∧ CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d
  have hX : ∀ S, ∃ T, r S T := by
    intro S
    obtain ⟨d, hd, he, hcd⟩ := S.property.1.align hG hc S.property.2
    have hn := dynamicParabolic_neg_le hG hcd (S.property.2.trans he.le)
    exact ⟨⟨_, ⟨_, hd.neg, rfl⟩, hn⟩, d, hd, he, rfl, hcd⟩
  have hZ : ∀ T, ∃ S, r S T := by
    intro T
    obtain ⟨d, hd, he, hcd⟩ := T.property.1.align hG hc.neg T.property.2
    have hn := dynamicParabolic_neg_le hG hcd (T.property.2.trans he.le)
    rw [Cocharacter.neg_involutive] at hn
    rw [dynamicLeviIdeal_neg] at hcd
    exact ⟨⟨dynamicParabolic k (k ⊗[F] A₀) d.neg, ⟨d.neg, hd.neg, rfl⟩, hn⟩, d.neg, hd.neg, rfl,
      by rw [Cocharacter.neg_involutive]; exact he, CocharFactorsThrough.neg _ hcd⟩
  have hr : ∀ {S T S' T'}, r S T → r S' T' → (T ≤ T' ↔ S ≤ S') := by
    rintro S T S' T' ⟨d, -, he, ht, hd⟩ ⟨e, -, he', ht', hd'⟩
    have hl := dynamicLevi_le_of_dynamicParabolic_le hG hd (S.property.2.trans he.le)
    change T.val ≤ T'.val ↔ S.val ≤ S'.val
    rw [he, ht, he', ht']
    exact dynamicParabolic_neg_le_iff hG (cocharFactorsThrough_dynamicLevi_of_le hl hd')
  obtain ⟨f, hf⟩ := exists_orderIso_of_rel r hX hZ hr
  refine ⟨f, fun S => ?_⟩
  obtain ⟨d, hd, he, ht, -⟩ := hf S
  exact ⟨d, hd, he, ht⟩

/-- Any further restriction invariant under signed opposition can
be applied before taking inclusion-maximal members. -/
theorem RationalPartner.maximal_of_invariant (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) {p : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) → Prop}
    (hinv : ∀ {S T}, RationalPartner F K S T → (p S ↔ p T))
    (hp : Maximal (fun S => IsRationalParabolic F K S ∧ p S) P) :
    Maximal (fun S => IsRationalParabolic F K S ∧ p S) Q := by
  obtain ⟨f, hf⟩ := h.exists_orderIso hG
  refine ⟨⟨h.right, (hinv h).mp hp.prop.2⟩, ?_⟩
  rintro S ⟨hs, hps⟩ hle
  let T : RationalOvergroups F K Q := ⟨S, hs, hle⟩
  let U : RationalOvergroups F K Q := ⟨Q, h.right, le_rfl⟩
  have ht := hf (f.symm T)
  rw [f.apply_symm_apply] at ht
  have he := hp.2 ⟨(f.symm T).property.1, (hinv ht).mpr hps⟩ (f.symm T).property.2
  exact (show T ≤ U from f.symm.le_iff_le.mp (he.trans (f.symm U).property.2))

theorem RationalPartner.maximal (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) (hp : IsMaximalRationalParabolic F K P) :
    IsMaximalRationalParabolic F K Q :=
  h.maximal_of_invariant hG (p := fun S => S ≠ ⊤)
    (fun hst => not_congr (hst.top_iff hG).symm) hp

theorem RationalPartner.maximalNonLevi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) (hp : IsMaximalRationalNonLevi F K P) :
    IsMaximalRationalNonLevi F K Q :=
  h.maximal_of_invariant hG (p := fun S => ¬ IsRLevi k (k ⊗[F] A₀) S)
    (fun hst => not_congr (hst.geometric.isRLevi_iff hG)) hp

/-- Rational analogue of both parts of Lemma 2.7. Work directly in
the rational interval. No identification with geometric maxima enters. -/
theorem RationalPartner.reconstructed (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalPartner F K P Q) (hp : IsReconstructedRationalParabolic F K P) :
    IsReconstructedRationalParabolic F K Q := by
  obtain ⟨f, hf⟩ := h.exists_orderIso hG
  let T : RationalOvergroups F K Q :=
    ⟨sInf (maximalRationalOvergroups F K Q),
      h.right.sInf_of_le hG (fun _ h => ⟨h.1.prop.1, h.2⟩), le_sInf fun _ h => h.2⟩
  have hr : (f.symm T).val ≤ P := by
    refine le_trans ?_ hp.2.ge
    apply le_sInf
    rintro S ⟨hs, hle⟩
    let U : RationalOvergroups F K P := ⟨S, hs.prop.1, hle⟩
    change f.symm T ≤ U
    apply f.le_iff_le.mp
    rw [f.apply_symm_apply]
    exact sInf_le (show (f U).val ∈ maximalRationalOvergroups F K Q from
      ⟨(hf U).maximal hG hs, (f U).property.2⟩)
  let V : RationalOvergroups F K Q := ⟨Q, h.right, le_rfl⟩
  have hle : T ≤ V := f.symm.le_iff_le.mp (hr.trans (f.symm V).property.2)
  exact ⟨h.right, le_antisymm T.property.2 hle⟩

end AlgebraicGeometry.GroupScheme
