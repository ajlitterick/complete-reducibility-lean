import CompleteReducibility.Relative.Descent.Conjugacy
import CompleteReducibility.Relative.Rationality.Descent.Compatibility

/-! # Restriction to the centraliser of a split torus

For a cocharacter c of K centralising H, test the parabolic
(P(d) ∩ L(c)) U(c). Projection of its witness gives a witness for
the full ambient P(d) with acting group K ∩ L(c).
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k]
  {K L : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)

private theorem rationalIn_inf_levi
    (he : L.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓ dynamicLevi k Gr c)
    (d : Cocharacter k (Spec[k] Gr)) :
    RationalIn F L d ↔ RationalIn F K d ∧ CocharFactorsThrough (dynamicLeviIdeal k Gr c) d := by
  have pt := cochar_mem_iff_eval L d
  rw [he] at pt
  simp only [RationalIn,pt,cochar_mem_iff_eval K,cocharFactorsThrough_iff_forall_cocharEval,
    killsIdeal_levi_iff_mem]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨⟨h,fun t => (h' t).1⟩,fun t => (h' t).2⟩
  · rintro ⟨⟨h,h'⟩,h''⟩
    exact ⟨h,fun t => ⟨h' t,h'' t⟩⟩

variable [Algebra.FiniteType F A]

theorem split_relative (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k Gr c)
    (he : L.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓ dynamicLevi k Gr c) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ IsRelativelyGCompletelyReducibleOver F L H := by
  have hL : IsDefinedOver F (L.pointsSubgroup (baseSpec k)) := by
    rw [he]
    exact hf.inf_levi hc.1 hc.eval_mem
  constructor
  · intro h
    apply RelativeCocharacterCriterionOver.descend hG hL
    rintro _ ⟨d,hd,rfl⟩ hp
    obtain ⟨hd',hcd⟩ := (rationalIn_inf_levi he d).mp hd
    obtain ⟨m,hm⟩ := hc.exists_nsmul_add hd' hcd
    obtain ⟨a,ha,_,hP,_⟩ := hm m le_rfl
    have hw := h.criterion hG _ ⟨a,ha,hP.symm⟩ ((le_inf hp hh).trans le_sup_left)
    obtain ⟨e,hr,hce,heq,hl⟩ := hw.project hG hc hd' hcd hh
    exact ⟨e,(rationalIn_inf_levi he e).mpr ⟨hr,hce⟩,heq,hl⟩
  · intro h
    apply RelativeCocharacterCriterionOver.descend hG hf
    refine RationalCRInLevi.criterion_of_compatible hG ?_ hc hh
      (fun _ hm _ _ _ hQ _ => hm.prop.1.compatible hG hK hf hQ)
    intro d hd hcd hp
    have hd' := (rationalIn_inf_levi he d).mpr ⟨hd,hcd⟩
    obtain ⟨e,hr,heq,hl⟩ := h.criterion hG _ ⟨d,hd',rfl⟩ hp
    obtain ⟨hr',hce⟩ := (rationalIn_inf_levi he e).mp hr
    exact ⟨e,hr',hce,by rw [heq],hl⟩

end AlgebraicGeometry.GroupScheme
