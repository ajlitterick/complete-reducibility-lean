import AlgGroups.Structure.Dynamic.ParabolicIntersection
import AlgGroups.Structure.RootDatum.PositiveCorootTransport

/-! # The positive coroot sum is fixed by every automorphism fixing the given cocharacter -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)

local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "Pt" => WithConv (A →ₐ[k] k)

include hT

private lemma stable_conjugate (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough T c)
    (e : A ≃ₐc[k] A) (h : ∀ t : kˣ, pull e.toBialgHom (cocharEval c t) = cocharEval c t) :
    ∃ q : Pt, KillsIdeal k A (dynamicLeviIdeal k A c) q ∧
      ∀ a, a ∈ T ↔ e (conjAlgEquiv q a) ∈ T := by
  let J := T.map (e.symm : A →+* A)
  have : J.IsHopfIdeal k := isHopfIdeal_map_bialgEquiv e.symm T
  have hJ := isMaxTorusIdeal_of_iff e.symm T J (mem_map_bialgEquiv_iff' e.symm T) hT
  have := hJ.isDomain
  have hiff (a : A) : a ∈ J ↔ e a ∈ T := mem_map_bialgEquiv_iff e.symm T a
  have hc' : CocharFactorsThrough J c := by
    apply (cocharFactorsThrough_iff_forall_cocharEval J c).mpr
    intro t a ha
    rw [← h t]
    exact (cocharFactorsThrough_iff_forall_cocharEval T c).mp hc t _ ((hiff a).mp ha)
  have : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  obtain ⟨q,hq,h₁,h₂⟩ := BMR.exists_conj_of_isMaxTorusIdeal (dynamicLeviIdeal k A c)
    hT hJ (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc)
    (dynamicLeviIdeal_le_of_cocharFactorsThrough hJ.toIsTorusIdeal hc')
  refine ⟨q,hq,fun a => ?_⟩
  rw [← hiff]
  constructor
  · intro ha
    refine mem_of_forall_killsIdeal (k := k) J fun y hy => ?_
    exact (congrArg (fun f : A →ₐ[k] k => f a) (comp_conjAlgEquiv y q)).trans (h₁ y hy a ha)
  · intro ha
    refine mem_of_forall_killsIdeal (k := k) T fun z hz => ?_
    have h₃ := (congrArg (fun f : A →ₐ[k] k => f a)
      (comp_conjAlgEquiv (q⁻¹ * z * q) q)).symm.trans (h₂ z hz _ ha)
    simpa [mul_assoc] using h₃

include hr

/-- Any automorphism of a connected reductive group fixing c also
fixes the sum of the coroots on which c has positive degree. -/
theorem positiveCorootSum_fixed (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough T c) (hd : CocharFactorsThrough T d)
    (he : cocharLatticeOf T d hd = positiveCorootSum T hr hT (cocharLatticeOf T c hc))
    (e : A ≃ₐc[k] A) (h : ∀ t : kˣ, pull e.toBialgHom (cocharEval c t) = cocharEval c t) :
    ∀ t : kˣ, pull e.toBialgHom (cocharEval d t) = cocharEval d t := by
  obtain ⟨q,hq,hT'⟩ := stable_conjugate T hT c hc e h
  have hlevi : dynamicLeviIdeal k A d ≤ dynamicLeviIdeal k A c := by
    apply (dynamicLeviIdeal_le_dynamicLeviIdeal_iff T hT.isTorus d c hd hc).mpr
    intro α hα hy
    rw [he]
    exact positiveCorootSum_zero T hr hT _ hα hy
  have hdq : KillsIdeal k A (dynamicLeviIdeal k A d) q := fun a ha => hq a (hlevi ha)
  let f := (conjBialgEquiv q).trans e
  have hf (x : Pt) : pull f.toBialgHom x = q * pull e.toBialgHom x * q⁻¹ :=
    WithConv.ofConv_injective (comp_conjAlgEquiv (pull e.toBialgHom x) q)
  have hf' (t : kˣ) : pull f.toBialgHom (cocharEval c t) = cocharEval c t := by
    rw [hf,h,← (killsIdeal_dynamicLeviIdeal_iff_commute c q).mp hq t,mul_inv_cancel_right]
  intro t
  have hfix := positiveCorootSum_fixed_of_stable T hr hT f hT' c d hc hd he hf' t
  rw [hf,mul_inv_eq_iff_eq_mul,(killsIdeal_dynamicLeviIdeal_iff_commute d q).mp hdq t] at hfix
  exact mul_left_cancel hfix

end AlgebraicGeometry.GroupScheme
