import CompleteReducibility.Relative.Descent.CommonTorus
import CompleteReducibility.Relative.Descent.GaloisAction

/-! # Linear return maps for the Galois action

Conjugate the Galois image of the regular rational cocharacter until
it commutes with the chosen one. Its minimality brings the whole
rational apartment back to the chosen torus.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A B : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra k B]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {f : (k ⊗[F] A) →ₐc[k] B} [IsAlgClosed k]
  {r : Cocharacter k (Spec[k] B)} {T : Ideal B} [T.IsHopfIdeal k]
  {L : Submodule ℤ (CocharLattice k T)}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable [Algebra.FiniteType k B] [IsDomain (B ⧸ T)]

private theorem additive_return (ha : ConnectedActor K f) (hT : IsTorus k (Spec[k] (B ⧸ T)))
    (γ : k ≃ₐ[F] k) (g : Pt Gr) (d : L → L)
    (hd : ∀ y : L, cocharPush f (torusCochar T hT (d y)) =
        cocharConj g (twistCochar γ (cocharPush f (torusCochar T hT y)))) :
    ∀ x y, d (x + y) = d x + d y := by
  intro x y
  apply Subtype.ext
  apply torusCochar_inj T hT
  apply ha.push_inj
  apply cochar_ext_eval
  intro t
  obtain ⟨u,rfl⟩ := twist_units_surj γ t
  have hmul (a b : L) (t : kˣ) :
      cocharEval (k := k) (cocharPush f (torusCochar T hT (a+b : L))) t =
      cocharEval (k := k) (cocharPush f (torusCochar T hT a)) t *
      cocharEval (k := k) (cocharPush f (torusCochar T hT b)) t := by
    simp only [Submodule.coe_add,push_eval,torusCochar_add,map_mul]
  rw [hmul,hd,hd,hd,cocharEval_cocharConj,cocharEval_cocharConj,cocharEval_cocharConj,
    ← twist_eval,← twist_eval,← twist_eval,hmul,map_mul]
  group

variable [Algebra.FiniteType F A] [IsDomain B] [Normal F E]

theorem RegularOver.return_map (hr : RegularOver E K f r T)
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hL : IsRationalLattice E K f hr.torus.isTorus L) (γ : k ≃ₐ[F] k) :
    ∃ (i : actorPoints E K f) (d : L →ₗ[ℤ] L), ∀ y : L,
      cocharPush f (torusCochar T hr.torus.isTorus (d y)) =
        cocharConj (pull f i.val) (twistCochar γ (cocharPush f (torusCochar T hr.torus.isTorus y))) := by
  obtain ⟨i,hi⟩ := (hr.rat.twist γ hf).move_to hG hK hf ha hr.rat
  let c : L → Cocharacter k (Spec[k] Gr) := fun y => cocharPush f (torusCochar T hr.torus.isTorus y)
  have hex (y : L) : ∃ z : L, c z = cocharConj (pull f i.val) (twistCochar γ (c y)) := by
    have hy : YIn E K (c y) := (hL _).mp y.property
    apply hr.torus_of_commute ha hL ((hy.twist γ hf).conj i.property)
    apply cocharFactorsThrough_dynamicLevi_of_le _ hi
    apply conj_le_levi
    apply twist_le_levi
    apply hr.minimal _ hy
    have hm := cocharFactorsThrough_dynamicLeviIdeal_of_torus T hr.torus.isTorus hr.mem
      (torusCochar_mem T hr.torus.isTorus y)
    simp only [c, cocharFactorsThrough_iff_forall_cocharEval, push_eval, killsIdeal_levi_iff,
      kPointsPullHom_mem_leviSubgroup_cocharPush_iff f ha.surj] at hm ⊢
    exact hm
  choose d hd using hex
  exact ⟨i,(AddMonoidHom.mk' d (additive_return ha _ _ _ d hd)).toIntLinearMap,hd⟩

omit [Algebra.FiniteType F A] [Algebra.FiniteType k B] [IsDomain B] [IsAlgClosed k] in
theorem twist_actor (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    (γ : k ≃ₐ[F] k) (i : actorPoints E K f) :
    ∃ j : actorPoints E K f, pull f j.val = twist γ (pull f i.val) := by
  obtain ⟨v,hv⟩ := hs γ i.val
  have hv' : v ∈ actorPoints E K f := by
    change pull f v ∈ pointsOver E K
    rw [hv]
    exact twist_pointOver γ hf i.property
  exact ⟨⟨v,hv'⟩,hv⟩

variable [Normal F k]

theorem RegularOver.compatible (hr : RegularOver E K f r T)
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    (hL : IsRationalLattice E K f hr.torus.isTorus L) (σ : E ≃ₐ[F] E) :
    ∃ (d : L →ₗ[ℤ] L) (τ : actorPoints E K f → actorPoints E K f), ∀ i y,
      actOver hf σ (hL.chart i y) = hL.chart (τ i) (d y) := by
  obtain ⟨u,d,hd⟩ := hr.return_map hG hK hf ha hL (σ.liftNormal k)
  choose j hj using twist_actor (E := E) hf hs (σ.liftNormal k)
  refine ⟨d,fun i => j i * u⁻¹,fun i y => ?_⟩
  apply Subtype.ext
  change twistCochar (σ.liftNormal k) (cocharConj (pull f i.val)
    (cocharPush f (torusCochar T hr.torus.isTorus y))) = cocharConj
      (pull f ((j i).val * u.val⁻¹)) (cocharPush f (torusCochar T hr.torus.isTorus (d y)))
  rw [twistCochar_conj,hd,map_mul,map_inv,hj,cocharConj_cocharConj,inv_mul_cancel_right]

end AlgebraicGeometry.GroupScheme
