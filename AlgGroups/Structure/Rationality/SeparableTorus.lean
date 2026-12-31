import Mathlib.FieldTheory.SeparableClosure
import AlgGroups.Structure.Isogeny.RationalLift
import AlgGroups.Structure.Rationality.ScalarExtension

/-! # Cocharacters of an F-torus split over the separable closure

Over a purely inseparable algebraic closure, the two tensor-square
pullbacks of a cocharacter of a torus commute. We can therefore use
descent for commuting cocharacters.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F k] [CommRing A] [HopfAlgebra F A]
  [IsAlgClosed k] [Algebra.FiniteType F A]
  {S : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)

/-- A cocharacter central in a defined subgroup descends through a
purely inseparable extension. -/
private theorem pure_central [IsPurelyInseparable F k]
    (hs : IsDefinedOver F S) (hc : ∀ t, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ S)
    (hl : S ≤ dynamicLevi k Gr c) : RationalCochar F c := by
  apply descend_commuting_cochar
  · intro a n γ
    exact AlgHom.congr_fun (Subsingleton.elim γ.toAlgHom (AlgHom.id F k)) _
  intro x
  let T := k ⊗[F] k
  let φ : k →ₐ[F] T := Algebra.TensorProduct.includeLeft
  let ψ : k →ₐ[F] T := Algebra.TensorProduct.includeRight
  let e := extPts F k A (GmHopf T)
  let u := convPost k Gr (laurentMap k (Algebra.ofId k T)) (toConv (cocharAlg k c))
  let v := e.symm (convPost F A (laurentMap F ψ) x)
  have hu : e u = convPost F A (laurentMap F φ) x := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    unfold e u x
    rw [extPts_apply,convPost_ofConv_apply,convPost_ofConv_apply,extPts_apply]
    ext n
    rw [laurentMap_coeff, laurentMap_coeff]
    rfl
  have hv : e v = convPost F A (laurentMap F ψ) x := e.apply_symm_apply _
  let I := vanishingIdeal k Gr (algPoints (A := Gr) S)
  have hle : dynamicLeviIdeal k Gr c ≤ I := fun a ha y hy =>
    (killsIdeal_levi_iff_mem c y).mpr (hl hy) a ha
  have hf : CocharFactorsThrough I c := (cocharFactorsThrough_iff_forall_cocharEval I c).mpr
    fun t a ha => ha _ (hc t)
  have hk : KillsIdeal k Gr I v := by
    obtain ⟨J,hJ⟩ := hs.2
    intro z hz
    unfold I at hz
    rw [hJ] at hz
    apply eq_zero_of_mem_map v.ofConv.toLinearMap _ hz
    intro a ha
    change (e v).ofConv a = 0
    rw [hv,convPost_ofConv_apply]
    have h : (1 : k) ⊗ₜ[F] a ∈ I := by
      unfold I
      rw [hJ]
      exact Ideal.mem_map_of_mem _ ha
    change laurentMap F ψ (cocharAlg k c (1 ⊗ₜ[F] a)) = 0
    rw [hf _ h,map_zero]
  have ht := (kills_levi_iff_commuteTensor c v).mp (fun a ha => hk a (hle ha))
  have comm : Commute u v := by
    have h := commuteTensor_iff.mp ht (GmHopf T) (laurentMap k (Algebra.ofId k T))
      (AlgHom.id _ _)
    have eId : convPost k Gr (AlgHom.id k (GmHopf T)) v = v := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro y
      rw [convPost_ofConv_apply, AlgHom.id_apply]
    rw [eId] at h
    exact h
  rw [← hu, ← hv]
  exact comm.map e

omit [IsAlgClosed k] [Algebra.FiniteType F A] in
theorem transfer_levi {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
    (e : B ≃ₐc[k] C) (a : Cocharacter k (Spec[k] C)) :
    (dynamicLevi k C a).map (transferPoints (A := C) (B := B) e) =
      dynamicLevi k B (transferCochar e a) := by
  ext y
  obtain ⟨x,rfl⟩ := (transferPoints_bijective e).2 y
  rw [mem_map_iff_mem (transferPoints_bijective e).1,transferPoints_mem_levi]

omit [Algebra.FiniteType F A] in
private theorem pure_transfer {D : Type u} [Algebra E k] [IsPurelyInseparable E k]
    [CommRing D] [HopfAlgebra E D] [Algebra.FiniteType E D]
    (e : (k ⊗[E] D) ≃ₐc[k] Gr)
    (hs : IsDefinedOver E (S.map (transferPoints (A := Gr) (B := k ⊗[E] D) e)))
    (hc : ∀ t, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ S)
    (hl : S ≤ dynamicLevi k Gr c) :
    RationalCochar (k := k) (A₀ := D) E (transferCochar e c) := by
  apply pure_central hs
  · intro t
    rw [transferCochar,← affinePoints_cocharEval]
    exact ⟨_,hc t,rfl⟩
  · rw [← transfer_levi]
    exact Subgroup.map_mono hl

variable [Algebra F E] [Algebra E k] [IsScalarTower F E k] [IsPurelyInseparable E k]

theorem separable_central (hs : IsDefinedOver F S)
    (hc : ∀ t, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ S)
    (hl : S ≤ dynamicLevi k Gr c) : RationalAt E c := by
  have h := defined_in_tower E hs
  apply (rationalAt_iff E c).mpr
  exact pure_transfer (F := F) (E := E) (A := A) (D := E ⊗[F] A) (k := k) (S := S) (c := c)
    (towerEquiv F E k A).symm h hc hl

end AlgebraicGeometry.GroupScheme
