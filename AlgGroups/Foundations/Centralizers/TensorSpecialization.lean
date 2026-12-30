import AlgGroups.Foundations.Centralizers.TensorProductTests

/-! # A separating family stays separating after extension by any algebra -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {S T : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]

/-- Specialization of the right factor, leaving the left factor unchanged. -/
noncomputable def specializeRight (T : Type u) [CommRing T] [Algebra k T] (e : S →ₐ[k] k) :
    T ⊗[k] S →ₐ[k] T :=
  Algebra.TensorProduct.lift (AlgHom.id k T) ((Algebra.ofId k T).comp e) (fun _ _ => Commute.all _ _)

lemma specializeRight_tmul (e : S →ₐ[k] k) (t : T) (s : S) :
    specializeRight T e (t ⊗ₜ[k] s) = (e s) • t := by
  simp [specializeRight,Algebra.TensorProduct.lift_tmul,Algebra.smul_def,mul_comm]

lemma specializeRight_slice (e : S →ₐ[k] k) (f : Module.Dual k T) (x : T ⊗[k] S) :
    f (specializeRight T e x) = e (TensorProduct.lid k S (f.rTensor S x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul t s => simp [specializeRight_tmul,mul_comm]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem specializeRight_ext {idx : Type*} (e : idx → S →ₐ[k] k)
    (he : ∀ s, (∀ i, e i s = 0) → s = 0)
    {x y : T ⊗[k] S} (h : ∀ i, specializeRight T (e i) x = specializeRight T (e i) y) :
    x = y := by
  apply sub_eq_zero.mp
  apply TensorProduct.testPair_ext
  intro f g
  have hc (z : T ⊗[k] S) : TensorProduct.testPair f g z = g (TensorProduct.lid k S (f.rTensor S z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul t s => simp [TensorProduct.testPair_tmul]
    | add u v hu hv => simp only [map_add,hu,hv]
  rw [hc,show TensorProduct.lid k S (f.rTensor S (x-y)) = 0 from
    he _ (fun j => by rw [← specializeRight_slice,map_sub,h,sub_self,map_zero]),
    map_zero,map_zero]

theorem closure_tensor_ext (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    {x y : T ⊗[k] (A ⧸ vanishingIdeal k A Γ)}
    (h : ∀ g (hg : g ∈ Γ), specializeRight T (vanishingIdealLift k A Γ hg) x =
      specializeRight T (vanishingIdealLift k A Γ hg) y) : x = y :=
  specializeRight_ext (fun g : Γ => vanishingIdealLift k A Γ g.property)
    (fun _ hs => eq_zero_of_forall_vanishingIdealLift k A Γ fun g hg => hs ⟨g,hg⟩)
    (fun g => h g g.property)

end AlgebraicGeometry.GroupScheme
