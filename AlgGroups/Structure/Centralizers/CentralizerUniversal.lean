import AlgGroups.Structure.Tori.ToriRigidity
import AlgGroups.Structure.Dynamic.Dynamic

/-! # A universal pair of points for the scheme centralizer -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Ring

variable {k A : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
    {S T : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    {x : WithConv (A →ₐ[k] T)} {y : WithConv (A →ₐ[k] S)}

/-- Independent coefficient extensions to the tensor product. -/
def CommuteTensor (x : WithConv (A →ₐ[k] T)) (y : WithConv (A →ₐ[k] S)) : Prop :=
  Commute (convPost k A (Algebra.TensorProduct.includeLeft (B := S) (S := k)) x)
    (convPost k A (Algebra.TensorProduct.includeRight (A := T)) y)

theorem commuteTensor_iff :
    CommuteTensor x y ↔ ∀ (U : Type u) [CommRing U] [Algebra k U]
      (a : T →ₐ[k] U) (b : S →ₐ[k] U), Commute (convPost k A a x) (convPost k A b y) := by
  refine ⟨fun h U _ _ a b => ?_,fun h => h _ _ _⟩
  let φ := Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  unfold CommuteTensor at h
  have he := h.map (convPost k A φ)
  rwa [convPost_comp,convPost_comp,Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight'] at he

lemma CommuteTensor.symm (h : CommuteTensor x y) : CommuteTensor y x :=
  commuteTensor_iff.mpr fun U _ _ a b => (commuteTensor_iff.mp h U b a).symm

lemma convPost_quotient_factor (I : Ideal A) (hy : KillsIdeal k A I y) :
    convPost k A (Ideal.Quotient.liftₐ I y.ofConv hy) (toConv (Ideal.Quotient.mkₐ k I)) = y := by
  rw [convPost_apply]
  rfl

end Ring

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {S T : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    {x : WithConv (A →ₐ[k] T)} {y : WithConv (A →ₐ[k] S)}

theorem kills_centraliserIdeal_iff_commuteTensor (I : Ideal A) :
    KillsIdeal k A (centraliserIdeal k A I) x ↔
      CommuteTensor x (toConv (Ideal.Quotient.mkₐ k I)) := by
  rw [killsIdeal_centraliserIdeal_iff,commuteTensor_iff]
  constructor
  · intro h U _ _ a b
    have hb : KillsIdeal k A I (convPost k A b (toConv (Ideal.Quotient.mkₐ k I))) := by
      rw [convPost_apply]
      intro z hz
      change b (Ideal.Quotient.mk I z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
    obtain ⟨z⟩ := x
    rw [convPost_apply]
    exact mul_inv_eq_iff_eq_mul.mp (h U a _ hb)
  intro h U _ _ a z hz
  have he := h U a (Ideal.Quotient.liftₐ I z.ofConv hz)
  rw [convPost_quotient_factor I hz] at he
  obtain ⟨f⟩ := x
  rw [convPost_apply] at he
  exact mul_inv_eq_iff_eq_mul.mpr he

end AlgebraicGeometry.GroupScheme
