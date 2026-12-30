import AlgGroups.Structure.Centralizers.CentralizerUniversal
import AlgGroups.Foundations.Diagonalisable
import AlgGroups.Structure.Dynamic.DynamicScheme

/-! # Centralizing a cocharacter on all coefficient extensions -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme


section Ring

variable {R A T : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing T] [Algebra R T]

noncomputable def laurentToTensor (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    GmHopf T →ₐ[R] T ⊗[R] GmHopf R :=
  (GmHopf.baseChangeFromBialgHom R T).toAlgHom.restrictScalars R

lemma laurentToTensor_const :
    (laurentToTensor R T).comp (laurentConst R T) =
      Algebra.TensorProduct.includeLeft (S := R) := by
  ext t
  exact (GmHopf.baseChangeFromBialgHom R T).toAlgHom.commutes t

lemma laurentToTensor_map :
    (laurentToTensor R T).comp (laurentMap R (Algebra.ofId R T)) =
      Algebra.TensorProduct.includeRight := by
  apply GmHopf.algHom_ext R
  change GmHopf.baseChangeFromBialgHom R T
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R T)
      (AddMonoidAlgebra.single (1 : ℤ) (1 : R))) = _
  rw [AddMonoidAlgebra.mapAlgHom_single,map_one]
  change (AddMonoidAlgebra.lift T (T ⊗[R] GmHopf R) ℤ _)
    (AddMonoidAlgebra.single (1 : ℤ) (1 : T)) = _
  rw [AddMonoidAlgebra.lift_single,one_smul]
  rfl

/-- The universal Levi condition is precisely commutation of two
independently extended points. No evaluations at ground units are needed. -/
theorem kills_levi_iff_commuteTensor (c : Cocharacter R (Spec[R] A))
    (x : WithConv (A →ₐ[R] T)) :
    KillsIdeal R A (dynamicLeviIdeal R A c) x ↔
      CommuteTensor (toConv (cocharAlg R c)) x := by
  rw [killsIdeal_levi_iff]
  change cocharT R T c * convPost R A (laurentConst R T) x * (cocharT R T c)⁻¹ =
    convPost R A (laurentConst R T) x ↔ _
  have hc : cocharT R T c = convPost R A (laurentMap R (Algebra.ofId R T))
      (toConv (cocharAlg R c)) := by rw [convPost_apply]; rfl
  rw [mul_inv_eq_iff_eq_mul,hc]
  constructor
  · intro h
    have he := congrArg (convPost R A (laurentToTensor R T)) h.symm
    rw [map_mul,map_mul,convPost_comp,convPost_comp,laurentToTensor_const,
      laurentToTensor_map] at he
    exact CommuteTensor.symm he
  intro h
  exact commuteTensor_iff.mp h (GmHopf T) _ _

end Ring

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

theorem kills_centraliser_iff_levi_le (I : Ideal A) (c : Cocharacter k (Spec[k] A)) :
    KillsIdeal k A (centraliserIdeal k A I) (toConv (cocharAlg k c)) ↔
      dynamicLeviIdeal k _ c ≤ I := by
  rw [kills_centraliserIdeal_iff_commuteTensor,← kills_levi_iff_commuteTensor]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq_zero_iff_mem

end AlgebraicGeometry.GroupScheme
