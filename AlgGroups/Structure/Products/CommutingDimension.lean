import AlgGroups.Foundations.Dimension

/-! # Dimension of the product of two connected commuting subgroups

Multiplication identifies the coordinate algebra of the closure of XY
with a subalgebra of the tensor product. This gives connectedness
and the dimension bound needed to split the Lie algebra. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Pointwise TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "I" X:max => vanishingIdeal k A X
local notation:max "CR" X:max => A ⧸ (I X)

private noncomputable def mulHom (X Y : Subgroup (Pt A)) : A →ₐ[k] ((CR X) ⊗[k] (CR Y)) :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (I X)) (Ideal.Quotient.mkₐ k (I Y))).comp
    (Bialgebra.comulAlgHom k A)

private theorem eval_mulHom (X Y : Subgroup (Pt A)) {x y : Pt A} (hx : x ∈ X) (hy : y ∈ Y)
    (a : A) : vanishingIdealLift k A Y hy
      (evalLeftAlgHom (vanishingIdealLift k A X hx) (mulHom X Y a)) = (x * y).ofConv a := by
  have hcomp : ((vanishingIdealLift k A Y hy).comp
      (evalLeftAlgHom (vanishingIdealLift k A X hx))).toLinearMap ∘ₗ
      TensorProduct.map (Ideal.Quotient.mkₐ k (I X)).toLinearMap
        (Ideal.Quotient.mkₐ k (I Y)).toLinearMap =
      (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp [evalLeftAlgHom_tmul, smul_eq_mul]
  exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)

private theorem ker_mulHom (X Y : Subgroup (Pt A)) (hn : X ≤ normalizer Y) :
    RingHom.ker (mulHom X Y).toRingHom = I (X ⊔ Y) := by
  ext a
  rw [RingHom.mem_ker]
  change mulHom X Y a = 0 ↔ _
  constructor
  · intro h z hz
    change z ∈ (↑(X ⊔ Y) : Set (Pt A)) at hz
    rw [coe_mul_of_left_le_normalizer_right _ _ hn] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [← eval_mulHom X Y hx hy,h,map_zero,map_zero]
  · intro h
    let b := Module.Basis.ofVectorSpace k (CR Y)
    apply eq_zero_of_forall_tensorBasisCoord_eq_zero b
    intro i
    apply eq_zero_of_forall_vanishingIdealLift k A X
    intro x hx
    rw [← basis_coord_evalLeftAlgHom]
    have hz : evalLeftAlgHom (vanishingIdealLift k A X hx) (mulHom X Y a) = 0 := by
      apply eq_zero_of_forall_vanishingIdealLift k A Y
      intro y hy
      rw [eval_mulHom]
      exact h _ ((X ⊔ Y).mul_mem (mem_sup_left hx) (mem_sup_right hy))
    rw [hz,map_zero]

variable [IsAlgClosed k] [Algebra.FiniteType k A]

theorem product_dim (X Y : Subgroup (Pt A)) [IsDomain (CR X)] [IsDomain (CR Y)]
    (hn : X ≤ normalizer Y) :
    IsDomain (CR (X ⊔ Y)) ∧ algDim (CR (X ⊔ Y)) ≤ algDim (CR X) + algDim (CR Y) := by
  have : IsDomain ((CR X) ⊗[k] (CR Y)) := isDomain_tensorProduct_of_isAlgClosed
  have : Algebra.FiniteType k ((CR X) ⊗[k] (CR Y)) := algebraFiniteType_tensorProduct
  have he := ker_mulHom X Y hn
  have : (I (X ⊔ Y)).IsPrime := he ▸ RingHom.ker_isPrime (mulHom X Y).toRingHom
  refine ⟨inferInstance, ?_⟩
  let f := Ideal.Quotient.liftₐ (I (X ⊔ Y)) (mulHom X Y) (fun _ ha => he.ge ha)
  have hi : Function.Injective f :=
    RingHom.lift_injective_of_ker_le_ideal _ (fun _ ha => he.ge ha) he.le
  obtain ⟨s,hs,h⟩ := fiber_dimension_generic f hi
  obtain ⟨y, hy⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hs
  rw [← algDim_tensorProduct (k := k),(h y hy).2]
  exact Nat.le_add_right _ _

end AlgebraicGeometry.GroupScheme
