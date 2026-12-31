import AlgGroups.Foundations.BaseChange

/-! # Cocharacters in a tower of ground fields

Identify the geometric fibres of G and G_E by cancelling the base
change in the Hopf algebra. This identifies the geometric point sets
for both choices of ground field.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable (F E k A : Type u) [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A]

local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))

/-- Coordinate change from the original geometric fibre to the iterated
base change. -/
noncomputable def towerEquiv : Gr ≃ₐc[k] Ge :=
  let e := (Algebra.TensorProduct.cancelBaseChange F E k k A).symm
  BialgEquiv.ofBijective (BialgHom.ofAlgHom e.toAlgHom
    (by
      ext a
      change Coalgebra.counit (R := k) (e ((1 : k) ⊗ₜ[F] a)) =
        Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[F] a)
      rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
      simp only [TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one,
        ← IsScalarTower.algebraMap_apply])
    (by
      ext a
      change TensorProduct.map e.toAlgHom.toLinearMap e.toAlgHom.toLinearMap
        (Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[F] a)) =
        Coalgebra.comul (R := k) (e ((1 : k) ⊗ₜ[F] a))
      rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, TensorProduct.comul_tmul,
        TensorProduct.comul_tmul, TensorProduct.comul_tmul,
        Bialgebra.comul_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        Algebra.TensorProduct.one_def]
      generalize Coalgebra.comul (R := F) a = z
      induction z using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]))
    e.bijective

theorem towerEquiv_tmul (x : k) (a : A) :
    towerEquiv F E k A (x ⊗ₜ[F] a) = x ⊗ₜ[E] (1 ⊗ₜ[F] a) := rfl

theorem towerEquiv_symm_tmul (x : k) (y : E) (a : A) :
    (towerEquiv F E k A).symm (x ⊗ₜ[E] (y ⊗ₜ[F] a)) = (y • x) ⊗ₜ[F] a :=
  (towerEquiv F E k A).injective (by
    change towerEquiv F E k A ((towerEquiv F E k A).symm _) = towerEquiv F E k A ((y • x) ⊗ₜ[F] a)
    rw [BialgEquiv.apply_symm_apply, towerEquiv_tmul, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one])

end AlgebraicGeometry.GroupScheme
