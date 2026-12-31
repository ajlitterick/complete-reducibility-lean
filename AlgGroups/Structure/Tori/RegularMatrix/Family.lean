import AlgGroups.Structure.Tori.RegularMatrix.Functions

/-! # Parameterising the conjugates of a linear space of matrices -/

open AlgebraicGeometry WithConv
open scoped Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k : Type u} [Field k] {n : Type} [Fintype n]
local notation "Mat" => Matrix n n k

private theorem matrix_family (E : Submodule k Mat) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (Y : Matrix n n B),
      ∀ D : Mat, D ∈ E ↔ ∃ z : B →ₐ[k] k, Y.map z = D := by
  classical
  let b := Module.finBasis k E
  let B := MvPolynomial (Fin (Module.finrank k E)) k
  let Y : Matrix n n B := Matrix.of fun i j => ∑ l, (b l).val i j • MvPolynomial.X l
  have he (z : B →ₐ[k] k) : Y.map z = ∑ l, z (MvPolynomial.X l) • (b l).val := by
    ext i j
    simp only [Matrix.map_apply,Y,Matrix.of_apply,map_sum,map_smul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,Y,fun D => ⟨fun hD => ?_,?_⟩⟩
  · let x : E := ⟨D,hD⟩
    refine ⟨MvPolynomial.aeval (fun l => b.repr x l),?_⟩
    rw [he]
    dsimp only [B]
    simpa only [MvPolynomial.aeval_X, map_sum, map_smul, Submodule.subtype_apply, x] using congrArg E.subtype (b.sum_repr x)
  · rintro ⟨z,rfl⟩
    rw [he]
    exact E.sum_mem fun _ _ => E.smul_mem _ (b _).property

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [IsDomain A] [IsAlgClosed k] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
local notation "Pt" => WithConv (A →ₐ[k] k)

theorem conjugate_family (E : Submodule k Mat) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.FiniteType k R)
      (_ : IsDomain R) (Y Z : Matrix n n R),
      ∀ D X : Mat, (D ∈ E ∧ ∃ g : Pt, X = act m g D) ↔
        ∃ z : R →ₐ[k] k, Y.map z = D ∧ Z.map z = X := by
  obtain ⟨B,_,_,_,_,Y,hY⟩ := matrix_family E
  let R := A ⊗[k] B
  let l : A →ₐ[k] R := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[k] R := Algebra.TensorProduct.includeRight
  let Z := (universal m).map l * Y.map r * (universalInv m).map l
  have he (z : R →ₐ[k] k) : Z.map z = act m (toConv (z.comp l)) (Y.map (z.comp r)) := by
    unfold Z
    rw [Matrix.map_mul,Matrix.map_mul]
    rfl
  refine ⟨R,inferInstance,inferInstance,algebraFiniteType_tensorProduct,
    isDomain_tensorProduct_of_isAlgClosed,Y.map r,Z,fun D X => ⟨?_,?_⟩⟩
  · rintro ⟨hD,g,rfl⟩
    obtain ⟨u,hu⟩ := (hY D).mp hD
    let z := Algebra.TensorProduct.productMap g.ofConv u
    have hl : z.comp l = g.ofConv := by
      ext a
      change Algebra.TensorProduct.productMap g.ofConv u (a ⊗ₜ[k] (1 : B)) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one]
    have hr : z.comp r = u := by
      ext a
      change Algebra.TensorProduct.productMap g.ofConv u ((1 : A) ⊗ₜ[k] a) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul,map_one,one_mul]
    refine ⟨z,?_,?_⟩
    · change Y.map (z.comp r) = D
      rw [hr,hu]
    rw [he,hl,hr,hu]
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨(hY _).mpr ⟨z.comp r,rfl⟩,_,he z⟩

end AlgebraicGeometry.GroupScheme.StableTorus
