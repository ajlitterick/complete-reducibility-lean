import AlgGroups.Structure.Dynamic.DynamicScheme

/-! # Projection maps and points of an affine product over a ring -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace AffineProduct

variable {k A B C : Type u} [CommRing k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C]

/-- Comorphism of the first projection. -/
noncomputable def fst (k A B : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] : A →ₐc[k] (A ⊗[k] B) :=
  BialgHom.ofAlgHom Algebra.TensorProduct.includeLeft
    (by
      apply AlgHom.ext
      intro a
      change Coalgebra.counit (R := k) (a ⊗ₜ[k] (1 : B)) = Coalgebra.counit (R := k) a
      simp [Bialgebra.counit_one])
    (by
      apply AlgHom.ext
      intro a
      let f := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)
      change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (a ⊗ₜ[k] (1 : B))
      rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      generalize Coalgebra.comul (R := k) a = z
      induction z using TensorProduct.inductionOn with
      | tmul x y => rw [TensorProduct.map_tmul]; rfl
      | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy])

/-- Comorphism of the second projection. -/
noncomputable def snd (k A B : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] : B →ₐc[k] (A ⊗[k] B) :=
  BialgHom.ofAlgHom Algebra.TensorProduct.includeRight
    (by
      apply AlgHom.ext
      intro a
      change Coalgebra.counit (R := k) ((1 : A) ⊗ₜ[k] a) = Coalgebra.counit (R := k) a
      simp [Bialgebra.counit_one])
    (by
      apply AlgHom.ext
      intro a
      let f := Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)
      change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) ((1 : A) ⊗ₜ[k] a)
      rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      generalize Coalgebra.comul (R := k) a = z
      induction z using TensorProduct.inductionOn with
      | tmul x y => rw [TensorProduct.map_tmul]; rfl
      | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy])

variable {T : Type u} [CommRing T] [Algebra k T]

theorem prod_fst (f : A →ₐ[k] T) (g : B →ₐ[k] T) :
    (Algebra.TensorProduct.productMap f g).comp (fst k A B).toAlgHom = f := by
  apply AlgHom.ext
  intro a
  change Algebra.TensorProduct.productMap f g (a ⊗ₜ[k] (1 : B)) = f a
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]

theorem prod_snd (f : A →ₐ[k] T) (g : B →ₐ[k] T) :
    (Algebra.TensorProduct.productMap f g).comp (snd k A B).toAlgHom = g := by
  apply AlgHom.ext
  intro b
  change Algebra.TensorProduct.productMap f g ((1 : A) ⊗ₜ[k] b) = g b
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]

theorem algHom_ext {f g : (A ⊗[k] B) →ₐ[k] T}
    (h : f.comp (fst k A B).toAlgHom = g.comp (fst k A B).toAlgHom)
    (h' : f.comp (snd k A B).toAlgHom = g.comp (snd k A B).toAlgHom) : f = g :=
  Algebra.TensorProduct.ext h h'

private theorem comul_comp {D : Type u} [CommRing D] [HopfAlgebra k D]
    (m : D →ₐ[k] C) (j : A →ₐc[k] D) (f : A →ₐc[k] C) (h : m.comp j.toAlgHom = f.toAlgHom) :
    ((Algebra.TensorProduct.map m m).comp (Bialgebra.comulAlgHom k D)).comp j.toAlgHom =
      ((Bialgebra.comulAlgHom k C).comp m).comp j.toAlgHom := by
  rw [AlgHom.comp_assoc, ← j.map_comp_comulAlgHom, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.comp_assoc (Bialgebra.comulAlgHom k C), h,
    f.map_comp_comulAlgHom]

/-- Pairing into a product of affine groups, given on coordinate rings. -/
noncomputable def pair (f : A →ₐc[k] C) (g : B →ₐc[k] C) : (A ⊗[k] B) →ₐc[k] C :=
  BialgHom.ofAlgHom (Algebra.TensorProduct.productMap f.toAlgHom g.toAlgHom)
    (by
      apply algHom_ext
      · rw [AlgHom.comp_assoc, prod_fst, f.counitAlgHom_comp, BialgHom.counitAlgHom_comp]
      · rw [AlgHom.comp_assoc, prod_snd, g.counitAlgHom_comp, BialgHom.counitAlgHom_comp])
    (algHom_ext (comul_comp _ _ f (prod_fst _ _)) (comul_comp _ _ g (prod_snd _ _)))

end AffineProduct

end AlgebraicGeometry.GroupScheme
