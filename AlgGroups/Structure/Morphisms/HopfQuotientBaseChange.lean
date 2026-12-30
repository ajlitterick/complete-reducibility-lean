import AlgGroups.Structure.Dynamic.DynamicScheme
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # A change of presentation for a Hopf quotient over any base ring -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- The bialgebra property can be checked after a surjective map. -/
noncomputable def bialgEquivOfSquare {B D : Type u}
    [CommRing B] [CommRing D] [HopfAlgebra R B] [HopfAlgebra R D]
    (p : A →ₐc[R] B) (hp : Function.Surjective p) (f : A →ₐc[R] D)
    (e : B ≃ₐ[R] D) (he : ∀ a, e (p a) = f a) : B ≃ₐc[R] D where
  __ := e
  map_smul' := map_smul e
  counit_comp := by
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := hp b
    change Coalgebra.counit (R := R) (e (p a)) = Coalgebra.counit (R := R) (p a)
    rw [he]
    exact (LinearMap.congr_fun f.counit_comp a).trans (LinearMap.congr_fun p.counit_comp a).symm
  map_comp_comul := by
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := hp b
    change TensorProduct.map e.toLinearMap e.toLinearMap
      (Coalgebra.comul (R := R) (p a)) = Coalgebra.comul (R := R) (e (p a))
    have hv : Coalgebra.comul (R := R) (p a) =
        TensorProduct.map p.toLinearMap p.toLinearMap (Coalgebra.comul (R := R) a) :=
      (LinearMap.congr_fun p.map_comp_comul a).symm
    have hf : e.toLinearMap.comp p.toLinearMap = f.toLinearMap := LinearMap.ext he
    rw [he,hv,← LinearMap.comp_apply,← TensorProduct.map_comp,hf]
    exact LinearMap.congr_fun f.map_comp_comul a

variable {T D : Type u} [CommRing T] [Algebra R T] [CommRing D] [HopfAlgebra T D]
  (e : D ≃ₐc[T] T ⊗[R] A) (I : Ideal A) [I.IsHopfIdeal R] (J : Ideal D) [J.IsHopfIdeal T]
  (h : I.map (Algebra.TensorProduct.includeRightRingHom (A := T) (R := R)) =
    J.map (e.toAlgEquiv : D →+* T ⊗[R] A))

/-- The quotient of the new presentation is the extension of the old one. -/
noncomputable def hopfQuotientBaseChange :
    (D ⧸ J) ≃ₐc[T] T ⊗[R] (A ⧸ I) :=
  let a := Algebra.TensorProduct.tensorQuotientEquiv (R := R) T A T I
  let f := Bialgebra.TensorProduct.map (BialgHom.id T T) (Bialgebra.Quotient.mkBialgHom (R := R) I)
  bialgEquivOfSquare (Bialgebra.Quotient.mkBialgHom J) Ideal.Quotient.mk_surjective
    (f.comp e.toBialgHom) ((Ideal.quotientEquivAlg J _ e.toAlgEquiv h).trans a.symm) fun b => by
      change a.symm (Ideal.Quotient.mk _ (e b)) = f (e b)
      generalize e b = x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
      | tmul t y =>
        rw [Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul]
        unfold f
        rw [Bialgebra.TensorProduct.map_tmul,BialgHom.id_apply,Bialgebra.Quotient.mkBialgHom_apply]

end AlgebraicGeometry.GroupScheme
