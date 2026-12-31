import AlgGroups.Structure.Rationality.CoefficientDescent

/-! # Checking Hopf algebra laws on geometric points

For a geometrically reduced coordinate algebra the laws can be checked
on geometric points of the products.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.ChartLaw

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [Algebra F A]
local notation:max "pair" => Algebra.TensorProduct.productMap

def mul (m : A →ₐ[F] A ⊗[F] A) (x y : A →ₐ[F] k) : A →ₐ[F] k :=
  (pair x y).comp m

def unit (e : A →ₐ[F] F) : A →ₐ[F] k := (Algebra.ofId F k).comp e

variable [Algebra.FiniteType F A] [IsAlgClosed k] [_root_.IsReduced (k ⊗[F] A)]

theorem geometric_ext {B : Type u} [CommRing B] [Algebra F B]
    {g h : B →ₐ[F] A} (H : ∀ x : A →ₐ[F] k, x.comp g = x.comp h) : g = h := by
  apply AlgHom.ext
  intro b
  apply Algebra.TensorProduct.includeRight_injective (algebraMap F k).injective
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_forall_algHom_eq_zero (k := k)
  intro f
  rw [map_sub,sub_eq_zero]
  exact AlgHom.congr_fun (H ((f.restrictScalars F).comp Algebra.TensorProduct.includeRight)) b

omit [Algebra.FiniteType F A] [IsAlgClosed k] [_root_.IsReduced (k ⊗[F] A)] in
private theorem pair_surjective {B : Type u} [CommRing B] [Algebra F B] (f : A ⊗[F] B →ₐ[F] k) :
    ∃ x : A →ₐ[F] k, ∃ y : B →ₐ[F] k, pair x y = f := by
  refine ⟨f.comp Algebra.TensorProduct.includeLeft,f.comp Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.ext' fun a b => ?_⟩
  rw [Algebra.TensorProduct.productMap_apply_tmul,AlgHom.comp_apply,AlgHom.comp_apply,
    ← map_mul,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

private theorem assoc (m : A →ₐ[F] A ⊗[F] A)
    (h : ∀ x y z : A →ₐ[F] k, mul m (mul m x y) z = mul m x (mul m y z)) :
    (Algebra.TensorProduct.assoc F F F A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map m (AlgHom.id F A)).comp m) =
        (Algebra.TensorProduct.map (AlgHom.id F A) m).comp m := by
  have : Algebra.FiniteType F (A ⊗[F] A) := algebraFiniteType_tensorProduct
  have : Algebra.FiniteType F (A ⊗[F] (A ⊗[F] A)) := algebraFiniteType_tensorProduct
  have : _root_.IsReduced (k ⊗[F] (A ⊗[F] A)) := isReduced_tensor_extended
  have : _root_.IsReduced (k ⊗[F] (A ⊗[F] (A ⊗[F] A))) := isReduced_tensor_extended
  apply geometric_ext (k := k)
  intro f
  obtain ⟨x,g,rfl⟩ := pair_surjective f
  obtain ⟨y,z,rfl⟩ := pair_surjective g
  have hl : ((pair x (pair y z)).comp (Algebra.TensorProduct.assoc F F F A A A).toAlgHom).comp
      (Algebra.TensorProduct.map m (AlgHom.id F A)) = pair (mul m x y) z := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom,Algebra.TensorProduct.productMap_apply_tmul,mul]
    generalize m a = p
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,hx,hy,map_add,add_mul]
    | tmul a c => simp [Algebra.TensorProduct.productMap_apply_tmul,mul_assoc]
  have hr : (pair x (pair y z)).comp (Algebra.TensorProduct.map (AlgHom.id F A) m) =
      pair x (mul m y z) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [mul,Algebra.TensorProduct.productMap_apply_tmul]
  rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,hl,← AlgHom.comp_assoc,hr]
  exact h x y z

noncomputable abbrev bialgebra (m : A →ₐ[F] A ⊗[F] A) (e : A →ₐ[F] F)
    (h : ∀ x y z : A →ₐ[F] k, mul m (mul m x y) z = mul m x (mul m y z))
    (hl : ∀ x : A →ₐ[F] k, mul m (unit e) x = x)
    (hr : ∀ x : A →ₐ[F] k, mul m x (unit e) = x) : Bialgebra F A :=
  Bialgebra.ofAlgHom m e (assoc m h) (by
    apply AlgHom.ext
    intro a
    apply (Algebra.TensorProduct.lid F A).injective
    rw [AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
    suffices (Algebra.TensorProduct.lid F A).toAlgHom.comp
        ((Algebra.TensorProduct.map e (AlgHom.id F A)).comp m) = AlgHom.id F A from
      AlgHom.congr_fun this a
    apply geometric_ext (k := k)
    intro x
    have hx : (x.comp (Algebra.TensorProduct.lid F A).toAlgHom).comp
        (Algebra.TensorProduct.map e (AlgHom.id F A)) = pair (unit e) x := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [unit,Algebra.TensorProduct.productMap_apply_tmul,Algebra.smul_def]
    rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,hx]
    exact hl x) (by
    apply AlgHom.ext
    intro a
    apply (Algebra.TensorProduct.rid F F A).injective
    rw [AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
    suffices (Algebra.TensorProduct.rid F F A).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id F A) e).comp m) = AlgHom.id F A from
      AlgHom.congr_fun this a
    apply geometric_ext (k := k)
    intro x
    have hx : (x.comp (Algebra.TensorProduct.rid F F A).toAlgHom).comp
        (Algebra.TensorProduct.map (AlgHom.id F A) e) = pair x (unit e) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [unit,Algebra.TensorProduct.productMap_apply_tmul,Algebra.smul_def,mul_comm]
    rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,hx]
    exact hr x)

theorem antipode (m : A →ₐ[F] A ⊗[F] A) (e : A →ₐ[F] F) (s t : A →ₐ[F] A)
    (h : ∀ x : A →ₐ[F] k, mul m (x.comp s) (x.comp t) = unit e) :
    (Algebra.TensorProduct.lift s t (fun _ _ => Commute.all _ _)).comp m =
      (Algebra.ofId F A).comp e := by
  apply geometric_ext (k := k)
  intro x
  have he : x.comp (Algebra.ofId F A) = Algebra.ofId F k := AlgHom.ext fun _ => x.commutes _
  have hp : x.comp (Algebra.TensorProduct.lift s t (fun _ _ => Commute.all _ _)) =
      pair (x.comp s) (x.comp t) := by
    exact Algebra.TensorProduct.ext' fun a b => by
      rw [AlgHom.comp_apply,Algebra.TensorProduct.lift_tmul,map_mul,
        Algebra.TensorProduct.productMap_apply_tmul,AlgHom.comp_apply,AlgHom.comp_apply]
  rw [← AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, he]
  exact h x

end AlgebraicGeometry.GroupScheme.ChartLaw
