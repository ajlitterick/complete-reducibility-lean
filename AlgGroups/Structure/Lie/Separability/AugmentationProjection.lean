import AlgGroups.Foundations.Lie.AdDiff
import AlgGroups.Structure.Lie.Separability.ReductivePair

/-! # Projecting a first-order correction through a representation

For the absolute separability input of Theorem 5.4 we use representations
whose differential admits an equivariant linear left inverse. A lift of
a fixed point has a defect of equivariance in the square-zero kernel.
The defect is the coboundary of the projected correction. -/

open CategoryTheory AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B R : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing R] [Algebra k R] {J : Ideal R}

local notation:max "P" S:max T:max => WithConv (S →ₐ[k] T)
local notation:max "L" S:max => PointDerivation k S
local notation:max "D" S:max => AugDeriv k S J
local notation:max "extR" S:max => convPost k S (Algebra.ofId k R)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

noncomputable def scalarD (d : D A) (s : J →ₗ[k] k) : L A where
  toLinearMap := s.comp d.toLinearMap
  leibniz a b := by
    change s (d (a*b)) = _
    rw [d.map_mul_leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm _ (s (d a))]
    rfl

private theorem scalarD_sum {n : ℕ} (v : Fin n → J) (d : Fin n → L A) (s : J →ₗ[k] k) :
    scalarD (assembleD v d) s = ∑ i, s (v i) • d i := by
  ext a
  let ev : L A →ₗ[k] k :=
    { toFun := fun x => x a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change s ((∑ i, (d i).toLinearMap.smulRight (v i)) a) = ev (∑ i, s (v i) • d i)
  rw [LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smulRight_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

/-- Extend a linear map of tangent spaces to derivations with coefficients
in an arbitrary square-zero ideal, by using a finite coordinate system. -/
theorem project_augmentation [Algebra.FiniteType k B] (r : L B →ₗ[k] L A) (d : D B) :
    ∃ e : D A, ∀ s : J →ₗ[k] k, scalarD e s = r (scalarD d s) := by
  obtain ⟨n,b,a,h⟩ := PointDerivation.exists_sum_apply_smul (k := k) (A := B)
  refine ⟨assembleD (fun i => d (a i)) (fun i => r (b i)),fun s => ?_⟩
  rw [scalarD_sum,h (scalarD d s),map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul r _ _).symm

variable (f : B →ₐc[k] A)

private theorem scalarD_pull (hJ : J ^ 2 = ⊥) (d : D B) (u : D A)
    (he : d.toConv hJ = pointsPullHom f R (u.toConv hJ)) (s : J →ₗ[k] k) :
    scalarD d s = PointDerivation.map f (scalarD u s) := by
  ext b
  have h := AlgHom.congr_fun (congrArg WithConv.ofConv he) b
  rw [pointsPullHom_ofConv_apply,AugDeriv.toConv_apply,AugDeriv.toConv_apply,
    CoalgHomClass.counit_comp_apply] at h
  exact congrArg s (Subtype.ext (add_left_cancel h))

private theorem scalarD_defect (g : P B k) (d : D B) (s : J →ₗ[k] k) :
    scalarD (actAug g d - d) s = Ad g (scalarD d s) - scalarD d s := by
  ext a
  rw [sub_eq_add_neg,sub_eq_add_neg,PointDerivation.add_apply,PointDerivation.neg_apply]
  change s (d (conjAlgEquiv g a) + -d a) = _
  rw [map_add,map_neg]
  rfl

/-- A projected correction in G, for a lift whose image differs from a
fixed lift in the target by the square-zero element d. -/
theorem project_fixed (r : L B →ₗ[k] L A)
    (hr : Function.LeftInverse r (PointDerivation.map f)) (g : P A k)
    (heq : ∀ X : L B, r (Ad (pull f g) X) = Ad g (r X))
    (hJ : J ^ 2 = ⊥) (x : P A R) (y : P B R)
    (hx : convPost k A (Ideal.Quotient.mkₐ k J) (extR A g * x * (extR A g)⁻¹ * x⁻¹) = 1)
    (hy : extR B (pull f g) * y * (extR B (pull f g))⁻¹ = y)
    (d : D B) (hd : d.toConv hJ = pointsPullHom f R x * y⁻¹)
    (e : D A) (he : ∀ s : J →ₗ[k] k, scalarD e s = r (scalarD d s)) :
    extR A g * ((e.toConv hJ)⁻¹ * x) * (extR A g)⁻¹ = (e.toConv hJ)⁻¹ * x := by
  let u := AugDeriv.ofKer hJ hx
  have hu : u.toConv hJ = extR A g * x * (extR A g)⁻¹ * x⁻¹ := AugDeriv.toConv_ofKer hJ hx
  have h : (actAug (pull f g) d - d).toConv hJ = pointsPullHom f R (u.toConv hJ) := by
    have hp : pointsPullHom f R (extR A g) = extR B (pull f g) := by
      apply WithConv.ofConv_injective
      ext a
      rw [pointsPullHom_ofConv_apply,convPost_ofConv_apply,convPost_ofConv_apply]
      rfl
    rw [sub_eq_add_neg,AugDeriv.toConv_add,AugDeriv.toConv_neg,actAug_point,hd,hu,
      map_mul,map_mul,map_mul,map_inv,map_inv,hp]
    set t := extR B (pull f g)
    set z := pointsPullHom f R x
    have hh : t * (z*y⁻¹) * t⁻¹ = (t*z*t⁻¹) * (t*y*t⁻¹)⁻¹ := by group
    rw [hh,hy]
    group
  have he' : actAug g e - e = u := by
    apply AugDeriv.ext
    intro a
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
    intro s
    have hs := congrArg r (scalarD_pull f hJ _ u h s)
    rw [scalarD_defect,hr _,map_sub,heq,← he] at hs
    rw [map_sub,sub_eq_zero]
    change scalarD (actAug g e - e) s a = scalarD u s a
    rw [scalarD_defect,hs]
  have hc := congrArg (AugDeriv.toConv hJ) he'
  rw [sub_eq_add_neg,AugDeriv.toConv_add,AugDeriv.toConv_neg,actAug_point,hu] at hc
  set t := extR A g
  set v := e.toConv hJ
  calc
    t * (v⁻¹ * x) * t⁻¹ = (t*v*t⁻¹)⁻¹ * (t*x*t⁻¹*x⁻¹) * x := by group
    _ = _ := by rw [← hc]; group

end AlgebraicGeometry.GroupScheme
