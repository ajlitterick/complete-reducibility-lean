import AlgGroups.Structure.Tori.RegularMatrix.Conjugation

/-! # Matrix-valued regular functions and linear functionals on coordinates -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n k

section Functions

variable {B : Type u} [CommRing B] [Algebra k B]

noncomputable def linearEntry (φ : Mat →ₗ[k] k) (X : Matrix n n B) : B :=
  ∑ i, ∑ j, φ (Matrix.single i j 1) • X i j

theorem linearEntry_spec (φ : Mat →ₗ[k] k) (X : Matrix n n B) (L : B →ₗ[k] k) :
    L (linearEntry φ X) = φ (X.map L) := by
  rw [linearEntry,Matrix.matrix_eq_sum_single (X.map L)]
  simp only [map_sum,map_smul,Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

end Functions

theorem map_mem_of_points {B : Type u} [CommRing B] [HopfAlgebra k B] [IsAlgClosed k] [Algebra.FiniteType k B] [_root_.IsReduced B]
    (W : Submodule k Mat) (X : Matrix n n B) (h : ∀ g : B →ₐ[k] k, X.map g ∈ W)
    (L : B →ₗ[k] k) : X.map L ∈ W := by
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  have hz : linearEntry (φ ∘ₗ W.mkQ) X = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro g
    rw [← AlgHom.toLinearMap_apply,linearEntry_spec,LinearMap.comp_apply]
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero W).mpr (h g.ofConv))).trans (map_zero _)
  change (φ ∘ₗ W.mkQ) (X.map L) = 0
  rw [← linearEntry_spec,hz,map_zero]

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (m : GLHopf k n →ₐc[k] A)
local notation "Pt" => WithConv (A →ₐ[k] k)

noncomputable def universal : Matrix n n A :=
  Matrix.of fun i j => m (glX k n i j)

noncomputable def universalInv : Matrix n n A :=
  (universal m).map (HopfAlgebra.antipode k)

theorem eval_universal (x : Pt) : (universal m).map x.ofConv = ptMatrix m x := rfl

theorem eval_universalInv (x : Pt) :
    (universalInv m).map x.ofConv = ptMatrix m x⁻¹ := rfl

noncomputable def orbit (X : Mat) : Matrix n n A :=
  universal m * X.map (algebraMap k A) * universalInv m

theorem eval_orbit (X : Mat) (x : Pt) : (orbit m X).map x.ofConv = act m x X := by
  have he : (X.map (algebraMap k A)).map x.ofConv = X := by
    ext i j
    exact x.ofConv.commutes _
  rw [orbit,Matrix.map_mul,Matrix.map_mul,eval_universal,eval_universalInv,he,act_apply]

end AlgebraicGeometry.GroupScheme.StableTorus
