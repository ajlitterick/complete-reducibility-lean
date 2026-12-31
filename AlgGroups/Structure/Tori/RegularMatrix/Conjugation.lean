import AlgGroups.Structure.MatrixGroup.AdMatrix

/-! # A space of matrices used to find a stable maximal torus

Write R for a connected reductive matrix group with Lie algebra r.
Use the space W of matrices X with gXg⁻¹ − X in r for every g in R.
The extra directions in W allow us to treat roots divisible in the
character lattice in the characteristic of the field.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : Type} [Fintype n] [DecidableEq n]
  (m : GLHopf k n →ₐc[k] A)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "Mat" => Matrix n n k
local notation "M" => ptMatrix m

noncomputable def tangent : PointDerivation k A →ₗ[k] Mat :=
  PointDerivation.glToMatrix ∘ₗ PointDerivation.map m

theorem tangent_apply (x : PointDerivation k A) (i j : n) :
    tangent m x i j = x (m (glX k n i j)) := rfl

theorem tangent_inj (hm : Function.Surjective m) : Function.Injective (tangent m) := by
  intro x y he
  have h : PointDerivation.map m x = PointDerivation.map m y :=
    PointDerivation.glToMatrix_injective he
  ext a
  obtain ⟨b,rfl⟩ := hm a
  exact congrArg (fun d : PointDerivation k (GLHopf k n) => d b) h

noncomputable def act (g : Pt) : Mat →ₗ[k] Mat where
  toFun X := M g * X * M g⁻¹
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' a X := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem act_apply (g : Pt) (X : Mat) : act m g X = M g * X * M g⁻¹ := rfl

theorem act_one (X : Mat) : act m 1 X = X := by
  rw [act_apply,inv_one,ptMatrix_one,one_mul,mul_one]

theorem act_mul (g h : Pt) (X : Mat) : act m (g*h) X = act m g (act m h X) := by
  simp only [act_apply,ptMatrix_mul,mul_inv_rev,mul_assoc]

theorem act_fixed (g : Pt) (X : Mat) : act m g X = X ↔ M g * X = X * M g := by
  rw [act_apply]
  refine ⟨fun he => ?_,fun he => by rw [he,mul_assoc,ptMatrix_mul_inv,mul_one]⟩
  simpa only [mul_assoc,ptMatrix_inv_mul,mul_one] using congrArg (· * M g) he

theorem tangent_ad (g : Pt) (x : PointDerivation k A) :
    tangent m (Ad g x) = act m g (tangent m x) := by
  rw [act_apply,ptMatrix_inv]
  exact glToMatrix_map_Ad m g x

noncomputable def space : Submodule k Mat where
  carrier := {X | ∀ g : Pt, act m g X - X ∈ LinearMap.range (tangent m)}
  zero_mem' g := by rw [map_zero,sub_zero]; exact Submodule.zero_mem _
  add_mem' {X Y} hx hy g := by
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ (hx g) (hy g)
  smul_mem' a X hx g := by
    rw [map_smul,← smul_sub]
    exact Submodule.smul_mem _ a (hx g)

theorem tangent_mem (x : PointDerivation k A) : tangent m x ∈ space m := by
  intro g
  exact ⟨Ad g x - x,by rw [map_sub,tangent_ad]⟩

theorem act_mem (g : Pt) {X : Mat} (hx : X ∈ space m) : act m g X ∈ space m := by
  obtain ⟨x,he⟩ := hx g
  rw [← sub_add_cancel (act m g X) X,← he]
  exact (space m).add_mem (tangent_mem m x) hx

noncomputable def fixed (T : Subgroup Pt) : Submodule k Mat where
  carrier := {X | X ∈ space m ∧ ∀ g ∈ T, act m g X = X}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => map_zero _⟩
  add_mem' {X Y} hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun g hg => by
    rw [map_add,hx.2 g hg,hy.2 g hg]⟩
  smul_mem' a X hx := ⟨Submodule.smul_mem _ _ hx.1,fun g hg => by
    rw [map_smul,hx.2 g hg]⟩

end AlgebraicGeometry.GroupScheme.StableTorus
