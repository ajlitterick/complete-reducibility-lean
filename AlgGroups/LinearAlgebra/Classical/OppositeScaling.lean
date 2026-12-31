import AlgGroups.LinearAlgebra.Classical.Transport

/-! # Scaling an opposite pair of totally isotropic summands -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

def vertical (k : Type u) (W : Type v) (X : Type w) [Field k]
    [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] : Submodule k (W × X) :=
  LinearMap.ker (LinearMap.fst k W X)

@[simp] lemma mem_vertical {z : W × X} : z ∈ vertical k W X ↔ z.1 = 0 := Iff.rfl

def slope (W : Type v) [AddCommGroup W] [Module k W] (a : k) : Submodule k (W × W) :=
  LinearMap.graph (a • (LinearMap.id : W →ₗ[k] W))

@[simp] lemma mem_slope {a : k} {z : W × W} : z ∈ slope W a ↔ z.2 = a • z.1 := Iff.rfl

lemma slope_vertical (a : k) : IsCompl (slope W a) (vertical k W W) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · rintro ⟨x,y⟩ ha hb
    have hx : x = 0 := hb
    exact Prod.ext hx (show y = 0 by rw [show y = a • x from ha, hx, smul_zero])
  · rintro ⟨x,y⟩ _
    apply Submodule.mem_sup.mpr
    exact ⟨(x,a • x), rfl, (0,y - a • x), rfl, by simp⟩

/-- A pair of complementary totally isotropic subspaces in coordinates. -/
structure SplitPair (A : ClassicalForm k X) (e : (W × W) ≃ₗ[k] X) : Prop where
  firstB : ∀ x y, A.B (e (x,0)) (e (y,0)) = 0
  firstQ : ∀ x, A.Q (e (x,0)) = 0
  secondB : ∀ x y, A.B (e (0,x)) (e (0,y)) = 0
  secondQ : ∀ x, A.Q (e (0,x)) = 0

def scale (W : Type v) [AddCommGroup W] [Module k W] :
    kˣ →* ((W × W) ≃ₗ[k] (W × W)) where
  toFun t :=
    { toFun := fun z => ((t:k) • z.1, (↑(t⁻¹):k) • z.2)
      invFun := fun z => ((↑(t⁻¹):k) • z.1, (t:k) • z.2)
      left_inv := fun z => by simp [← mul_smul]
      right_inv := fun z => by simp [← mul_smul]
      map_add' := fun x y => by simp [smul_add]
      map_smul' := fun a z => by simp [smul_comm a] }
  map_one' := LinearEquiv.ext fun z => by simp
  map_mul' g h := LinearEquiv.ext fun z => by simp [mul_smul, smul_comm (g:k)⁻¹]

@[simp] lemma scale_apply (t : kˣ) (z : W × W) :
    scale W t z = ((t:k) • z.1, (↑(t⁻¹):k) • z.2) := rfl

def torus (e : (W × W) ≃ₗ[k] X) : kˣ →* (X ≃ₗ[k] X) :=
  (rebase e).toMonoidHom.comp (scale W)

lemma torus_apply (e : (W × W) ≃ₗ[k] X) (t : kˣ) (z : W × W) :
    torus e t (e z) = e ((t:k) • z.1, (↑(t⁻¹):k) • z.2) := by simp [torus]

lemma torus_injective [Nontrivial W] (e : (W × W) ≃ₗ[k] X) :
    Function.Injective (torus e) := by
  intro t s h
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have he := DFunLike.congr_fun h (e (x,0))
  rw [torus_apply, torus_apply, e.injective.eq_iff] at he
  exact Units.ext (smul_left_injective k hx (congrArg Prod.fst he))

namespace SplitPair

variable {A : ClassicalForm k X} {e : (W × W) ≃ₗ[k] X} (h : SplitPair A e)

lemma decomposition (e : (W × W) ≃ₗ[k] X) (z : W × W) :
    e z = e (z.1,0) + e (0,z.2) := by simp [← map_add]

include h

lemma cross_B (z t : W × W) :
    A.B (e z) (e t) = A.B (e (z.1,0)) (e (0,t.2)) + A.B (e (0,z.2)) (e (t.1,0)) := by
  conv_lhs => rw [decomposition e z, decomposition e t]
  rw [map_add A.B, LinearMap.add_apply, map_add, map_add, h.firstB, h.secondB,
    zero_add, add_zero]

lemma cross_Q (hQ : A.B = A.Q.polarBilin) (z : W × W) :
    A.Q (e z) = A.B (e (z.1,0)) (e (0,z.2)) := by
  rw [hQ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h.firstQ, h.secondQ,
    sub_zero, sub_zero, ← decomposition e]

lemma scalar_B (a b : k) (z t : W × W) :
    A.B (e (a • z.1,b • z.2)) (e (a • t.1,b • t.2)) = a*b * A.B (e z) (e t) := by
  rw [h.cross_B, h.cross_B z t]
  have left (c : k) (x : W) : e (c • x,0) = c • e (x,0) := by rw [← map_smul]; simp
  have right (c : k) (x : W) : e (0,c • x) = c • e (0,x) := by rw [← map_smul]; simp
  simp [left, right, mul_add, mul_assoc, mul_left_comm]

lemma torus_mem (t : kˣ) : torus e t ∈ isometries A := by
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := e.surjective x
    obtain ⟨w,rfl⟩ := e.surjective y
    simp only [LinearEquiv.coe_toLinearMap, torus_apply, h.scalar_B, Units.mul_inv, one_mul]
  · intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rcases A.kind with ⟨_,hq⟩|hq
    · simp [hq]
    simp only [LinearEquiv.coe_toLinearMap, torus_apply, h.cross_Q hq]
    have left (c : k) (x : W) : e (c • x,0) = c • e (x,0) := by rw [← map_smul]; simp
    have right (c : k) (x : W) : e (0,c • x) = c • e (0,x) := by rw [← map_smul]; simp
    simp [left, right]

end SplitPair

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
