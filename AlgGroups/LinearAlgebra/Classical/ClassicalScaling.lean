import AlgGroups.LinearAlgebra.Classical.ClassicalPartners

/-! # The isometry scaling two opposite null spaces -/

open LinearMap Module Submodule

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace ClassicalForm

variable {D : ClassicalForm k V} {U W : Submodule k V} {x y : V}

structure Paired (D : ClassicalForm k V) (U W : Submodule k V) : Prop where
  left : D.Null U
  right : D.Null W
  comp : IsCompl U (D.B.orthogonal W)
  comp' : IsCompl W (D.B.orthogonal U)

theorem Null.paired [FiniteDimensional k V] (hu : D.Null U) :
    ∃ W, D.Paired U W := by
  obtain ⟨W, hw, h1, h2⟩ := hu.partner
  exact ⟨W, hu, hw, h2, h1⟩

def middle (D : ClassicalForm k V) (U W : Submodule k V) :=
  D.B.orthogonal U ⊓ D.B.orthogonal W

def Isometry (D : ClassicalForm k V) (f : V → V) : Prop :=
  (∀ x y, D.B (f x) (f y) = D.B x y) ∧ ∀ x, D.Q (f x) = D.Q x

def Scales (D : ClassicalForm k V) (U W : Submodule k V) (t : kˣ) (f : V → V) : Prop :=
  (∀ u ∈ U, f u = (t : k) • u) ∧ (∀ w ∈ W, f w = (t : k)⁻¹ • w) ∧
    (∀ z ∈ D.middle U W, f z = z)

lemma Scales.swap {t : kˣ} {f : V → V} (h : D.Scales U W t f) :
    D.Scales W U t⁻¹ f := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Units.val_inv_eq_inv_val] using h.2.1
  · simpa only [Units.val_inv_eq_inv_val, inv_inv] using h.1
  · exact fun z hz => h.2.2 z ⟨hz.2, hz.1⟩

namespace Paired
variable (h : D.Paired U W)
include h

lemma symm : D.Paired W U := ⟨h.right, h.left, h.comp', h.comp⟩

lemma decompose (v : V) :
    ∃ u ∈ U, ∃ w ∈ W, ∃ z ∈ D.middle U W, u + w + z = v := by
  obtain ⟨u, hu, a, ha, rfl⟩ := mem_sup.mp (h.comp.sup_eq_top.ge (mem_top (x := v)))
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup.mp (h.comp'.sup_eq_top.ge (mem_top (x := a)))
  have hz' : z ∈ D.B.orthogonal W := by
    simpa only [add_sub_cancel_left] using (D.B.orthogonal W).sub_mem ha (h.right.1 hw)
  exact ⟨u, hu, w, hw, z, ⟨hz, hz'⟩, add_assoc _ _ _⟩

noncomputable def scaleMap (h : D.Paired U W) (t : kˣ) : Module.End k V :=
  LinearMap.id + ((t : k) - 1) • U.projection _ h.comp +
    ((t : k)⁻¹ - 1) • W.projection _ h.comp'

lemma scales (t : kˣ) : D.Scales U W t (h.scaleMap t) := by
  simp only [Scales, scaleMap, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
  refine ⟨fun u hu => ?_, fun w hw => ?_, fun z hz => ?_⟩
  · rw [projection_apply_of_mem_left _ hu, projection_apply_of_mem_right _ (h.left.1 hu),
      smul_zero, add_zero, sub_smul, one_smul, add_sub_cancel]
  · rw [projection_apply_of_mem_left _ hw, projection_apply_of_mem_right _ (h.right.1 hw),
      smul_zero, add_zero, sub_smul, one_smul, add_sub_cancel]
  · rw [projection_apply_of_mem_right _ hz.2, projection_apply_of_mem_right _ hz.1,
      smul_zero, smul_zero, add_zero, add_zero]

lemma scale_inverse (t : kˣ) (v : V) : h.scaleMap t⁻¹ (h.scaleMap t v) = v := by
  obtain ⟨u, hu, w, hw, z, hz, rfl⟩ := h.decompose v
  simp only [map_add, (h.scales t).1 _ hu, (h.scales t).2.1 _ hw, (h.scales t).2.2 _ hz,
    map_smul, (h.scales t⁻¹).1 _ hu, (h.scales t⁻¹).2.1 _ hw, (h.scales t⁻¹).2.2 _ hz,
    Units.val_inv_eq_inv_val, inv_inv, inv_smul_smul₀ t.ne_zero, smul_inv_smul₀ t.ne_zero]

noncomputable def scale (h : D.Paired U W) (t : kˣ) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (h.scaleMap t) (h.scaleMap t⁻¹)
    (LinearMap.ext fun v => by simpa using h.scale_inverse t⁻¹ v)
    (LinearMap.ext (h.scale_inverse t))

lemma pairing {u w z u' w' z' : V} (hu : u ∈ U) (hw : w ∈ W) (hz : z ∈ D.middle U W)
    (hu' : u' ∈ U) (hw' : w' ∈ W) (hz' : z' ∈ D.middle U W) :
    D.B (u + w + z) (u' + w' + z') = D.B u w' + D.B w u' + D.B z z' := by
  simp [map_add, h.left.1 hu' _ hu, h.right.1 hw' _ hw, hz'.1 _ hu, hz'.2 _ hw,
    D.refl _ _ (hz.1 _ hu'), D.refl _ _ (hz.2 _ hw'), add_comm]

lemma quadratic_value {u w z : V} (hu : u ∈ U) (hw : w ∈ W) (hz : z ∈ D.middle U W)
    (t : kˣ) : D.Q ((t : k) • u + (t : k)⁻¹ • w + z) = D.Q (u + w + z) := by
  rw [add_of_orthogonal (y := z) (by simp [map_add, map_smul, hz.1 _ hu, hz.2 _ hw]),
    add_of_orthogonal (y := z) (by simp [map_add, hz.1 _ hu, hz.2 _ hw])]
  rcases D.kind with ha|hq
  · simp [ha.2]
  have he : D.B ((t : k) • u) ((t : k)⁻¹ • w) = D.B u w := by
    simp [map_smul]
  rw [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, QuadraticMap.polar, QuadraticMap.map_smul, QuadraticMap.map_smul,
    h.left.2 u hu, h.right.2 w hw] at he
  simpa using congrArg (· + D.Q z) he

lemma isometry {t : kˣ} {f : V ≃ₗ[k] V} (hs : D.Scales U W t f) : D.Isometry f := by
  constructor
  · intro v v'
    obtain ⟨u, hu, w, hw, z, hz, rfl⟩ := h.decompose v
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := h.decompose v'
    rw [h.pairing hu hw hz ha hb hr, map_add f, map_add f, map_add f, map_add f, hs.2.2 z hz,
      hs.2.2 r hr, hs.1 u hu, hs.1 a ha, hs.2.1 w hw, hs.2.1 b hb,
      h.pairing (U.smul_mem _ hu) (W.smul_mem _ hw) hz (U.smul_mem _ ha) (W.smul_mem _ hb) hr]
    simp [map_smul]
  · intro v
    obtain ⟨u, hu, w, hw, z, hz, rfl⟩ := h.decompose v
    rw [map_add f, map_add f, hs.1 u hu, hs.2.1 w hw, hs.2.2 z hz]
    exact h.quadratic_value hu hw hz t

end Paired
end ClassicalForm

end AlgebraicGeometry.GroupScheme
