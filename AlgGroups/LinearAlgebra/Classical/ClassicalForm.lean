import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Alternating and quadratic spaces with no singular radical vector -/

open LinearMap Module Submodule

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- In characteristic two a nonsingular quadratic space may have a
degenerate polar form. We only exclude singular vectors in its radical. -/
def RegularQuadratic (Q : QuadraticForm k V) : Prop :=
  ∀ x, Q x = 0 → (∀ y, Q.polarBilin x y = 0) → x = 0

structure ClassicalForm (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] where
  B : LinearMap.BilinForm k V
  Q : QuadraticForm k V
  kind : (B.IsAlt ∧ Q = 0) ∨ B = Q.polarBilin
  regular : ∀ x, Q x = 0 → (∀ y, B x y = 0) → x = 0

namespace ClassicalForm

variable {D : ClassicalForm k V} {U W : Submodule k V} {x y : V}

def symplectic (B : LinearMap.BilinForm k V) (ha : B.IsAlt) (hn : B.Nondegenerate) :
    ClassicalForm k V := ⟨B, 0, .inl ⟨ha, rfl⟩, fun x _ => hn.1 x⟩

def quadratic (Q : QuadraticForm k V) (h : RegularQuadratic Q) :
    ClassicalForm k V := ⟨Q.polarBilin, Q, .inr rfl, h⟩

lemma refl (D : ClassicalForm k V) : D.B.IsRefl := by
  rcases D.kind with h|h
  · exact h.1.isRefl
  · rw [h]
    intro x y hxy
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    exact hxy

lemma self (hx : D.Q x = 0) : D.B x x = 0 := by
  rcases D.kind with h|h
  · exact h.1.self_eq_zero _
  · rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hx, smul_zero]

lemma add_of_orthogonal (h : D.B x y = 0) : D.Q (x + y) = D.Q x + D.Q y := by
  rcases D.kind with ha|hq
  · simp [ha.2]
  · rw [hq] at h
    exact QuadraticMap.isOrtho_polarBilin.mp h

lemma adjust (hx : D.Q x = 0) (h : D.B x y ≠ 0) :
    ∃ a : k, D.Q (a • x + y) = 0 := by
  rcases D.kind with ha|hq
  · exact ⟨0, by simp [ha.2]⟩
  let a := -D.Q y / D.B x y
  refine ⟨a, ?_⟩
  have he : D.B (a • x) y = -D.Q y := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ h
  rw [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.map_smul, hx,
    smul_zero] at he
  simpa using sub_eq_iff_eq_add.mp he

/-- Totally isotropic in the alternating case, totally singular in
the quadratic case, including the zero subspace. -/
def Null (D : ClassicalForm k V) (U : Submodule k V) : Prop :=
  U ≤ D.B.orthogonal U ∧ ∀ x ∈ U, D.Q x = 0

lemma null_bot (D : ClassicalForm k V) : D.Null ⊥ :=
  ⟨bot_le, fun x hx => by change x = 0 at hx; simp [hx]⟩

lemma Null.mono (h : D.Null W) (hle : U ≤ W) : D.Null U :=
  ⟨hle.trans (h.1.trans (BilinForm.orthogonal_le hle)), fun x hx => h.2 x (hle hx)⟩

lemma Null.orthogonal_ne_top (h : D.Null U) (hu : U ≠ ⊥) : D.B.orthogonal U ≠ ⊤ := by
  intro he
  apply hu
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  exact D.regular _ (h.2 _ hx) fun y =>
    BilinForm.mem_orthogonal_iff.mp (show y ∈ D.B.orthogonal U by rw [he]; exact mem_top) x hx

lemma Null.radical (h : D.Null U) : Disjoint U (D.B.orthogonal ⊤) := by
  apply Submodule.disjoint_def.mpr
  exact fun x hx hh => D.regular x (h.2 _ hx) fun y => D.refl _ _ (hh y mem_top)

lemma Null.line (h : D.Null U) (hy : D.Q y = 0) (ho : y ∈ D.B.orthogonal U) :
    D.Null (U ⊔ k ∙ y) := by
  constructor
  · intro v hv w hw
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.mp hv
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨u', hu', z', hz', rfl⟩ := mem_sup.mp hw
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hz'
    simp [map_add, map_smul, h.1 hu _ hu', ho u' hu', D.refl _ _ (ho u hu), self hy]
  · intro v hv
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.mp hv
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    rw [add_of_orthogonal (by rw [map_smul, ho u hu, smul_zero]), h.2 u hu,
      QuadraticMap.map_smul, hy, smul_zero, zero_add]

end ClassicalForm

end AlgebraicGeometry.GroupScheme
