import Papers.OnRelativeCompleteReducibility.Classical.Groups

/-! # Corollary 1.7 for Sp, SO and O -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {J : ClassicalForm k (Fin d → k)} {m l : ℤ}
open Submodule

variable (B : LinearMap.BilinForm k (Fin d → k)) (q : QuadraticForm k (Fin d → k))

def IsotropicTest (B : LinearMap.BilinForm k (Fin d → k)) (H : Subgroup (Pt k (Fin d))) : Prop :=
  ∀ U, U ≤ B.orthogonal U → Stable H {U, B.orthogonal U} →
    ∃ W, W ≤ B.orthogonal W ∧ Stable H {W, B.orthogonal W} ∧
      IsCompl W (B.orthogonal U) ∧ IsCompl U (B.orthogonal W)

def SingularTest (q : QuadraticForm k (Fin d → k)) (H : Subgroup (Pt k (Fin d))) : Prop :=
  ∀ U, (∀ u ∈ U, q u = 0) → Stable H {U, LinearMap.BilinForm.orthogonal q.polarBilin U} →
    ∃ W, (∀ w ∈ W, q w = 0) ∧ Stable H {W, LinearMap.BilinForm.orthogonal q.polarBilin W} ∧
      IsCompl W (LinearMap.BilinForm.orthogonal q.polarBilin U) ∧ IsCompl U (LinearMap.BilinForm.orthogonal q.polarBilin W)

omit [IsAlgClosed k] in
lemma null_quadratic_iff (hq : RegularQuadratic q) :
    (ClassicalForm.quadratic q hq).Null U ↔ ∀ x ∈ U, q x = 0 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro x hx y hy
  change q.polarBilin y x = 0
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h _ (U.add_mem hy hx),
    h _ hy, h _ hx, sub_zero, sub_zero]

omit [IsAlgClosed k] in
lemma nullTest_quadratic (hq : RegularQuadratic q) :
    NullTest (ClassicalForm.quadratic q hq) H ↔ SingularTest q H := by
  simp only [NullTest, null_quadratic_iff, SingularTest]
  rfl

/-- Symplectic case of Corollary 1.7. -/
theorem corollary_1_7_sp (ha : B.IsAlt) (hn : B.Nondegenerate) :
    IsRelativelyGCompletelyReducible k _
      (ClosedSubgroupScheme.ofHopfIdeal k _ (spIdeal k _ B)) H ↔ IsotropicTest B H := by
  rw [(classicalActions_sp B ha hn).relativeCR_iff]
  simp [NullTest, ClassicalForm.symplectic, ClassicalForm.Null, IsotropicTest]

/-- Special orthogonal case, including regular quadratic forms with
degenerate polar form. The group is the identity component of O. -/
theorem corollary_1_7_so (hq : RegularQuadratic q) :
    IsRelativelyGCompletelyReducible k _
      (ClosedSubgroupScheme.ofHopfIdeal k _ (soIdeal k _ q)) H ↔ SingularTest q H :=
  (classicalActions_so q hq).relativeCR_iff.trans (nullTest_quadratic q hq)

/-- The same result with O in place of SO. -/
theorem relativeCR_orthogonal_iff (hq : RegularQuadratic q) :
    IsRelativelyGCompletelyReducible k _
      (ClosedSubgroupScheme.ofHopfIdeal k _ (oIdeal k _ q)) H ↔ SingularTest q H :=
  (classicalActions_o q hq).relativeCR_iff.trans (nullTest_quadratic q hq)

end AlgebraicGeometry.GroupScheme.«GL»
