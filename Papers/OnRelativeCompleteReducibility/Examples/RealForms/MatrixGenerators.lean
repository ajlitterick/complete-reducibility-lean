import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealModel

/-! # Matrix generators for a presentation

The entries of an invertible matrix and of its inverse generate the
coordinate algebra precisely when the corresponding general linear
representation is a closed immersion.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {R A : Type} [CommRing R] [CommRing A]

variable [HopfAlgebra ℝ R] [HopfAlgebra ℂ A]

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

section General

variable {k D : Type} [Field k] [CommRing D] [Algebra k D]

def Generates (k : Type) [Field k] {D : Type} [CommRing D] [Algebra k D] (M : GL n D) : Prop :=
  ∀ S : Subalgebra k D, (∀ i j, (M : Matrix n n D) i j ∈ S) →
    (∀ i j, ((M⁻¹ : GL n D) : Matrix n n D) i j ∈ S) → ∀ x : D, x ∈ S

/-- Membership of both sets of entries lets us view the matrix as
a unit over the subalgebra. -/
theorem lift_matrix (S : Subalgebra k D) (M : GL n D)
    (h : ∀ i j, (M : Matrix n n D) i j ∈ S)
    (h' : ∀ i j, ((M⁻¹ : GL n D) : Matrix n n D) i j ∈ S) :
    ∃ N : GL n S, GeneralLinearGroup.map S.val.toRingHom N = M := by
  let m : Matrix n n S := Matrix.of fun i j => ⟨_, h i j⟩
  let l : Matrix n n S := Matrix.of fun i j => ⟨_, h' i j⟩
  let f : Matrix n n S →+* Matrix n n D := S.val.toRingHom.mapMatrix
  have hf : Function.Injective f := by
    intro x y he
    ext i j
    exact congrArg (fun z : Matrix n n D => z i j) he
  have hm : f m = M := rfl
  have hl : f l = (M⁻¹ : GL n D) := rfl
  have hml : m * l = 1 := hf (by rw [map_mul, hm, hl, map_one]; exact M.val_inv)
  have hlm : l * m = 1 := hf (by rw [map_mul, hm, hl, map_one]; exact M.inv_val)
  exact ⟨⟨m, l, hml, hlm⟩, Units.ext hm⟩

noncomputable abbrev generic (k : Type) [Field k] (n : Type) [Fintype n] [DecidableEq n] :
    GL n (GLHopf k n) :=
  GLHopf.pointsEquiv k (GLHopf k n) n (toConv (AlgHom.id k (GLHopf k n)))

theorem generic_apply (i j : n) :
    (generic k n : Matrix n n (GLHopf k n)) i j = glX k n i j := rfl

theorem generates_generic (k : Type) [Field k] (n : Type) [Fintype n] [DecidableEq n] :
    Generates k (generic k n) := by
  intro S hm hl x
  obtain ⟨N, he⟩ := lift_matrix S _ hm hl
  let g := (GLHopf.pointsEquiv k S n).symm N
  have he' : S.val.comp g.ofConv = AlgHom.id k (GLHopf k n) := by
    apply glHopf_algHom_ext
    intro i j
    have hN : GLHopf.pointsEquiv k S n g = N := MulEquiv.apply_symm_apply _ _
    rw [← hN] at he
    exact congrArg (fun z : GL n (GLHopf k n) => (z : Matrix n n (GLHopf k n)) i j) he
  have hx : (g.ofConv x).val = x := AlgHom.congr_fun he' x
  exact hx ▸ (g.ofConv x).property

theorem Generates.map (M : GL n D) (h : Generates k M) {T : Type} [CommRing T] [Algebra k T]
    (f : D →ₐ[k] T) (hf : Function.Surjective f) :
    Generates k (GeneralLinearGroup.map f.toRingHom M) := by
  intro S hm hl y
  obtain ⟨x, rfl⟩ := hf y
  exact h (S.comap f) hm (by rw [← map_inv] at hl; exact hl) x

end General

end AlgebraicGeometry.GroupScheme.RealForm
