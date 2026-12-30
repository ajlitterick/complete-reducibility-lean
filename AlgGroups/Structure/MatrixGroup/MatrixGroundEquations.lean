import AlgGroups.Foundations.MatrixGroup.MatrixEquations
import AlgGroups.LinearAlgebra.TensorCoefficients
import AlgGroups.Structure.RootSubgroups.Product

/-! # All ground-field equations of a geometric matrix group -/

open Matrix AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped TensorProduct

universe u

namespace WeightedDescent

variable {n : Type} [Fintype n] [DecidableEq n]
    {F k : Type u} [Field F] [Field k] [Algebra F k]
    {R T : Type u} [CommRing R] [Algebra F R] [CommRing T] [Algebra F T]
    {w : n → ℤ}

/-- A geometric ideal can have coefficients outside F. We use the
coefficients of all its equations, without assuming descent. -/
def conditions (F : Type u) [Field F] [Algebra F k] (J : Ideal (GLHopf k n)) :
    Set (GLHopf F n) :=
  {a | ∃ b ∈ J, ∃ φ : k →ₗ[F] F, a = coeff φ (GL.fromScalar F k n b)}

noncomputable abbrev extend (F k : Type u) [Field F] [Field k] [Algebra F k]
    {R : Type u} [CommRing R] [Algebra F R] :
    GL n R →* GL n (k ⊗[F] R) :=
  GeneralLinearGroup.map (Algebra.TensorProduct.includeRight (R := F) (A := k) (B := R)).toRingHom

theorem eval_extend (g : GL n R) :
    evaluation k (extend F k g) =
      (Algebra.TensorProduct.map (AlgHom.id k k) (evaluation F g)).comp
        (GL.fromScalar F k n).toAlgHom := by
  apply glHopf_algHom_ext
  intro i j
  rw [eval_entry,AlgHom.comp_apply]
  change _ = Algebra.TensorProduct.map (AlgHom.id k k) (evaluation F g)
    (GL.fromScalar F k n (glX k n i j))
  rw [GL.fromScalar_glX,Algebra.TensorProduct.map_tmul,eval_entry]
  rfl

variable {J : Ideal (GLHopf k n)}

theorem conditions_iff (g : GL n R) :
    g ∈ zeros (conditions F J) R ↔
      ∀ a ∈ J, evaluation k (extend F k g) a = 0 := by
  simp only [eval_extend,AlgHom.comp_apply,tensor_map_zero_iff]
  exact ⟨fun h b hb φ => h _ ⟨b,hb,φ,rfl⟩,
    by rintro h _ ⟨b,hb,φ,rfl⟩; exact h b hb φ⟩

variable [J.IsHopfIdeal k]

/-- Base extension of an R-point to k ⊗ R followed by membership
in the given geometric subgroup. -/
noncomputable def groupOver (F : Type u) [Field F] [Algebra F k] (J : Ideal (GLHopf k n))
    [J.IsHopfIdeal k] (R : Type u) [CommRing R] [Algebra F R] : Subgroup (GL n R) :=
  (killsSubgroupGen J (k ⊗[F] R)).comap
    ((GLHopf.pointsEquiv k _ n).symm.toMonoidHom.comp (extend F k))

theorem groupOver_iff (g : GL n R) :
    g ∈ groupOver F J R ↔ g ∈ zeros (conditions F J) R :=
  (mem_killsSubgroupGen_iff J ((GLHopf.pointsEquiv k _ n).symm (extend F k g))).trans
    (conditions_iff g).symm

theorem groupOver_field (g : GL n F) (h : g ∈ groupOver F J F) :
    GeneralLinearGroup.map (algebraMap F k) g ∈ zeros (J : Set (GLHopf k n)) k := by
  let e : k ⊗[F] F →ₐ[k] k := Algebra.TensorProduct.rid F k k
  have he : GeneralLinearGroup.map (algebraMap F k) g =
      GeneralLinearGroup.map e.toRingHom (extend F k g) := by
    apply GeneralLinearGroup.ext
    intro i j
    change algebraMap F k (g.val i j) = e (1 ⊗ₜ[F] g.val i j)
    simp [e,Algebra.smul_def]
  rw [he]
  exact zeros_map e ((conditions_iff g).mp ((groupOver_iff g).mp h))

end WeightedDescent
