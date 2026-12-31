import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Connected

/-! # The isometries with trivial action on a maximal null subspace and its quotient -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

attribute [local instance] gaFinite gaDomain

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

variable {D : ClassicalForm k W} {U : Submodule k W} {T : W →ₗ[k] W}

private def additive (T : W →ₗ[k] W) (ht : ∀ x, T (T x) = 0) :
    Representation k (Pt (GaHopf k)) W where
  toFun g := 1 + (Ga.pointsEquiv k k g).toAdd • T
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [ht,add_smul,add_comm,add_left_comm]

omit [IsAlgClosed k] in
private lemma additive_apply (ht : ∀ x, T (T x) = 0) (g : Pt (GaHopf k)) (x : W) :
    additive T ht g x = x + (Ga.pointsEquiv k k g).toAdd • T x := rfl

omit [IsAlgClosed k] in
private lemma additive_rational (ht : ∀ x, T (T x) = 0) : IsRational (additive T ht) := by
  intro f x
  refine ⟨algebraMap k _ (f x) + GaHopf.X k * algebraMap k _ (f (T x)), ?_⟩
  intro g
  rw [additive_apply, map_add, map_smul, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  rfl

omit [IsAlgClosed k] in
private lemma additive_isometry (ht : ∀ x, T (T x) = 0) (hu : D.Null U)
    (hT : ∀ x, T x ∈ U) (hi : Preserves D (1 + T)) (g : Pt (GaHopf k)) :
    Preserves D (additive T ht g) := by
  have hB (x y : W) : D.B x (T y) + D.B (T x) y = 0 := by
    have he := hi.1 x y
    change D.B (x + T x) (y + T y) = D.B x y at he
    rw [map_add D.B, LinearMap.add_apply, map_add, map_add, hu.1 (hT y) (T x) (hT x),
      add_zero, add_assoc, add_eq_left] at he
    exact he
  constructor
  · intro x y
    simp only [additive_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hu.1 (hT y) (T x) (hT x), smul_zero, add_zero, add_assoc, ← smul_add]
    rw [add_comm (D.B (T x) y),hB,smul_zero,add_zero]
  · intro x
    rcases D.kind with ⟨_,hq⟩|hq
    · simp [hq]
    have hz : D.B x (T x) = 0 := by
      rw [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hu.2 _ (hT x),
        show D.Q (x + T x) = D.Q x from hi.2 x, sub_self, sub_zero]
    rw [additive_apply,D.add_of_orthogonal (by rw [map_smul,hz,smul_zero]),
      QuadraticMap.map_smul, hu.2 _ (hT x), smul_zero, add_zero]

/-- A square-zero displacement through a totally isotropic subspace
belongs to the connected group, including in characteristic two. -/
lemma unipotent_mem (e : W ≃ₗ[k] (Fin d → k)) {u : W ≃ₗ[k] W}
    (hu : D.Null U) (hi : u ∈ isometries D) (hn : ∀ x, u x - x ∈ U)
    (hf : ∀ x ∈ U, u x = x) : u ∈ classical D e := by
  let T : W →ₗ[k] W := u.toLinearMap - 1
  have hT (x : W) : T x ∈ U := hn x
  have ht (x : W) : T (T x) = 0 := sub_eq_zero.mpr (hf _ (hT x))
  have hi' : Preserves D (1 + T) := by
    rw [show 1 + T = u.toLinearMap by unfold T; abel]
    exact hi
  apply rational_le_component e (additive_rational ht) (S := isometries D)
    (additive_isometry ht hu hT hi')
  obtain ⟨g,hg⟩ := (Ga.pointsEquiv k k).surjective (Multiplicative.ofAdd 1)
  exact ⟨g,LinearEquiv.ext fun x => by simp [additive_apply,hg,T]⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
