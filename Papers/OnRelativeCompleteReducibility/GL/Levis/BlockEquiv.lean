import Papers.OnRelativeCompleteReducibility.GL.Flags.Basic
import Mathlib.Algebra.DirectSum.Module

/-! # The full block subgroup as a product of general linear groups -/

namespace DirectSum.IsInternal

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq I]
  {D : I → Submodule R M}

/-- Assemble a family of linear automorphisms of the summands.
Zero summands and infinite families are allowed. -/
noncomputable def assemble (h : IsInternal D) (f : ∀ i, D i ≃ₗ[R] D i) : M ≃ₗ[R] M :=
  let e := LinearEquiv.ofBijective (coeLinearMap D) h
  e.symm.trans ((congrLinearEquiv f).trans e)

lemma assemble_apply (h : IsInternal D) (f : ∀ i, D i ≃ₗ[R] D i) (i : I) (x : D i) :
    h.assemble f x = f i x := by
  let e := LinearEquiv.ofBijective (coeLinearMap D) h
  have he : e.symm x = lof R I (fun j => D j) i x :=
    e.symm_apply_eq.mpr (coeLinearMap_lof D i x).symm
  change coeLinearMap D (congrLinearEquiv f (e.symm x)) = _
  rw [he, coe_congrLinearEquiv, lmap_lof, coeLinearMap_lof]
  rfl

end DirectSum.IsInternal

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {I : Type*} {D : I → Submodule k (n → k)}

/-- Restrict a block-preserving automorphism to each summand. -/
noncomputable def blockRestriction (D : I → Submodule k (n → k)) :
    flagStab (Set.range D) →* (∀ i, D i ≃ₗ[k] D i) where
  toFun g i := (act g.val).ofSubmodules (D i) (D i) (g.property _ (Set.mem_range_self i))
  map_one' := by
    funext i
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change act (1 : Pt k n) x = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    funext i
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change act (g.val * h.val) x = act g.val (act h.val x)
    rw [map_mul]
    rfl

lemma blockRestriction_apply (g : flagStab (Set.range D)) (i : I) (x : D i) :
    (blockRestriction D g i x).val = act g.val x := rfl

lemma blockRestriction_injective (h : (⨆ i, D i) = ⊤) :
    Function.Injective (blockRestriction D) := by
  intro a b he
  apply Subtype.ext
  apply act.injective
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ ⨆ i, D i := h.symm ▸ mem_top
  refine Submodule.iSup_induction D (motive := fun y => act a.val y = act b.val y) hx ?_
    (by rw [map_zero, map_zero]) (fun y z hy hz => by rw [map_add, map_add, hy, hz])
  intro i y hy
  exact congrArg (fun f : ∀ j, D j ≃ₗ[k] D j => (f i ⟨y,hy⟩).val) he

variable [DecidableEq I]

lemma blockRestriction_surjective (h : IsInternal D) :
    Function.Surjective (blockRestriction D) := by
  intro f
  obtain ⟨g,hg⟩ := (act (k := k) (n := n)).surjective (h.assemble f)
  have he (i : I) (x : D i) : act g x = (f i x).val := by rw [hg, h.assemble_apply]
  have hg' : g ∈ flagStab (Set.range D) := by
    rintro _ ⟨i,rfl⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (he i ⟨y,hy⟩).symm ▸ (f i ⟨y,hy⟩).property
    · intro hx
      obtain ⟨y,hy⟩ := (f i).surjective ⟨x,hx⟩
      exact ⟨y,y.property,(he i y).trans (congrArg Subtype.val hy)⟩
  refine ⟨⟨g,hg'⟩, ?_⟩
  funext i
  exact LinearEquiv.ext fun x => Subtype.ext (he i x)

/-- An isomorphism of groups of points, given by actual restrictions. -/
noncomputable def blockEquiv (h : IsInternal D) :
    flagStab (Set.range D) ≃* (∀ i, D i ≃ₗ[k] D i) :=
  MulEquiv.ofBijective (blockRestriction D)
    ⟨blockRestriction_injective ((isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp h).2,
      blockRestriction_surjective h⟩

end AlgebraicGeometry.GroupScheme.«GL»
