/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# Coroots are determined by the root set

For a finite set `Φ` of a lattice `X` spanning `X` rationally, and `α ∈ Φ`, there is at most one
`a : X →+ ℤ` with `a α = 2` such that `x ↦ x - a x • α` preserves `Φ`
(`coroot_unique_of_finite`; Mathlib's `Module.Dual.eq_of_preReflection_mapsTo'`).

Consequently, if the root set of a connected reductive group `G` with maximal torus `T` is a
known finite set `Φ`, spanning `X(T)` rationally, the coroot of `α` in `reductiveRootDatum` is any
`a` with `a α = 2` whose reflection preserves `Φ` (`reductiveRootDatum_coroot_eq_of_mapsTo`).
-/

open AlgebraicGeometry Module

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Coroot uniqueness from a finite root set.** If `Φ ⊆ X` is finite and rationally spans `X`
(every `x` has a nonzero integer multiple in `span_ℤ Φ`), `α ∈ Φ`, and `a, b : X →+ ℤ` both take
the value `2` at `α` and have reflections `x ↦ x - a x • α`, `x ↦ x - b x • α` preserving `Φ`,
then `a = b`. -/
theorem coroot_unique_of_finite {X : Type*} [AddCommGroup X] [IsTorsionFree ℤ X]
    {Φ : Set X} (hΦ : Φ.Finite) (hspan : ∀ x : X, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ Φ)
    {α : X} (hα : α ∈ Φ) {a b : X →+ ℤ} (ha : a α = 2) (hb : b α = 2)
    (hma : Set.MapsTo (fun x => x - a x • α) Φ Φ)
    (hmb : Set.MapsTo (fun x => x - b x • α) Φ Φ) : a = b := by
  have key := Module.Dual.eq_of_preReflection_mapsTo' (R := ℤ) hΦ
    (Submodule.subset_span hα) (f := a.toIntLinearMap) (g := b.toIntLinearMap)
    (by simpa using ha)
    (fun y hy => by simpa [Module.preReflection_apply] using hma hy) (by simpa using hb)
    (fun y hy => by simpa [Module.preReflection_apply] using hmb hy)
  ext x
  obtain ⟨n, hn, hx⟩ := hspan x
  have h1 := congrArg (fun F => F ⟨n • x, hx⟩) key
  simp only [LinearMap.dualMap_apply, Submodule.subtype_apply] at h1
  change a (n • x) = b (n • x) at h1
  simp only [map_zsmul, smul_eq_mul] at h1
  exact mul_left_cancel₀ hn h1

section Reductive

open CategoryTheory

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- **The coroots of `reductiveRootDatum` are determined by the root set.** If the root set of
`G` with respect to `T` is a finite set `Φ` spanning `X(T)` rationally, then any `a : X(T) →+ ℤ`
with `a α = 2` whose reflection `x ↦ x - a x • α` preserves `Φ` is the coroot of `α`. -/
theorem reductiveRootDatum_coroot_eq_of_mapsTo (Φ : Set (CharLattice k I))
    (hΦ : rootSet I hT.isTorus = Φ)
    (hspan : ∀ x : CharLattice k I, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ Φ)
    {α : CharLattice k I} (hα : α ∈ Φ) {a : CharLattice k I →+ ℤ} (ha : a α = 2)
    (hma : Set.MapsTo (fun x => x - a x • α) Φ Φ) :
    a = (reductiveRootDatum I hred hT).coroot ⟨α, hΦ ▸ hα⟩ := by
  let _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have hα' : α ∈ rootSet I hT.isTorus := hΦ ▸ hα
  obtain ⟨hc2, hcs⟩ := weylRootDatum_s_smul I hred hT hα'
  have hΦfin : Φ.Finite := hΦ ▸ finite_rootSet I hT.isTorus
  refine coroot_unique_of_finite hΦfin hspan hα ha hc2 hma ?_
  intro x hx
  have hx' : x ∈ (weylRootDatum I hred hT).Φ := by rw [weylRootDatum_Φ, hΦ]; exact hx
  have := (weylRootDatum I hred hT).smul_mem ((weylRootDatum I hred hT).s α) hx'
  rw [hcs x, weylRootDatum_Φ, hΦ] at this
  exact this

end Reductive

end GroupScheme
end AlgebraicGeometry
