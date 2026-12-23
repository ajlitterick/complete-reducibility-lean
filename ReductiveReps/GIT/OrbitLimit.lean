/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.GIT.HilbertMumford

/-!
# The Hilbert–Mumford theorem for points in the closure of an orbit

`G = Spec A` is a connected reductive group over `k = k̄`.

* `exists_orbit_algHom`: functions on a set which are regular along a map from `G(k)` give a homomorphism to `A`.
* `exists_cochar_of_algHom`: let `θ : R → A` be a homomorphism of `k`-algebras and `P : R → k` a `k`-point which kills `ker θ`, that is, a point in the closure
  of the image of `Spec θ`. If the coordinates of `g · w₁` come from `R` and those of `g · w₂` come from elements of `R` which vanish at `P`, then some
  cocharacter `γ` of `G` has only weights `≥ 0` in `w₁` and only weights `> 0` in `w₂`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- An algebra of functions on a set `X` which are regular along a map `G(k) → X` maps to the coordinate ring of `G`. -/
theorem exists_orbit_algHom [Algebra.FiniteType k A] [_root_.IsReduced A] {X : Type*} (F : Subalgebra k (X → k)) (orb : WithConv (A →ₐ[k] k) → X)
    (h : ∀ f ∈ F, ∃ a : A, ∀ g : WithConv (A →ₐ[k] k), f (orb g) = g.ofConv a) :
    ∃ θ : F →ₐ[k] A, ∀ (f : F) (g : WithConv (A →ₐ[k] k)), g.ofConv (θ f) = f.1 (orb g) := by
  choose θ hθ using fun f : F => h f.1 f.2
  have hu : ∀ {a a' : A}, (∀ g : WithConv (A →ₐ[k] k), g.ofConv a = g.ofConv a') → a = a' := fun h => eq_of_forall_point h
  exact ⟨AlgHom.mk' (RingHom.mk' ⟨⟨θ, hu fun g => by rw [← hθ, map_one]; rfl⟩, fun a b => hu fun g => by rw [← hθ, map_mul, ← hθ, ← hθ]; rfl⟩
    fun a b => hu fun g => by change g.ofConv (θ (a + b)) = g.ofConv (θ a + θ b); rw [← hθ, map_add, ← hθ, ← hθ]; rfl)
    fun r a => hu fun g => by change g.ofConv (θ (r • a)) = g.ofConv (r • θ a); rw [← hθ, map_smul, ← hθ]; rfl, fun f g => (hθ f g).symm⟩

/-- **The Hilbert–Mumford theorem.** -/
theorem exists_cochar_of_algHom [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁] [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    {ρ₁ : Representation k (WithConv (A →ₐ[k] k)) W₁} {ρ₂ : Representation k (WithConv (A →ₐ[k] k)) W₂} (hρ₁ : IsRational ρ₁) (hρ₂ : IsRational ρ₂)
    (w₁ : W₁) (w₂ : W₂) {R : Type*} [CommRing R] [Algebra k R] (θ : R →ₐ[k] A) (P : R →ₐ[k] k) (hP : ∀ r, θ r = 0 → P r = 0)
    (h1 : ∀ ψ : Module.Dual k W₁, ∃ r, ∀ g : WithConv (A →ₐ[k] k), g.ofConv (θ r) = ψ (ρ₁ g w₁))
    (h2 : ∀ ψ : Module.Dual k W₂, ∃ r, P r = 0 ∧ ∀ g : WithConv (A →ₐ[k] k), g.ofConv (θ r) = ψ (ρ₂ g w₂)) :
    ∃ γ : Cocharacter k (Spec[k] A), WeightGE ρ₁ γ 0 w₁ ∧ WeightGE ρ₂ γ 1 w₂ := by
  let K := FractionRing A
  let x : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  have hx : Function.Injective x := IsFractionRing.injective A K
  let S : Subring K := ((x.comp θ : R →ₐ[k] K) : R →+* K).range
  let J : Ideal S := (RingHom.ker (P : R →+* k)).map ((x.comp θ : R →ₐ[k] K) : R →+* K).rangeRestrict
  have hJ : J ≠ ⊤ := fun h => by
    have h3 : (1 : S) ∈ J := h ▸ trivial
    obtain ⟨r, hr, hr1⟩ := (Ideal.mem_map_iff_of_surjective _ (RingHom.rangeRestrict_surjective _)).1 h3
    have h4 : x (θ r) = 1 := congrArg Subtype.val hr1
    have h5 : θ (r - 1) = 0 := hx (by rw [map_sub, map_sub, h4, map_one, map_one, sub_self, map_zero])
    have h6 := hP _ h5
    have h7 : P r = 0 := hr
    rw [map_sub, h7, map_one, zero_sub, neg_eq_zero] at h6
    exact one_ne_zero h6
  obtain ⟨O, hSO, hJO⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ
  have hθ : ∀ r, x (θ r) ∈ O := fun r => hSO ⟨r, rfl⟩
  refine exists_cochar_of_place hred hρ₁ hρ₂ w₁ w₂ x hx O (fun r => ?_) (fun ψ => ?_) fun ψ => ?_
  · have := hθ (algebraMap k R r)
    rwa [AlgHom.commutes, AlgHom.commutes] at this
  · obtain ⟨r, hr⟩ := h1 ψ
    have he : θ r = coef hρ₁ ψ w₁ := eq_of_forall_point (k := k) fun g => by rw [hr, ofConv_coef]
    rw [← he]; exact hθ r
  · obtain ⟨r, hr0, hr⟩ := h2 ψ
    have he : θ r = coef hρ₂ ψ w₂ := eq_of_forall_point (k := k) fun g => by rw [hr, ofConv_coef]
    rw [← he]; exact (ValuationSubring.mem_nonunits_iff O).1 (hJO ⟨⟨_, r, rfl⟩, Ideal.mem_map_of_mem _ (show r ∈ RingHom.ker (P : R →+* k) from hr0), rfl⟩)

end GroupScheme
end AlgebraicGeometry
