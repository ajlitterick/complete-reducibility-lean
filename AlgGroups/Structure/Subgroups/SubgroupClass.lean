/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-!
# Classes of subgroups of `G(k)` closed under conjugation

For `G = Spec A` over a field `k`, a *class of subgroups* is a predicate
`𝒞 : Subgroup (WithConv (A →ₐ[k] k)) → Prop` on abstract subgroups of `G(k)`. This file records:

* `IsConjInvariant 𝒞`: `𝒞` is closed under `G(k)`-conjugation;
* `IsConnectedClosedPoints X`: `X` is Zariski closed with prime vanishing ideal, i.e. `X` is the
  group of `k`-points of a closed connected subgroup;
* three classes of subgroups, Zariski closed, closed connected and
  finite subgroups, are closed under conjugation
  (`isConjInvariant_isZariskiClosedPoints`, `isConjInvariant_isConnectedClosedPoints`,
  `isConjInvariant_finite`);
* the vanishing ideal of a conjugate (`vanishingIdeal_conjSubgroup`);
* for a closed subgroup `H = Spec (A ⧸ I)` with `pull : H(k) ↪ G(k)`: the vanishing ideal of
  `pull X` (`vanishingIdeal_map_pull`), and each of the three classes holds for `X` in `H(k)` iff
  it holds for `pull X` in `G(k)` (`isZariskiClosedPoints_map_pull_iff`,
  `isConnectedClosedPoints_map_pull_iff`, `finite_map_pull_iff`); `pull` commutes with
  conjugation (`map_pull_conjSubgroup`).
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]

section Conj

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A class `𝒞` of subgroups of `G(k)` is **closed under conjugation** by `G(k)`. -/
def IsConjInvariant (𝒞 : Subgroup (WithConv (A →ₐ[k] k)) → Prop) : Prop :=
  ∀ (g : WithConv (A →ₐ[k] k)) (X : Subgroup (WithConv (A →ₐ[k] k))), 𝒞 X → 𝒞 (conjSubgroup g X)

lemma isConjInvariant_true : IsConjInvariant (k := k) (A := A) fun _ => True :=
  fun _ _ _ => trivial

/-- `h(conj_g a) = (g h g⁻¹)(a)`. -/
lemma ofConv_conjAlgEquiv_apply (h g : WithConv (A →ₐ[k] k)) (a : A) :
    h.ofConv (conjAlgEquiv g a) = (g * h * g⁻¹).ofConv a :=
  congrArg (fun f : A →ₐ[k] k => f a) (comp_conjAlgEquiv h g)

/-- The vanishing ideal of `g X g⁻¹` is the preimage of that of `X` under `conj_g`. -/
lemma vanishingIdeal_conjSubgroup (g : WithConv (A →ₐ[k] k)) (X : Subgroup (WithConv (A →ₐ[k] k))) :
    vanishingIdeal k A (conjSubgroup g X) = (vanishingIdeal k A X).comap (conjAlgEquiv g) := by
  ext a
  simp only [mem_vanishingIdeal_iff, Ideal.mem_comap, mem_conjSubgroup_iff]
  constructor
  · intro h x hx
    erw [ofConv_conjAlgEquiv_apply]
    exact h _ (by simpa [mul_assoc] using hx)
  · intro h y hy
    have := h _ hy
    erw [ofConv_conjAlgEquiv_apply] at this; rwa [ show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at this

/-- `finite` is closed under conjugation. -/
lemma isConjInvariant_finite :
    IsConjInvariant (k := k) (A := A) fun X => (X : Set (WithConv (A →ₐ[k] k))).Finite := by
  intro g X hX
  rw [conjSubgroup, Subgroup.coe_map]
  exact hX.image _

/-- `X ≤ G(k)` is **closed and connected**: Zariski closed with prime vanishing ideal. -/
def IsConnectedClosedPoints (X : Subgroup (WithConv (A →ₐ[k] k))) : Prop :=
  IsZariskiClosedPoints X ∧ (vanishingIdeal k A X).IsPrime

/-- Zariski closed subgroups are closed under conjugation. -/
lemma isConjInvariant_isZariskiClosedPoints :
    IsConjInvariant (k := k) (A := A) IsZariskiClosedPoints := by
  intro g X hX y hy
  rw [mem_conjSubgroup_iff]
  refine hX _ fun b hb => ?_
  have h := hy (conjAlgEquiv g⁻¹ b) ?_
  · rwa [ofConv_conjAlgEquiv_apply, inv_inv] at h
  · rw [vanishingIdeal_conjSubgroup, Ideal.mem_comap]
    intro x hx
    erw [ofConv_conjAlgEquiv_apply, ofConv_conjAlgEquiv_apply]
    rw [
      show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group]
    exact hb x hx

/-- Closed connected subgroups are closed under conjugation. -/
lemma isConjInvariant_isConnectedClosedPoints :
    IsConjInvariant (k := k) (A := A) IsConnectedClosedPoints := by
  rintro g X ⟨hX, hP⟩
  refine ⟨isConjInvariant_isZariskiClosedPoints g X hX, ?_⟩
  rw [vanishingIdeal_conjSubgroup]
  exact Ideal.IsPrime.comap _

end Conj

section Pull

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A) [I.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- The vanishing ideal in `A` of `pull X` is the preimage of that of `X` in `A ⧸ I`. -/
lemma vanishingIdeal_map_pull (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    vanishingIdeal k A (X.map pull) = (vanishingIdeal k (A ⧸ I) X).comap (Ideal.Quotient.mk I) := by
  ext a
  simp only [mem_vanishingIdeal_iff, Ideal.mem_comap, Subgroup.mem_map]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- `pull` commutes with conjugation: `pull (h X h⁻¹) = pull h · pull X · (pull h)⁻¹`. -/
lemma map_pull_conjSubgroup (h : WithConv ((A ⧸ I) →ₐ[k] k))
    (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    (conjSubgroup h X).map pull = conjSubgroup (pull h) (X.map pull) := by
  rw [conjSubgroup, conjSubgroup, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]

lemma finite_map_pull_iff (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    ((X.map pull : Subgroup _) : Set (WithConv (A →ₐ[k] k))).Finite ↔
      (X : Set (WithConv ((A ⧸ I) →ₐ[k] k))).Finite := by
  rw [Subgroup.coe_map]
  exact Set.finite_image_iff (kPointsPullHom_mk_injective I).injOn

/-- `X` is closed in `H(k)` iff `pull X` is closed in `G(k)`. -/
lemma isZariskiClosedPoints_map_pull_iff (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    IsZariskiClosedPoints (X.map pull) ↔ IsZariskiClosedPoints X := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, hxy⟩ := h (pull y) fun a ha => by
      rw [vanishingIdeal_map_pull, Ideal.mem_comap] at ha
      exact hy _ ha
    rwa [← kPointsPullHom_mk_injective I hxy]
  · intro h y hy
    have hyI : KillsIdeal k A I y := fun a ha => hy a fun _ ⟨x, _, hx⟩ => by
      rw [← hx]
      change x.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    obtain ⟨yB, rfl⟩ := exists_kPointsPullHom_mk_eq I hyI
    refine ⟨yB, h yB fun b hb => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hy a (by rw [vanishingIdeal_map_pull, Ideal.mem_comap]; exact hb)

/-- `X` is closed connected in `H(k)` iff `pull X` is closed connected in `G(k)`. -/
lemma isConnectedClosedPoints_map_pull_iff (X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    IsConnectedClosedPoints (X.map pull) ↔ IsConnectedClosedPoints X := by
  rw [IsConnectedClosedPoints, IsConnectedClosedPoints, isZariskiClosedPoints_map_pull_iff,
    vanishingIdeal_map_pull]
  refine and_congr_right fun _ => ⟨fun hP => ?_, fun hP => Ideal.IsPrime.comap _⟩
  rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (vanishingIdeal k (A ⧸ I) X)]
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  intro a ha x _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end Pull

end GroupScheme
end AlgebraicGeometry
