import ReductiveReps.Weights.BlockEmbedding
import CompleteReducibility.Relative.Actors
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Relative

/-! # Reduction of relative complete reducibility to a single summand -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "L" => GLHopf k (Fin d)

open Subgroup

variable {m : ℕ} {b : W ≃ₗ[k] (Fin m → k)} (e : X ≃ₗ[k] (Fin d → k))
local notation "B" => GLHopf k (Fin m)

lemma test_modulo (K H J : Subgroup (X ≃ₗ[k] X))
    (he : H ⊔ centralizer (K : Set _) = J ⊔ centralizer (K : Set _)) :
    ConjugacyTest (points e K) (points e H) ↔ ConjugacyTest (points e K) (points e J) := by
  let C := centralizer (K : Set (X ≃ₗ[k] X))
  have hc : ∀ x ∈ points e C, ∀ y ∈ points e K, Commute x y := by
    intro x hx y hy
    apply (coord e).injective
    rw [map_mul,map_mul]
    exact (hx _ hy).symm
  rw [conjugacyTest_iff_sup_of_commute _ _ _ hc, conjugacyTest_iff_sup_of_commute _ (points e J) _ hc]
  have hm (Y : Subgroup (X ≃ₗ[k] X)) : points e Y ⊔ points e C = points e (Y ⊔ C) :=
    Subgroup.comap_sup_eq (coord e).toMonoidHom Y C (coord e).surjective
  rw [hm,hm,show H ⊔ C = J ⊔ C from he]

omit [IsAlgClosed k] in
lemma same_modulo {K H : Subgroup (X ≃ₗ[k] X)} (p : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X))
    (r : H →* (W ≃ₗ[k] W)) (hc : ∀ x, (p (r x))⁻¹ * x.val ∈ centralizer (K : Set _)) :
    H ⊔ centralizer (K : Set _) = r.range.map p ⊔ centralizer (K : Set _) := by
  let C := centralizer (K : Set (X ≃ₗ[k] X))
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · intro x hx
    let t : H := ⟨x,hx⟩
    have h : p (r t) ∈ r.range.map p := ⟨_,⟨t,rfl⟩,rfl⟩
    have hm := (r.range.map p ⊔ C).mul_mem (mem_sup_left h) (mem_sup_right (hc t))
    simpa only [mul_inv_cancel_left] using hm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    have hm := (H ⊔ C).mul_mem (mem_sup_left t.property) (mem_sup_right (C.inv_mem (hc t)))
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using hm

namespace BlockEmbedding

variable {p : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X)}
  (h : BlockEmbedding b p) (D : ClassicalForm k W) (E : ClassicalForm k X)

omit [IsAlgClosed k] in
lemma points_map {f : L →ₐc[k] B} (hf : ∀ g, coord e (pull f g) = p (coord b g))
    (H : Subgroup (W ≃ₗ[k] W)) :
    points e (H.map p) = (points b H).map (pull f) := by
  ext x
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨g,rfl⟩ := (coord b).surjective a
    exact ⟨g,ha,(coord e).injective ((hf g).trans he)⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨_,hg,(hf g).symm⟩

include h

lemma actor_embedding :
    ∃ f : L →ₐc[k] classicalRing D b, Function.Surjective f ∧
      points e ((classical D b).map p) = (pull f).range := by
  obtain ⟨g,hg,he⟩ := h.closed_embedding e
  refine ⟨(mkH (classicalIdeal D b)).comp g,Ideal.Quotient.mk_surjective.comp hg,?_⟩
  rw [points_map e he, points_classical, ← inc_range, kPointsPullHom_comp,
    MonoidHom.range_comp]

lemma actor_closed : IsZariskiClosedPoints (points e ((classical D b).map p)) := by
  obtain ⟨f,_,hf⟩ := actor_embedding e h D
  rw [hf]
  intro g hg
  apply exists_kPointsPullHom_eq_of_killsIdeal_ker f
  intro a ha
  apply hg
  rw [mem_vanishingIdeal_iff]
  rintro _ ⟨x,rfl⟩
  change x.ofConv (f a) = 0
  rw [show f a = 0 from ha,map_zero]

/-- A normaliser element has the same effect on the cocharacter
criterion as its action on the distinguished summand, once the
difference centralises the acting group. -/
theorem relative_iff_action (hr : ClassicalReductive E e) {H : Subgroup (X ≃ₗ[k] X)}
    (hK : (classical D b).map p ≤ classical E e) (hh : H ≤ classical E e)
    (r : H →* (W ≃ₗ[k] W)) (hi : ∀ x, r x ∈ isometries D)
    (hc : ∀ x, (p (r x))⁻¹ * x.val ∈ centralizer ((classical D b).map p : Set _)) :
    Relative E e ((classical D b).map p) H ↔ NullTest D (linear r.range.subtype) := by
  obtain ⟨f,hf,he⟩ := h.closed_embedding e
  rw [relative_iff E e hr (actor_closed e h D) hK hh,
    test_modulo e _ _ _ (same_modulo p r hc), points_map e he, points_map e he,
    test_embedding _ hf]
  exact relative_iff_natural D b _ (by rintro _ ⟨x,rfl⟩; exact hi x)

end BlockEmbedding

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
