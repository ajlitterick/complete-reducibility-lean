import CompleteReducibility.AdjoinCentralisingTorus
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Diagonal.Hyperbolic
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Diagonal.Torus
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Factor
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.SO

/-! # Complete reducibility of the doubled SO₂ in Example 3.10(2) -/

open AlgebraicGeometry WithConv
open CategoryTheory
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] {m d : ℕ}
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)

/-- Apply the centralising-torus theorem to the trivial group. A parabolic
containing the values of the cocharacter also contains its closed image. -/
private lemma cochar_cr {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A]
    (c : Cocharacter k (Spec[k] A)) (S : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (h : ∀ x, x ∈ S ↔ ∃ t, (ev A) (cocharEval c t) = x) :
    IsGCompletelyReducible k A S := by
  have hbot : IsGCompletelyReducible k A ⊥ := fun b _ => ⟨_,⟨b,rfl,rfl⟩,bot_le⟩
  have ht := isGCompletelyReducible_closure_union_of_isTorus_commute _ hbot _
    (isTorusIdeal_cocharImageIdeal c) (by
      intro s _ x hx
      rw [Subgroup.mem_bot] at hx
      rw [hx]
      exact Commute.one_right _)
  intro b hb
  have hi : dynamicParabolicIdeal k A b ≤ cocharImageIdeal k c := by
    intro a ha
    apply (mem_cocharImageIdeal_iff c a).mpr
    intro t
    exact (killsIdeal_parabolic_iff_mem b _).mpr (hb ((h _).mpr ⟨t,rfl⟩)) a ha
  have hl := ht b ((Subgroup.closure_le _).mpr (by
    rintro x (hx|⟨s,hs,rfl⟩)
    · exact (show (⊥ : Subgroup _) ≤ dynamicParabolic k A b from bot_le) hx
    · exact (killsIdeal_parabolic_iff_mem b s).mp fun a ha => hs a (hi ha)))
  obtain ⟨L,hL,hle⟩ := hl
  refine ⟨L,hL,fun x hx => ?_⟩
  obtain ⟨t,rfl⟩ := (h x).mp hx
  exact hle (Subgroup.subset_closure (.inr ⟨_,killsIdeal_cocharImageIdeal_cocharEval c t,rfl⟩))

variable (b : (k × k) ≃ₗ[k] (Fin m → k))
  (e : ((k × k) × k × k) ≃ₗ[k] (Fin d → k))

local notation "H" => hyperbolicPlane k
local notation "V" => doubledPlane k
local notation "ρ" => natural H b
local notation "σ" => Representation.prod ρ ρ

private lemma doubled_reductive : ClassicalReductive V e := by
  apply reductive_natural
  apply noSub_orthogonal e _ (pair_nd plane_nd plane_nd)
  · simp [Module.finrank_prod]
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change pairB H H x y = (pairQ H H).polarBilin x y
    have hp : (H).B = (H).Q.polarBilin := rfl
    simp only [pairB_apply, hp, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, pairQ_apply, Prod.fst_add, Prod.snd_add]
    ring

/-- For the hyperbolic plane the doubled SO₂ is a torus in SO₄.
In particular it is completely reducible even in characteristic two. -/
theorem plane_diagonal_cr :
    ClassicalReductive V e ∧ (action σ).range ≤ classical V e ∧
      ClassicalCR V e (action σ).range := by
  let p := (repeatMap k (k × k)).comp (scale k)
  have hr : IsRational (linear (p.comp (Gm.pointsEquiv k k).toMonoidHom)) :=
    prod_rational (torus_rational (LinearEquiv.refl k (k × k)))
      (torus_rational (LinearEquiv.refl k (k × k)))
  have hp (t) : p t ∈ isometries V := repeat_isometry plane_nd (plane_scale t)
  obtain ⟨c,hc⟩ := lift_torus V e _ hr hp
  have he : (action σ).range = p.range := by
    rw [repeat_range,natural_range,special_orthogonal_plane,← MonoidHom.range_comp]
  rw [he]
  refine ⟨doubled_reductive e,?_,cochar_cr c _ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (natural_range V e).le ⟨_,hc t⟩
  · intro x
    constructor
    · rintro ⟨g,hg,rfl⟩
      have hm : action (natural V e) g ∈ p.range := by rw [natural_action]; exact hg
      obtain ⟨t,ht⟩ := hm
      have ht' := (hc t).trans ht
      rw [natural_action,natural_action,EmbeddingLike.apply_eq_iff_eq] at ht'
      exact ⟨t,congrArg _ (kPointsPullHom_mk_injective (classicalIdeal V e) ht')⟩
    · rintro ⟨t,rfl⟩
      refine ⟨cocharEval c t,⟨t,?_⟩,rfl⟩
      rw [← hc,natural_action]
      rfl

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
