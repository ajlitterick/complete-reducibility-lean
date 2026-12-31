import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Levi
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Limit
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction

/-! # The intrinsic Levi projection of the diagonal subgroup -/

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

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)

lemma mem_inside_iff {D : ClassicalForm k W} {e : W ≃ₗ[k] (Fin d → k)}
    {H : Subgroup (W ≃ₗ[k] W)} {x : Pt (classicalRing D e)} :
    (ev (classicalRing D e)) x ∈ inside D e H ↔ action (natural D e) x ∈ H := by
  rw [natural_action]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  have he' := (ev (classicalRing D e)).injective he
  subst y
  exact hy

lemma natural_injective {D : ClassicalForm k W} {e : W ≃ₗ[k] (Fin d → k)} :
    Function.Injective (action (natural D e)) := by
  intro x y he
  rw [natural_action, natural_action] at he
  exact kPointsPullHom_mk_injective _ ((coord e).injective he)

open ClassicalGroups.SplitPair Diagonal.SplitPair

omit [IsAlgClosed k] in
lemma Frame.plus_eq {D : ClassicalForm k W} {hd : D.B.Nondegenerate} (F : Frame hd) :
    plus F.e = slope W (1:k) := by
  ext x
  constructor
  · rintro ⟨⟨x,y⟩,hy,rfl⟩
    have he : y = 0 := by simpa using mem_slope.mp hy
    simp [he, F.first]
  · intro hx
    have he : x = (x.1,x.1) := Prod.ext rfl (by simpa using mem_slope.mp hx)
    exact ⟨(x.1,0), by simp, by simp [F.first, ← he]⟩

namespace SimpleAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {D : ClassicalForm k W} {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  (s : SimpleAction D ρ) (e : (W × W) ≃ₗ[k] (Fin d → k))
  [FiniteDimensional k W]

local notation "R" => classicalRing s.sum e

set_option maxHeartbeats 600000 in
lemma projected_limit (h₂ : (2:k) = 0) (F : Frame s.nd) {c : Cocharacter k (Spec[k] R)}
    (hc : Scaling s.sum F.e e c) (g : parSubgroup k k c) {x : Pt A}
    (hx : action (natural s.sum e) g.val = action (ρ.prod ρ) x) :
    action (natural s.sum e) (limitMapPoints c g) = action (F.projected ρ) x := by
  have hm : (ev R) (limitMapPoints c g) ∈ dynamicLevi k R c :=
    (mem_dynamicLevi_mapMulEquiv_iff _ _ _ _).mpr (limitMapPoints_mem_leviSubgroup c g)
  rw [hc.levi] at hm
  have hl (y : W) : action (natural s.sum e) (limitMapPoints c g) (F.e (y,0)) =
      F.e (action ρ x y,0) := by
    apply hc.limit_first
    rw [hx]
    exact (F.diagonal_blocks ρ x).1 y
  have hr := fun y : W => stabiliser_action hm.2 (F.e (0,y)) (mem_minus.mpr rfl)
  have hu := (F.splitPair h₂).eq_generalLinear (f := action (natural s.sum e) (limitMapPoints c g))
    (natural_preserves s.sum e (limitMapPoints c g)) hl hr
  rw [hu]
  symm
  apply (F.splitPair h₂).eq_generalLinear (f := action (F.projected ρ) x)
    (g := action ρ x) (F.projected_preserves h₂ s.preserves x)
  · intro y
    simp [F.projected_action]
  · intro y
    simp [F.projected_action]

variable [Algebra.FiniteType k A] [IsDomain A] [Nontrivial W]

theorem projection_image (h₂ : (2:k) = 0) (F : Frame s.nd) {c : Cocharacter k (Spec[k] R)}
    (hc : Scaling s.sum F.e e c) :
    ((inside s.sum e (action (ρ.prod ρ)).range).comap (dynamicParabolic k R c).subtype).map
      (limitMap k R c) = inside s.sum e (action (F.projected ρ)).range := by
  apply le_antisymm
  · rintro _ ⟨⟨p,hp⟩,hx,rfl⟩
    obtain ⟨g,rfl⟩ := (ev R).surjective p
    obtain ⟨x,he⟩ := mem_inside_iff.mp hx
    let u : parSubgroup k k c := ⟨g,(mem_dynamicParabolic_mapMulEquiv_iff k R c g).mp hp⟩
    rw [← mapMulEquiv_limitMapPoints c u, mem_inside_iff]
    exact ⟨x,(s.projected_limit e h₂ F hc u he.symm).symm⟩
  · intro p hp
    obtain ⟨g,rfl⟩ := (ev R).surjective p
    obtain ⟨x,he⟩ := mem_inside_iff.mp hp
    obtain ⟨z,hz⟩ := (natural_range s.sum e).ge (s.diagonal_le e ⟨x,rfl⟩)
    have hz' : (ev R) z ∈ inside s.sum e (action (ρ.prod ρ)).range :=
      mem_inside_iff.mpr ⟨x,hz.symm⟩
    have hpar : (ev R) z ∈ dynamicParabolic k R c := by
      rw [hc.parabolic,F.plus_eq]
      exact (s.even_parabolic e h₂).2.2.1 hz'
    let u : parSubgroup k k c := ⟨z,(mem_dynamicParabolic_mapMulEquiv_iff k R c z).mp hpar⟩
    refine ⟨⟨_,hpar⟩,hz',?_⟩
    rw [← mapMulEquiv_limitMapPoints c u]
    exact congrArg (ev R) (natural_injective ((s.projected_limit e h₂ F hc u hz).trans he))

end SimpleAction

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
