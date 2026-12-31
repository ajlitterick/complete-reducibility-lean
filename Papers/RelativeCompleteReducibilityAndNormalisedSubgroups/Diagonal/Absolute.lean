import AlgGroups.Foundations.GLReductive.Main
import ReductiveReps.Weights.LinearCoordinates
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Actions
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Semisimplicity.RestrictionToActor

/-! # Classical complete reducibility in intrinsic coordinates -/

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
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)
local notation "L" => GLHopf k (Fin d)

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))

/-- The closed matrix-group model of the classical group. -/
abbrev classicalRing := L ⧸ classicalIdeal D e

/-- Inclusion of a linear subgroup into the intrinsic point group. -/
def inside (H : Subgroup (W ≃ₗ[k] W)) :
    Subgroup (Points (Spec[k] (classicalRing D e)) (baseSpec k)) :=
  ((points e H).comap (inc (classicalIdeal D e))).map (ev (classicalRing D e)).toMonoidHom

abbrev ClassicalCR (H : Subgroup (W ≃ₗ[k] W)) :=
  IsGCompletelyReducible k (classicalRing D e) (inside D e H)

abbrev ClassicalReductive := IsReductive k (Spec[k] (classicalRing D e))

lemma classicalCR_iff_relative (hr : ClassicalReductive D e)
    (H : Subgroup (W ≃ₗ[k] W)) (hH : H ≤ classical D e) :
    ClassicalCR D e H ↔
      IsRelativelyGCompletelyReducible k L (ClosedSubgroupScheme.ofHopfIdeal k L
        (classicalIdeal D e)) ((points e H).map (ev L).toMonoidHom) := by
  have hG : IsReductive k (Spec[k] L) := isReductive_GLScheme k (Fin d)
  have hle : points e H ≤ V (classicalIdeal D e) :=
    (show points e H ≤ points e (classical D e) from fun _ h => hH h).trans
      (points_classical D e).le
  rw [ClassicalCR, inside, ← isRelativelyGCompletelyReducible_iff_of_subgroup _ hr hG, Subgroup.map_comap_eq, inc_range,
    inf_eq_right.mpr hle]

lemma classicalCR_iff_test (hr : ClassicalReductive D e)
    (ρ : Representation k Γ W) (hρ : (action ρ).range ≤ classical D e) :
    ClassicalCR D e (action ρ).range ↔ NullTest D ρ :=
  (classicalCR_iff_relative D e hr _ hρ).trans (relative_iff_test D e ρ fun g =>
    classical_le D e (hρ ⟨g,rfl⟩))

/-- Reductivity from invariant complements on the natural module. -/
lemma reductive_of_complements
    (hs : ∀ U : Submodule k W, (∀ g ∈ classical D e, ∀ x ∈ U, g x ∈ U) →
      ∃ Z, IsCompl U Z ∧ ∀ g ∈ classical D e, ∀ x ∈ Z, g x ∈ Z) :
    ClassicalReductive D e := by
  apply isReductive_of_semisimple_natural
  intro U hu
  obtain ⟨U,rfl⟩ := (Submodule.orderIsoMapComap e).surjective U
  have he (g : Pt L) (x : W) : (pointMatrix g).mulVec (e x) = e (coord e g x) := by
    rw [coord_std, stdRep_eq_mulVec, e.apply_symm_apply]
    rfl
  have h (g : Pt L) : KillsIdeal k L (classicalIdeal D e) g ↔ coord e g ∈ classical D e := by
    rw [← mem_killSubgroup_iff, ← points_classical]
    rfl
  have hs' : ∀ g ∈ classical D e, ∀ x ∈ U, g x ∈ U := by
    intro g hg x hx
    obtain ⟨p,rfl⟩ := (coord e).surjective g
    have hy := hu p ((h p).mpr hg) (e x) ⟨x,hx,rfl⟩
    rw [he, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, e.symm_apply_apply] at hy
    exact hy
  obtain ⟨Z,hZ,hZ'⟩ := hs U hs'
  refine ⟨Submodule.orderIsoMapComap e Z, (Submodule.orderIsoMapComap e).isCompl_iff.mp hZ, ?_⟩
  rintro g hg _ ⟨x,hx,rfl⟩
  exact ⟨_,hZ' _ ((h g).mp hg) x hx, (he g x).symm⟩

/-- Natural rational representation on the given space. -/
def natural : Representation k (Pt (classicalRing D e)) W :=
  transport e.symm (stdRep (mkH (classicalIdeal D e)))

lemma natural_rational : IsRational (natural D e) :=
  transport_rational e.symm (isRational_stdRep (mkH (classicalIdeal D e)))

lemma natural_action (g : Pt (classicalRing D e)) :
    action (natural D e) g = coord e (inc (classicalIdeal D e) g) :=
  LinearEquiv.ext fun x => (coord_pull e (mkH (classicalIdeal D e)) g x).symm

lemma natural_range : (action (natural D e)).range = classical D e := by
  ext g
  obtain ⟨p,rfl⟩ := (coord e).surjective g
  change (∃ x, action (natural D e) x = coord e p) ↔ p ∈ points e (classical D e)
  simp only [natural_action, EmbeddingLike.apply_eq_iff_eq, points_classical, ← inc_range]
  rfl

lemma natural_preserves (g : Pt (classicalRing D e)) : Preserves D (natural D e g) :=
  classical_le D e ((natural_range D e).le ⟨g,rfl⟩)

lemma reductive_natural (hr : NoSub (natural D e)) : ClassicalReductive D e := by
  apply reductive_of_complements
  intro U hu
  rcases hr U (fun g => hu _ ((natural_range D e).le ⟨g,rfl⟩)) with rfl|rfl
  · exact ⟨⊤,isCompl_bot_top,fun _ _ _ _ => mem_top⟩
  · refine ⟨⊥,isCompl_top_bot,?_⟩
    intro g _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
