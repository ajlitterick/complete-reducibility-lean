import AlgGroups.Structure.Classical.FormIdeals
import AlgGroups.Structure.Classical.LinearFlags
import AlgGroups.Structure.MatrixGroup.LinearPoints

/-! # Classical group in arbitrary coordinates -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)
local notation "L" => GLHopf k (Fin d)

variable (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k))

/-- The connected classical group, the identity component of the full
isometry group. For an alternating form this is Sp, for a quadratic
form this is SO, including in characteristic two. -/
def classical : Subgroup (W ≃ₗ[k] W) := component e (isometries D)

/-- The defining Hopf ideal of the connected group. -/
abbrev classicalIdeal := closureIdentityIdeal (points e (isometries D))

omit [IsAlgClosed k] in
lemma coord_glPoint (g : Matrix.GeneralLinearGroup (Fin d) k) (x : W) :
    coord e (GLHopf.glPoint g) x = e.symm (g.val.mulVec (e x)) := by
  change e.symm ((GLHopf.pointsEquiv k k (Fin d) ((GLHopf.pointsEquiv k k (Fin d)).symm g)).val.mulVec
    (e x)) = _
  rw [MulEquiv.apply_symm_apply]

omit [IsAlgClosed k] in
lemma mem_points_isometries (g : Pt L) :
    g ∈ points e (isometries D) ↔
      KillsIdeal k L (spIdeal k _ (pullback D e.symm).B) g ∧
      KillsIdeal k L (oIdeal k _ (pullback D e.symm).Q) g := by
  obtain ⟨g,rfl⟩ := (GLHopf.pointsEquiv k k (Fin d)).symm.surjective g
  change Preserves D (coord e (GLHopf.glPoint g)).toLinearMap ↔
    KillsIdeal k _ _ (GLHopf.glPoint g) ∧ KillsIdeal k _ _ (GLHopf.glPoint g)
  rw [«GL».kills_spIdeal_iff, «GL».kills_oIdeal_iff]
  simp only [Preserves, LinearEquiv.coe_toLinearMap, coord_glPoint, pullback_Q, pullback_B,
    e.surjective.forall, LinearEquiv.symm_apply_apply]

omit [IsAlgClosed k] in
lemma points_isometries_closed : IsZariskiClosedPoints (points e (isometries D)) := by
  intro g hg
  apply (mem_points_isometries D e g).mpr
  constructor
  · exact fun a ha => hg a ((mem_vanishingIdeal_iff _ _ _ _).mpr fun x hx =>
      ((mem_points_isometries D e x).mp hx).1 _ ha)
  · exact fun a ha => hg a ((mem_vanishingIdeal_iff _ _ _ _).mpr fun x hx =>
      ((mem_points_isometries D e x).mp hx).2 _ ha)

lemma classical_le : classical D e ≤ isometries D := by
  rintro _ ⟨g,hg,rfl⟩
  exact mem_of_mem_killSubgroup_closureIdentityIdeal (points_isometries_closed D e) hg

lemma points_classical : points e (classical D e) = V (classicalIdeal D e) := by
  ext g
  change coord e g ∈ component e (isometries D) ↔ _
  rw [mem_component, MulEquiv.symm_apply_apply]

omit [IsAlgClosed k] in
lemma act_coord (g : Pt L) (x : W) :
    «GL».act ((ev L) g) (e x) = e (coord e g x) := by
  obtain ⟨m,rfl⟩ := (GLHopf.pointsEquiv k k (Fin d)).symm.surjective g
  change «GL».act («GL».ofMatrix k m) (e x) = e (coord e (GLHopf.glPoint m) x)
  rw [«GL».act_matrix, coord_glPoint, e.apply_symm_apply]

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
