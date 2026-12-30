import Papers.OnRelativeCompleteReducibility.G2.GroundField.RationalFlags

/-! # Rational representatives in the split form stabiliser -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

open AlgebraicGeometry.GroupScheme.«GL».Model

variable {F : Type u} [Field F] [Algebra F k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H : Subgroup (Pt k (Fin 7))}
  {U W : Space F} {D E : Set (Space F)}

lemma FormStabilizer.extended_mem (h : FormStabilizer K) (g : Pt F (Fin 7)) :
    extendPoint k g ∈ K.pointsSubgroup (baseSpec k) ↔ Preserves (act g) :=
  (h _).trans (preserves_extend_iff (act_extendPoint k g))

lemma FormStabilizer.realized_send_iff (h : FormStabilizer K)
    {u : Transform F} (hu : Preserves u) :
    Realized K (send u '' D) ↔ Realized K D := by
  obtain ⟨g,rfl⟩ := (act (k := F) (n := Fin 7)).surjective u
  have hg := (h.extended_mem g).mpr hu
  change Realized K (move g '' D) ↔ _
  refine ⟨fun hr => ?_,fun hr => hr.move_by hg⟩
  have hi : extendPoint k g⁻¹ ∈ K.pointsSubgroup (baseSpec k) := by rw [map_inv]; exact inv_mem hg
  simpa only [move_back] using hr.move_by hi

variable [IsAlgClosed k]

lemma FormStabilizer.realized_standard (h : FormStabilizer K) {s t : ℤ}
    (he : steps (dynamicParabolic F _ (cocharOfWeights F (weights s t))) = D) :
    Realized K D := by
  refine ⟨_,he,?_⟩
  rw [extendChar_weights]
  exact (K.exists_cocharacter_iff_hom_mem _).mp (h.cochar s t)

/-- Normalisation takes place over F itself. Only the assertion that
the standard cocharacter lands in K is checked geometrically. -/
theorem FormStabilizer.realized_iff (h : FormStabilizer K) : Realized K D ↔ IsSplitFlag D := by
  refine ⟨fun hr => h.tested_iff.mp hr.tested,?_⟩
  rintro (rfl|(⟨U,hu,rfl⟩|⟨U,hu,rfl⟩)|⟨U,W,hu,hw,hle,rfl⟩)
  · apply h.realized_standard (s := 0) (t := 0)
    ext U
    rw [dominant_steps (by decide) (by decide)]
    simp
  · obtain ⟨u,hp,he⟩ := singular_line hu.1 hu.2
    rw [← h.realized_send_iff hp,hp.send_lineFlag,he]
    exact h.realized_standard line_steps
  · obtain ⟨u,hp,he⟩ := singular_plane hu.1 hu.2
    rw [← h.realized_send_iff hp,hp.send_planeFlag,he]
    exact h.realized_standard plane_steps
  · obtain ⟨u,hp,h1,h2⟩ := incident_normal_form hu hw hle
    rw [← h.realized_send_iff hp,Set.image_union,hp.send_lineFlag,hp.send_planeFlag,h1,h2]
    exact h.realized_standard chamber_steps

variable (F) in
theorem FormStabilizer.representatives (h : FormStabilizer K) :
    HasRationalRepresentatives F (acting F K) :=
  representatives_iff.mpr fun _ hd => h.realized_iff.mpr (h.tested_iff.mp hd)

end SplitG2
