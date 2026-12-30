import Papers.OnRelativeCompleteReducibility.GL.GroundField.RationalModel
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.FullLevi

/-! # Rationality of a GL parabolic is rationality of its flag -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

namespace Model

variable {F k : Type u} [Field F] [Field k] [Algebra F k] {n : ℕ}

variable {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {P Q : Subgroup (Point F k n)} {H : Subgroup (Pt k (Fin n))}
  {c : Cocharacter k (Spec[k] (Coord F k n))}
  {D E : Set (Submodule F (Fin n → F))}

variable (k) in
/-- Stabiliser of a flag given by its steps over the ground field. -/
noncomputable def groundStab (D : Set (Submodule F (Fin n → F))) : Subgroup (Point F k n) :=
  (flagStab (extendSpace k '' D)).comap (points F k n)

lemma geometric_groundStab : geometric (groundStab k D) = flagStab (extendSpace k '' D) :=
  Subgroup.map_comap_eq_self_of_surjective (bijective F k n).2 _

lemma flag_groundStab (hd : IsStepFlag D) :
    flag (groundStab k D) = (extendSpace k '' D) := by
  rw [flag,geometric_groundStab, ((extendSpace_flag_iff k).mpr hd).stabilizer_field.2]

lemma eq_groundStab (hp : IsRParabolic k (Coord F k n) P) (he : flag P = (extendSpace k '' D)) :
    P = groundStab k D := by
  have hg : geometric P = geometric (groundStab k D) := by
    rw [geometric_groundStab,← he,flag,flagStab_steps_field (parabolic hp)]
  exact le_antisymm (geometric_le.mp hg.le) (geometric_le.mp hg.ge)

lemma groundStab_ext (d : Cocharacter F (Spec[F] (GLHopf F (Fin n)))) :
    groundStab k (steps (dynamicParabolic F _ d)) = dynamicParabolic k (Coord F k n) (cocharExt k d) :=
  (eq_groundStab (P := dynamicParabolic k (Coord F k n) (cocharExt k d)) ⟨_,rfl⟩ (flag_extension (k := k) d)).symm

lemma groundStab_parabolic (hd : IsStepFlag D) :
    IsRParabolic k (Coord F k n) (groundStab k D) := by
  obtain ⟨d,rfl⟩ := hd.realize
  exact ⟨_,groundStab_ext d⟩

lemma stable_groundStab : Stable H (extendSpace k '' D) ↔ (H.comap (points F k n)) ≤ groundStab k D := by
  rw [stable_iff,groundStab, Subgroup.comap_le_comap_of_surjective (bijective F k n).2]

variable [IsAlgClosed k]

lemma defined_groundStab (hd : IsStepFlag D) :
    IsDefinedOver F (groundStab k D) := by
  have := domain F k n
  obtain ⟨d,rfl⟩ := hd.realize
  rw [groundStab_ext]
  exact isDefinedOver_dynamicParabolic_cocharExt k d

/-- Definition via the extended vanishing ideal agrees with being
the stabiliser of an F-flag. This also works for imperfect F. -/
theorem defined_iff (hp : IsRParabolic k (Coord F k n) P) :
    IsDefinedOver F P ↔ ∃ D : Set (Submodule F (Fin n → F)), flag P = extendSpace k '' D := by
  have := domain F k n
  constructor
  · intro hd
    let G := ClosedSubgroupScheme.top (Spec[k] (Coord F k n))
    have hg : IsDefinedOver F (G.pointsSubgroup (baseSpec k)) := by
      rw [ClosedSubgroupScheme.top_pointsSubgroup]
      exact definedOver_top
    obtain ⟨c,⟨⟨d,rfl⟩,-⟩,rfl⟩ := (isRationalParabolic_iff (reductive F k n) hg).mpr
      ⟨isRelativeRParabolic_top_iff.mpr hp,hd⟩
    exact ⟨_,flag_extension (k := k) d⟩
  · rintro ⟨D,he⟩
    have hf : IsStepFlag (flag P) := steps_flag_field (parabolic hp)
    rw [he] at hf
    rw [eq_groundStab hp he]
    exact defined_groundStab ((extendSpace_flag_iff k).mp hf)

theorem existsUnique_groundStab (hp : IsRParabolic k (Coord F k n) P) (hd : IsDefinedOver F P) :
    ∃! D, IsStepFlag D ∧ P = groundStab k D := by
  obtain ⟨D,he⟩ := (defined_iff hp).mp hd
  have hf : IsStepFlag (flag P) := steps_flag_field (parabolic hp)
  rw [he] at hf
  refine ⟨D,⟨(extendSpace_flag_iff k).mp hf,eq_groundStab hp he⟩,?_⟩
  rintro E ⟨hE,h⟩
  apply Set.image_injective.mpr (extendSpace_injective k)
  rw [← he,h,flag_groundStab hE]

end Model

end AlgebraicGeometry.GroupScheme.«GL»
