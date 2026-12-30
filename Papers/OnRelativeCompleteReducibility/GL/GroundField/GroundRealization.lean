import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundTest
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.RepresentationTest

/-! # Realising a flag over F inside the acting subgroup -/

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

/-- Some cocharacter over F yields the flag and its base change lies in K. -/
def Realized (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (D : Set (Submodule F (Fin n → F))) : Prop :=
  ∃ d : Cocharacter F (Spec[F] (GLHopf F (Fin n))), steps (dynamicParabolic F _ d) = D ∧
    (extendChar k d).hom ∈ K.pointsSubgroup (Gm k)

lemma Realized.rational (h : Realized K D) : IsRationalParabolic F (acting F K) (groundStab k D) := by
  obtain ⟨d,rfl,hd⟩ := h
  exact ⟨cocharExt k d,⟨⟨d,rfl⟩,(K.preimage_cocharacter_iff (fromScalar F k (Fin n)) _).mpr hd⟩, groundStab_ext d⟩

lemma Realized.tested (h : Realized K D) : Tested K D := by
  obtain ⟨d,rfl,hd⟩ := h
  obtain ⟨a,ha⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr hd
  exact ⟨_,⟨a,rfl⟩,by rw [ha,steps_extendChar]⟩

lemma realized_iff (hd : IsStepFlag D) :
    Realized K D ↔ IsRationalParabolic F (acting F K) (groundStab k D) := by
  refine ⟨Realized.rational,?_⟩
  rintro ⟨_,⟨⟨d,rfl⟩,hm⟩,he⟩
  refine ⟨d,?_,(K.preimage_cocharacter_iff (fromScalar F k (Fin n)) _).mp hm⟩
  apply (extendSpace_injective k).image_injective
  rw [← flag_extension (k := k),← he, flag_groundStab hd]

/-- Conjugate the witness in the ground field, requiring only that
the extension of the conjugating point belongs to K. -/
lemma Realized.move_by (h : Realized K D) {g : Pt F (Fin n)}
    (hg : extendPoint k g ∈ K.pointsSubgroup (baseSpec k)) :
    Realized K (move g '' D) := by
  obtain ⟨d,rfl,hd⟩ := h
  refine ⟨Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ g) d,steps_conj_point g d,?_⟩
  rw [extendChar_conj]
  obtain ⟨a,ha⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr hd
  rw [← ha]
  exact (K.exists_cocharacter_iff_hom_mem _).mp (K.exists_conjugate_cocharacter a hg)

variable [IsAlgClosed k]

/-- A flag-by-flag alternative to proving descent of all of K. -/
theorem representatives_iff :
    HasRationalRepresentatives F (acting F K) ↔
      ∀ D : Set (Submodule F (Fin n → F)), Tested K D → Realized K D := by
  refine ⟨fun h D hd => (realized_iff hd.step).mpr (h _ hd.defined),fun h P hp => ?_⟩
  obtain ⟨D,hd,rfl⟩ := defined_relative_iff.mp hp
  exact (h _ hd).rational

theorem realize_of_defined (hf : IsDefinedOver F ((acting F K).pointsSubgroup (baseSpec k)))
    (hd : Tested K D) : Realized K D := by
  have := domain F k n
  exact representatives_iff.mp (hasRationalRepresentatives_of_defined (reductive F k n) hf) D hd

end Model

end AlgebraicGeometry.GroupScheme.«GL»
