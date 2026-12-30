import Papers.OnRelativeCompleteReducibility.GL.GroundField.DefinedFlags
import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Family

/-! # Relative parabolics in the split model -/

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

lemma geometric_injective :
    Function.Injective (geometric (F := F) (k := k) (n := n)) :=
  fun _ _ h => le_antisymm (geometric_le.mp h.le) (geometric_le.mp h.ge)

lemma push_acting (d : Cocharacter k (acting F K).carrier) :
    ∃ a : Cocharacter k K.carrier,
      cocharPush (fromScalar F k (Fin n)) ((acting F K).cocharacter k d) = K.cocharacter k a := by
  have hd := ((acting F K).exists_cocharacter_iff_hom_mem _).mp ⟨d,rfl⟩
  obtain ⟨a,ha⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr
    ((K.preimage_cocharacter_iff (fromScalar F k (Fin n)) _).mp hd)
  exact ⟨a,ha.symm⟩

variable (F) in
lemma lift_acting (a : Cocharacter k K.carrier) :
    ∃ d : Cocharacter k (acting F K).carrier,
      cocharPush (fromScalar F k (Fin n)) ((acting F K).cocharacter k d) = K.cocharacter k a := by
  obtain ⟨c,hc⟩ := (AffineChange.cochar_bijective (scalarEquiv F k (Fin n))).2 (K.cocharacter k a)
  change cocharPush (fromScalar F k (Fin n)) c = _ at hc
  have hm : c.hom ∈ (acting F K).pointsSubgroup (Gm k) :=
    (K.preimage_cocharacter_iff (fromScalar F k (Fin n)) c).mpr
      ((K.exists_cocharacter_iff_hom_mem _).mp ⟨a,hc.symm⟩)
  obtain ⟨d,rfl⟩ := ((acting F K).exists_cocharacter_iff_hom_mem _).mpr hm
  exact ⟨d,hc⟩

lemma relative_iff :
    IsRelativeRParabolic k (Coord F k n) (acting F K) P ↔ IsRelativeRParabolic k _ K (geometric P) := by
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨a,ha⟩ := push_acting d
    exact ⟨a,by rw [geometric_parabolic,ha]⟩
  · rintro ⟨a,he⟩
    obtain ⟨d,hd⟩ := lift_acting F a
    exact ⟨d,geometric_injective (by rw [geometric_parabolic,hd, he])⟩

lemma partner_iff :
    IsRelativeParabolicPartner k (Coord F k n) (acting F K) P Q ↔
      IsRelativeParabolicPartner k _ K (geometric P) (geometric Q) := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    obtain ⟨a,ha⟩ := push_acting d
    exact ⟨a,by rw [geometric_parabolic,ha],by rw [geometric_parabolic,cocharPush_neg,ha]⟩
  · rintro ⟨a,hp,hq⟩
    obtain ⟨d,hd⟩ := lift_acting F a
    exact ⟨d,geometric_injective (by rw [geometric_parabolic,hd,hp]),
      geometric_injective (by rw [geometric_parabolic,cocharPush_neg,hd,hq])⟩

/-- A flag over F is tested if its extension is geometrically allowed. -/
def Tested (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (D : Set (Submodule F (Fin n → F))) : Prop := Allowed K (extendSpace k '' D)

lemma Tested.step (h : Tested K D) : IsStepFlag D := by
  obtain ⟨P,hp,he⟩ := h
  rw [← extendSpace_flag_iff k, ← he]
  exact steps_flag_field hp.isRParabolic

variable [IsAlgClosed k]

lemma Tested.defined (h : Tested K D) :
    IsDefinedParabolic F (acting F K) (groundStab k D) := by
  refine ⟨relative_iff.mpr ?_, defined_groundStab h.step⟩
  rw [geometric_groundStab]
  exact Allowed.stab h

omit [IsAlgClosed k] in
lemma tested_of_eq (hp : IsRelativeRParabolic k (Coord F k n) (acting F K) P)
    (he : flag P = (extendSpace k '' D)) : Tested K D :=
  ⟨_,relative_iff.mp hp,he⟩

theorem defined_relative_iff :
    IsDefinedParabolic F (acting F K) P ↔ ∃ D, Tested K D ∧ P = groundStab k D := by
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨D,he⟩ := (defined_iff hp.isRParabolic).mp hd
    exact ⟨D,tested_of_eq hp he,eq_groundStab hp.isRParabolic he⟩
  · rintro ⟨D,hd,rfl⟩
    exact hd.defined

end Model

end AlgebraicGeometry.GroupScheme.«GL»
