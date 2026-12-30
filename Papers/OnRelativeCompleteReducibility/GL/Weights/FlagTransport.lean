import Papers.OnRelativeCompleteReducibility.GL.Flags.Family
import Papers.OnRelativeCompleteReducibility.GL.Flags.FlagTest
import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.UniversalTorus

/-! # Moving allowed and paired flags by the acting subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {k : Type u} [Field k] {n : ℕ}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n)))}
  {F D : Set (Submodule k (Fin n → k))} {g : Pt k (Fin n)}

lemma move_steps (g : Pt k (Fin n)) (c : Cocharacter k (Spec[k] (GLHopf k (Fin n)))) :
    move g '' steps (dynamicParabolic k _ c) =
      steps (dynamicParabolic k _ (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c)) := by
  rw [← conjSubgroup_dynamicParabolic]
  ext U
  obtain ⟨W,rfl⟩ := (move g).surjective U
  exact ((move g).injective.mem_set_image).trans (move_mem_steps g).symm

lemma Allowed.move_by (h : Allowed K F) (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    Allowed K (move g '' F) := by
  obtain ⟨_,⟨c,rfl⟩,rfl⟩ := h
  obtain ⟨d,hd⟩ := K.exists_conjugate_cocharacter c hg
  exact ⟨_,⟨d,rfl⟩,by rw [move_steps, hd]⟩

lemma move_back (g : Pt k (Fin n)) (F : Set (Submodule k (Fin n → k))) :
    move g⁻¹ '' (move g '' F) = F := by
  rw [Set.image_image]
  simp only [← move_mul, inv_mul_cancel, move_one, Set.image_id']

lemma allowed_move_iff (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    Allowed K (move g '' F) ↔ Allowed K F := by
  refine ⟨fun h => ?_, fun h => h.move_by hg⟩
  simpa only [move_back] using h.move_by (inv_mem hg)

/-- A single allowed cocharacter determines both flags by changing
sign. This uses the corrected notion of opposition. -/
def SignedFlags (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin n))))
    (F D : Set (Submodule k (Fin n → k))) : Prop :=
  ∃ c : Cocharacter k K.carrier, steps (dynamicParabolic k _ (K.cocharacter k c)) = F ∧
    steps (dynamicParabolic k _ (K.cocharacter k c).neg) = D

lemma SignedFlags.left (h : SignedFlags K F D) : Allowed K F := by
  obtain ⟨c,hc,-⟩ := h
  exact ⟨_,⟨c,rfl⟩,hc⟩

lemma SignedFlags.move_by (h : SignedFlags K F D) (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    SignedFlags K (move g '' F) (move g '' D) := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,hd⟩ := K.exists_conjugate_cocharacter c hg
  exact ⟨d,by rw [move_steps,hd],by rw [move_steps,hd,Cocharacter.neg_conj]⟩

lemma signedFlags_move_iff (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    SignedFlags K (move g '' F) (move g '' D) ↔ SignedFlags K F D := by
  refine ⟨fun h => ?_, fun h => h.move_by hg⟩
  simpa only [move_back] using h.move_by (inv_mem hg)

lemma SignedFlags.partner (h : SignedFlags K F D) :
    IsRelativeParabolicPartner k _ K (flagStab F) (flagStab D) := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact ⟨c,flagStab_steps ⟨_,rfl⟩,flagStab_steps ⟨_,rfl⟩⟩

lemma SignedFlags.opposite (h : SignedFlags K F D) : Opposite F D := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact opposite_neg _

end AlgebraicGeometry.GroupScheme.«GL»
