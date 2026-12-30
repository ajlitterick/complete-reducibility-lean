import Papers.OnRelativeCompleteReducibility.G2.Flags.Signed

/-! # All split flags, including chambers and the empty flag -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

def IsLine (U : Space k) : Prop := Singular U ∧ Module.finrank k U = 1
def IsPlane (U : Space k) : Prop := Singular U ∧ Module.finrank k U = 2

def Wall (F : Set (Space k)) : Prop :=
  (∃ U, IsLine U ∧ F = lineFlag U) ∨ (∃ W, IsPlane W ∧ F = planeFlag W)

def Chamber (F : Set (Space k)) : Prop :=
  ∃ U W, IsLine U ∧ IsPlane W ∧ U ≤ W ∧ F = lineFlag U ∪ planeFlag W

def IsSplitFlag (F : Set (Space k)) : Prop := F = ∅ ∨ Wall F ∨ Chamber F

lemma first_line : IsLine (front k 1) := ⟨front_singular_one,dim_front (by decide)⟩
lemma first_plane : IsPlane (front k 2) := ⟨front_singular_two,dim_front (by decide)⟩

lemma IsLine.send_by (hu : IsLine U) {u : Transform k} (hp : Preserves u) :
    IsLine (send u U) := ⟨hp.send_singular hu.1,(finrank_send _ _).trans hu.2⟩

lemma IsPlane.send_by (hu : IsPlane U) {u : Transform k} (hp : Preserves u) :
    IsPlane (send u U) := ⟨hp.send_singular hu.1,(finrank_send _ _).trans hu.2⟩

lemma IsSplitFlag.send_by (hf : IsSplitFlag F) {u : Transform k} (hp : Preserves u) :
    IsSplitFlag (send u '' F) := by
  rcases hf with rfl | (⟨U,hu,rfl⟩ | ⟨W,hw,rfl⟩) | ⟨U,W,hu,hw,hle,rfl⟩
  · exact .inl (Set.image_empty _)
  · exact .inr (.inl (.inl ⟨_,hu.send_by hp,hp.send_lineFlag U⟩))
  · exact .inr (.inl (.inr ⟨_,hw.send_by hp,hp.send_planeFlag W⟩))
  · exact .inr (.inr ⟨_,_,hu.send_by hp,hw.send_by hp,(send u).monotone hle,
      by rw [Set.image_union, hp.send_lineFlag, hp.send_planeFlag]⟩)

lemma splitFlag_dominant {s t : ℤ} (hs : 0 ≤ s-t) (ht : s-t ≤ t) :
    IsSplitFlag (steps (dynamicParabolic k _ (cocharOfWeights k (weights s t)))) := by
  by_cases ha : t < s <;> by_cases hb : s-t < t
  · exact .inr (.inr ⟨_,_,first_line,first_plane,Submodule.coordinatePrefix_mono (by decide),
      Set.ext fun _ => by simp only [dominant_steps hs ht, ha, hb, true_and, Set.mem_union]⟩)
  · exact .inr (.inl (.inl ⟨_,first_line, Set.ext fun _ => by simp [dominant_steps hs ht, ha, hb]⟩))
  · exact .inr (.inl (.inr ⟨_,first_plane, Set.ext fun _ => by simp [dominant_steps hs ht, ha, hb]⟩))
  · exact .inl (Set.ext fun _ => by simp [dominant_steps hs ht, ha, hb])

lemma incident_normal_form (hu : IsLine U) (hw : IsPlane W) (hle : U ≤ W) :
    ∃ u : Transform k, Preserves u ∧ send u U = front k 1 ∧ send u W = front k 2 := by
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim hu.2
  obtain ⟨g,hg,he,a,ha,hx'⟩ := singular_plane_at hw.1 hw.2 (hle hx) hn
  exact ⟨g,hg,front_one_eq ((finrank_send _ _).trans hu.2) (axis_mem_send hx ha hx'),he⟩

variable [IsAlgClosed k]

theorem FormStabilizer.splitFlag (h : FormStabilizer K) (hf : Allowed K F) :
    IsSplitFlag F := by
  obtain ⟨_,⟨c,rfl⟩,rfl⟩ := hf
  obtain ⟨g,hg,s,t,hs,ht,he⟩ := h.dominant c
  have hz : IsSplitFlag (move g '' steps (dynamicParabolic k _ (K.cocharacter k c))) := by
    rw [move_steps, he]
    exact splitFlag_dominant hs ht
  have ha := hz.send_by ((h _).mp (inv_mem hg))
  rw [← move_back g (steps (dynamicParabolic k _ (K.cocharacter k c)))]
  exact ha

theorem FormStabilizer.allow_wall (h : FormStabilizer K) (hf : Wall F) :
    Allowed K F := by
  rcases hf with ⟨U,hu,rfl⟩ | ⟨W,hw,rfl⟩
  · obtain ⟨u,hp,he⟩ := singular_line hu.1 hu.2
    rw [← h.send_iff hp,hp.send_lineFlag,he]
    exact (h.signed_standard line_steps).left
  · obtain ⟨u,hp,he⟩ := singular_plane hw.1 hw.2
    rw [← h.send_iff hp,hp.send_planeFlag,he]
    exact (h.signed_standard plane_steps).left

theorem FormStabilizer.allow_chamber (h : FormStabilizer K) (hf : Chamber F) :
    Allowed K F := by
  obtain ⟨U,W,hu,hw,hle,rfl⟩ := hf
  obtain ⟨u,hp,h1,h2⟩ := incident_normal_form hu hw hle
  rw [← h.send_iff hp,Set.image_union,hp.send_lineFlag,hp.send_planeFlag,h1,h2]
  exact (h.signed_standard chamber_steps).left

theorem FormStabilizer.allowed_iff (h : FormStabilizer K) :
    Allowed K F ↔ IsSplitFlag F := by
  refine ⟨h.splitFlag, ?_⟩
  rintro (rfl|hw|hc)
  · exact ⟨⊤,top_isRelativeRParabolic,steps_top⟩
  · exact h.allow_wall hw
  · exact h.allow_chamber hc

end SplitG2
