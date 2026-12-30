import Papers.OnRelativeCompleteReducibility.GL.GroundField.GroundFlags

/-! # Complete flags over an arbitrary field -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}

open Module Submodule

def AllDimensions (F : Set (Submodule k (n → k))) : Prop :=
  ∀ i : ℕ, 0 < i → i < Fintype.card n → ∃ W ∈ F, finrank k W = i

lemma IsStepFlag.dimension (h : IsStepFlag F) (hu : U ∈ F) :
    0 < finrank k U ∧ finrank k U < Fintype.card n := by
  obtain ⟨hb,ht⟩ := h.2 _ hu
  have h0 := finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
  exact ⟨by simpa using h0,by simpa using finrank_lt ht⟩

lemma AllDimensions.maximal (h : AllDimensions F) (hd : IsStepFlag D) (hle : F ⊆ D) :
    D ⊆ F := by
  intro U hu
  obtain ⟨h0,ht⟩ := hd.dimension hu
  obtain ⟨W,hw,he⟩ := h _ h0 ht
  have hwu : W = U := by
    rcases hd.1.total (hle hw) hu with a|a
    · exact eq_of_le_of_finrank_eq a he
    · exact (eq_of_le_of_finrank_eq a he.symm).symm
  exact hwu ▸ hw

/-- Insert a new step one dimension above U, without disturbing any
of the existing steps. The initial step may be zero. -/
theorem IsStepFlag.insert_succ (h : IsStepFlag F) (hu : U = ⊥ ∨ U ∈ F)
    (ht : finrank k U + 1 < Fintype.card n) :
    ∃ W, IsStepFlag (insert W F) ∧ U ≤ W ∧ finrank k W = finrank k U + 1 := by
  let B := insert (⊤ : Submodule k (n → k)) (insert ⊥ F)
  have hc : IsChain (· ≤ ·) B :=
    (h.1.insert fun _ _ _ => .inl bot_le).insert fun _ _ _ => .inr le_top
  have hu' : U ∈ B := .inr hu
  have hut : U < ⊤ := lt_top_iff_ne_top.mpr (by
    rintro rfl
    simp at ht)
  obtain ⟨W,⟨hw,huw⟩,hm⟩ := ((Submodule.chain_finite hc).subset
    (show {V ∈ B | U < V} ⊆ B from fun _ h => h.1)).exists_minimal
      ⟨⊤,Set.mem_insert _ _,hut⟩
  have hx : ∃ x ∈ W, x ∉ U := by
    by_contra! hz
    exact huw.not_ge fun _ h => hz _ h
  obtain ⟨x,hx,hxu⟩ := hx
  let Z := U ⊔ span k {x}
  have hz : finrank k Z = finrank k U + 1 := finrank_sup_span_singleton hxu
  have hzw : Z ≤ W := sup_le huw.le ((span_singleton_le_iff_mem _ _).mpr hx)
  have hz' : Z ≠ ⊥ ∧ Z ≠ ⊤ := by
    constructor
    · intro he
      rw [he] at hz
      simp at hz
    · intro he
      rw [← hz,he] at ht
      simp at ht
  refine ⟨Z,⟨h.1.insert ?_,?_⟩,le_sup_left,hz⟩
  · intro V hv _
    have hv' : V ∈ B := .inr (.inr hv)
    by_cases hvu : V ≤ U
    · exact .inr (hvu.trans le_sup_left)
    have huv : U < V := lt_of_le_not_ge ((hc.total hu' hv').resolve_right hvu) hvu
    exact .inl (hzw.trans ((hc.total hw hv').elim id (hm ⟨hv',huv⟩)))
  · rintro _ (rfl|hv)
    · exact hz'
    · exact h.2 _ hv

theorem maximal_step_iff (h : IsStepFlag F) :
    Maximal IsStepFlag F ↔ AllDimensions F := by
  refine ⟨fun hm => ?_,fun hd => ⟨h,fun _ h' => hd.maximal h'⟩⟩
  have he (i : ℕ) (hi : i < Fintype.card n) :
      ∃ U, (U = (⊥ : Submodule k (n → k)) ∨ U ∈ F) ∧ finrank k U = i := by
    induction i with
    | zero => exact ⟨⊥,.inl rfl,by simp⟩
    | succ i ih =>
      obtain ⟨U,hu,hr⟩ := ih (by omega)
      obtain ⟨W,hw,-,hs⟩ := h.insert_succ hu (by omega)
      exact ⟨W,.inr (hm.2 hw (Set.subset_insert _ _) (Set.mem_insert _ _)),by omega⟩
  intro i h0 hi
  obtain ⟨U,hu|hu,hr⟩ := he i hi
  · rw [hu] at hr
    simp at hr
    omega
  · exact ⟨U,hu,hr⟩

variable [DecidableEq n] {P : Subgroup (Pt k n)}

theorem minimal_parabolic_field (h : IsRParabolic k _ P) :
    Minimal (IsRParabolic k _) P ↔ AllDimensions (steps P) := by
  rw [← maximal_step_iff (steps_flag_field h)]
  constructor
  · intro hm
    refine ⟨steps_flag_field h,?_⟩
    intro D hd hle
    have hs := hd.stabilizer_field
    have hp : flagStab D ≤ P := by
      exact (flagStab_anti hle).trans (flagStab_steps_field h).le
    exact hs.2 ▸ steps_anti (hm.2 hs.1 hp)
  · intro hm
    refine ⟨h,?_⟩
    intro Q hq hle
    have ht := flagStab_anti (hm.2 (steps_flag_field hq) (steps_anti hle))
    rwa [flagStab_steps_field h,flagStab_steps_field hq] at ht

end AlgebraicGeometry.GroupScheme.«GL»
