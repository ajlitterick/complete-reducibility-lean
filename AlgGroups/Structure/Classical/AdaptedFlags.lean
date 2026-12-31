import AlgGroups.LinearAlgebra.Flags.AdaptedFlag
import AlgGroups.Structure.Classical.LinearFlags

/-! # Partial flags, including the empty flag, in arbitrary coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
variable {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

open Module

def IsStepFlag (F : Set (Submodule k (n → k))) : Prop :=
  IsChain (· ≤ ·) F ∧ ∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤

omit [Fintype n] [DecidableEq n] in
lemma IsStepFlag.subflag (h : IsStepFlag F) (hd : D ⊆ F) : IsStepFlag D :=
  ⟨h.1.mono hd, fun _ hw => h.2 _ (hd hw)⟩

omit [Fintype n] in
lemma single_mem_level_iff (w : n → ℤ) (m : ℤ) (i : n) :
    Pi.single i (1 : k) ∈ levelGE k w m ↔ m ≤ w i := by
  rw [mem_levelGE]
  constructor
  · intro h
    exact le_of_not_gt fun hl => (one_ne_zero (α := k)) (by simpa using h i hl)
  · intro h j hj
    exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; omega) _

lemma level_le_iff (w : n → ℤ) (m : ℤ) :
    levelGE k w m ≤ W ↔ ∀ i, m ≤ w i → Pi.single i (1 : k) ∈ W := by
  refine ⟨fun h i hi => h ((single_mem_level_iff w m i).mpr hi), ?_⟩
  intro h v hv
  have he : ∑ i, v i • Pi.single i (1 : k) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  apply W.sum_mem
  intro i _
  rcases le_or_gt m (w i) with hi|hi
  · exact W.smul_mem _ (h i hi)
  · rw [mem_levelGE.mp hv i hi, zero_smul]
    exact W.zero_mem

lemma move_level_le_iff (g : Pt k n) (w : n → ℤ) (m : ℤ) :
    move g (levelGE k w m) ≤ W ↔ ∀ i, m ≤ w i → act g (Pi.single i (1 : k)) ∈ W := by
  rw [move, Submodule.orderIsoMapComap_apply, Submodule.map_le_iff_le_comap, level_le_iff]
  rfl

omit [Fintype n] [DecidableEq n] in
lemma IsStepFlag.endpoints (h : IsStepFlag F) :
    IsChain (· ≤ ·) (insert (⊤ : Submodule k (n → k)) (insert ⊥ F)) :=
  (h.1.insert fun _ _ _ => .inl bot_le).insert fun _ _ _ => .inr le_top

lemma basis_point (b : Basis n k (n → k)) :
    ∃ g : Pt k n, ∀ i, act g (Pi.single i 1) = b i := by
  let a := Pi.basisFun k n
  obtain ⟨g,hg⟩ := act.surjective (a.equiv b (Equiv.refl _))
  refine ⟨g,fun i => ?_⟩
  rw [hg, ← Pi.basisFun_apply]
  exact a.equiv_apply i b (Equiv.refl _)

/-- The weight of a basis vector is minus the dimension of the first step
containing it, after adjoining both endpoints. -/
lemma IsStepFlag.weights_of_basis (h : IsStepFlag F) (b : Basis n k (n → k))
    (g : Pt k n) (he : ∀ i, act g (Pi.single i 1) = b i)
    (hb : ∀ W ∈ insert (⊤ : Submodule k (n → k)) (insert ⊥ F),
      W ≤ Submodule.span k (Set.range b ∩ (W : Set (n → k)))) :
    ∃ w : n → ℤ, ∀ W, W ∈ F ↔
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = move g (levelGE k w m) := by
  classical
  let B := insert (⊤ : Submodule k (n → k)) (insert ⊥ F)
  have hc : IsChain (· ≤ ·) B := h.endpoints
  have hf := Submodule.chain_finite hc
  have first (i : n) : ∃ M ∈ B, b i ∈ M ∧ ∀ W ∈ B, b i ∈ W → M ≤ W := by
    obtain ⟨M, ⟨hm, hi⟩, hmin⟩ := (hf.subset
      (show {W ∈ B | b i ∈ W} ⊆ B from fun _ hw => hw.1)).exists_minimal
        ⟨⊤, Set.mem_insert _ _, Submodule.mem_top⟩
    exact ⟨M, hm, hi, fun W hw hiw => (hc.total hm hw).elim id (hmin ⟨hw, hiw⟩)⟩
  choose M hm hi hmin using first
  let w (i : n) : ℤ := -(finrank k (M i) : ℤ)
  have eq (W) (hw : W ∈ B) (m : ℤ) (hl : m ≤ -(finrank k W : ℤ))
      (hu : ∀ i, m ≤ w i → M i ≤ W) : W = move g (levelGE k w m) := by
    apply le_antisymm
    · refine (hb W hw).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨⟨i, rfl⟩, hiw⟩
      rw [← he]
      apply Submodule.mem_map_of_mem
      apply (single_mem_level_iff w m i).mpr
      have := Submodule.finrank_mono (hmin i W hw hiw)
      unfold w
      omega
    · rw [move_level_le_iff]
      intro i hwi
      rw [he]
      exact hu i hwi (hi i)
  refine ⟨w, fun W => ?_⟩
  constructor
  · intro hw
    have hw' : W ∈ B := .inr (.inr hw)
    refine ⟨(h.2 W hw).1, (h.2 W hw).2, _, eq W hw' _ le_rfl ?_⟩
    intro i hle
    rcases hc.total (hm i) hw' with hmw|hwm
    · exact hmw
    · have heq := Submodule.eq_of_le_of_finrank_le hwm (by unfold w at hle; omega)
      exact heq.ge
  · rintro ⟨hn, ht, m, rfl⟩
    have hx : ∃ i, m ≤ w i := by
      by_contra! hy
      exact hn (le_bot_iff.mp ((move_level_le_iff g w m).mpr fun i hi' =>
        ((hy i).not_ge hi').elim))
    obtain ⟨i, hmi⟩ := hx
    obtain ⟨U, ⟨hu, hl⟩, hmax⟩ := (hf.subset
      (show {W ∈ B | m ≤ -(finrank k W : ℤ)} ⊆ B from fun _ hw => hw.1)).exists_maximal
        ⟨M i, hm i, hmi⟩
    have heq := eq U hu m hl fun j hj =>
      (hc.total (hm j) hu).elim id (hmax ⟨hm j, hj⟩)
    rw [heq] at hu
    exact (hu.resolve_left ht).resolve_left hn

lemma IsStepFlag.coordinates (h : IsStepFlag F) :
    ∃ (g : Pt k n) (w : n → ℤ), ∀ W, W ∈ F ↔
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = move g (levelGE k w m) := by
  obtain ⟨b,hb⟩ := Submodule.exists_adapted_basis (Pi.basisFun k n) h.endpoints
  obtain ⟨g,he⟩ := basis_point b
  exact ⟨g,h.weights_of_basis b g he hb⟩

lemma steps_of_coordinates (g : WithConv (GLHopf k n →ₐ[k] k)) (w : n → ℤ)
    (he : ∀ W, W ∈ F ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = move (Spec.mapMulEquiv g) (levelGE k w m)) :
    steps (dynamicParabolic k _ (cocharConj g (cocharOfWeights k w))) = F := by
  rw [← parabolic_conj]
  ext W
  let e := move (Spec.mapMulEquiv g)
  obtain ⟨U, rfl⟩ := e.surjective W
  unfold e
  rw [move_mem_steps, steps_weights, he]
  have hb : e U = ⊥ ↔ U = ⊥ := by rw [← e.map_bot, e.injective.eq_iff, e.map_bot]
  have ht : e U = ⊤ ↔ U = ⊤ := by rw [← e.map_top, e.injective.eq_iff, e.map_top]
  change _ ↔ e U ≠ ⊥ ∧ e U ≠ ⊤ ∧ ∃ m, e U = e (levelGE k w m)
  simp only [ne_eq, hb, ht, e.injective.eq_iff]

lemma IsStepFlag.realize (h : IsStepFlag F) :
    ∃ c : Cocharacter k (Spec[k] (GLHopf k n)), steps (dynamicParabolic k _ c) = F := by
  obtain ⟨x, w, he⟩ := h.coordinates
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective x
  exact ⟨_,steps_of_coordinates g w he⟩

omit [Fintype n] [DecidableEq n] in
lemma level_anti (w : n → ℤ) : Antitone (levelGE k w) :=
  fun _ _ h _ hv i hi => hv i (lt_of_lt_of_le hi h)

lemma flag_weights (w : n → ℤ) :
    IsStepFlag (steps (dynamicParabolic k _ (cocharOfWeights k w))) := by
  refine ⟨?_, fun _ hw => ⟨hw.1, hw.2.1⟩⟩
  intro U hu W hw _
  obtain ⟨-, -, m, rfl⟩ := (steps_weights _).mp hu
  obtain ⟨-, -, l, rfl⟩ := (steps_weights _).mp hw
  exact (le_total l m).imp (fun h => level_anti w h) (fun h => level_anti w h)

variable {R : Subgroup (Pt k n)}
  {E : Set (Submodule k (n → k))}

lemma isStepFlag_steps (h : IsRParabolic k _ R) : IsStepFlag (steps R) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨g, w, he⟩ := diagonalize c
  let x := Spec.mapMulEquiv g
  refine ⟨?_, fun _ hw => ⟨hw.1, hw.2.1⟩⟩
  intro U hu W hw _
  have ht := (move_mem_steps x).mpr hu
  have hs := (move_mem_steps x).mpr hw
  unfold x at ht hs
  rw [parabolic_conj, he] at ht hs
  exact ((flag_weights w).1.total ht hs).imp (move x).le_iff_le.mp (move x).le_iff_le.mp

lemma isStepFlag_iff : IsStepFlag E ↔ ∃ P : Subgroup (Pt k n),
    IsRParabolic k _ P ∧ steps P = E := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.realize
    exact ⟨_, ⟨c, rfl⟩, hc⟩
  · rintro ⟨_, h, rfl⟩
    exact isStepFlag_steps h

lemma IsStepFlag.stabilizer (h : IsStepFlag E) :
    IsRParabolic k _ (flagStab E) ∧ steps (flagStab E) = E := by
  obtain ⟨P, hp, rfl⟩ := isStepFlag_iff.mp h
  rw [flagStab_steps hp]
  exact ⟨hp, rfl⟩

/-- The upper interval of P consists of exactly the stabilisers of
the subflags, with order reversed. -/
theorem subflags (h : IsRParabolic k _ R) :
    E ⊆ steps R ↔ ∃ Q : Subgroup (Pt k n), IsRParabolic k _ Q ∧ R ≤ Q ∧ steps Q = E := by
  constructor
  · intro he
    obtain ⟨hq, hq'⟩ := ((isStepFlag_steps h).subflag he).stabilizer
    exact ⟨_, hq, (steps_subset_iff hq).mp (hq'.le.trans he), hq'⟩
  · rintro ⟨Q, -, hle, rfl⟩
    exact steps_anti hle

section
variable {d : ℕ} {P : Subgroup (Pt k (Fin d))}

lemma flagStab_empty : flagStab (∅ : Set (Submodule k (Fin d → k))) = ⊤ :=
  top_unique fun _ _ _ hw => hw.elim

lemma steps_top : steps (⊤ : Subgroup (Pt k (Fin d))) = ∅ := by
  have h : IsStepFlag (∅ : Set (Submodule k (Fin d → k))) := ⟨by simp, by simp⟩
  simpa only [flagStab_empty] using h.stabilizer.2

lemma steps_nonempty (hp : IsRParabolic k _ P) : (steps P).Nonempty ↔ P ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, ← steps_top, ne_eq, ne_eq,
    steps_eq_iff hp (by apply top_isRParabolic)]

end

end AlgebraicGeometry.GroupScheme.«GL»
