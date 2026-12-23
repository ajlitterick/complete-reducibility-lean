/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DynkinFamilies

/-!
# The classification of indecomposable Cartan matrices of finite type

The Dynkin diagram of an indecomposable Cartan matrix of finite type is a tree without the forbidden subdiagrams, hence one of the standard ones. The
statement with uniqueness is `Matrix.IsFiniteCartan.existsUnique_canonical_type` in `AlgGroups.RootData.DynkinClassification`.
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Graph-theoretic structure of indecomposable finite-type Cartan matrices -/

section GraphStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

/-- **Master forbidden-subdiagram criterion**: a finite-type Cartan matrix admits no nonzero
non-negative vector `v` with `(M *ᵥ v) i ≤ 0` on the support of `v`. -/
lemma _root_.Matrix.IsFiniteCartan.not_exists_nonneg_mulVec_nonpos (hM : M.IsFiniteCartan)
    (v : ι → ℤ) (hv0 : v ≠ 0) (hv_nn : ∀ i, 0 ≤ v i) (hMv : ∀ i, v i ≠ 0 → (M *ᵥ v) i ≤ 0) :
    False :=
  hv0 (hM.eq_zero_iff_forall.mpr fun i => by
    by_cases h : v i = 0
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (hv_nn i) (hMv i h))

/-- For a non-negative vector `v` and any subset `T` containing `k`, `(M *ᵥ v) k` is bounded above
by the partial sum over `T` (all terms outside `T` have `x ≠ k`, hence `M k x ≤ 0`). -/
lemma _root_.Matrix.IsFiniteCartan.mulVec_le_sum (hM : M.IsFiniteCartan) {v : ι → ℤ}
    (hv_nn : ∀ x, 0 ≤ v x) (k : ι) (T : Finset ι) (hk : k ∈ T) :
    (M *ᵥ v) k ≤ ∑ x ∈ T, M k x * v x :=
  Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ T) fun x _ hxT =>
    mul_nonpos_of_nonpos_of_nonneg (hM.offDiag_nonpos k x fun h => hxT (h ▸ hk)) (hv_nn x)

/-- For any two distinct vertices `i ≠ j` of a finite-type Cartan matrix, `M i j * M j i ≤ 3`. -/
lemma _root_.Matrix.IsFiniteCartan.mul_comm_le_three (hM : M.IsFiniteCartan) {i j : ι}
    (hij : i ≠ j) : M i j * M j i ≤ 3 := by
  have := hM.sum_mul_lt_four_of_notMem (i := i) (s := {j}) (by simpa using hij)
  simp only [Finset.sum_singleton] at this
  omega

/-- **Star inequality**: at every vertex `c`, the sum of edge weights `M c u * M u c` over all
other vertices `u ≠ c` is at most `3`. -/
lemma _root_.Matrix.IsFiniteCartan.sum_edgeWeight_le_three (hM : M.IsFiniteCartan) (c : ι) :
    ∑ u ∈ Finset.univ.erase c, M c u * M u c ≤ 3 := by
  have := hM.sum_mul_lt_four_of_notMem (i := c) (s := Finset.univ.erase c) (by simp)
  omega

/-- Adjacency relation of the Dynkin graph of `M`: distinct vertices with nonzero entry. -/
def cartanAdj (M : Matrix ι ι ℤ) (i j : ι) : Prop := i ≠ j ∧ M i j ≠ 0

lemma cartanAdj_symm (hM : M.IsFiniteCartan) {i j : ι} :
    cartanAdj M i j ↔ cartanAdj M j i :=
  and_congr ne_comm (not_iff_not.mpr (hM.zero_comm i j))

omit [Fintype ι] [DecidableEq ι] in
lemma cartanAdj_irrefl {i : ι} : ¬ cartanAdj M i i := fun h => h.1 rfl

lemma cartanAdj_entry_le_neg_one (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    M i j ≤ -1 := by
  have hle := hM.offDiag_nonpos i j h.1
  have hne := h.2
  omega

lemma cartanAdj_weight_pos (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    1 ≤ M i j * M j i := by
  have h1 := cartanAdj_entry_le_neg_one hM h
  have h2 := cartanAdj_entry_le_neg_one hM ((cartanAdj_symm hM).mp h)
  nlinarith

/-- Indecomposability of `M` means connectedness of `cartanAdj M`. -/
lemma reflTransGen_cartanAdj_of_isIndecomposable (hI : M.IsIndecomposable) (i j : ι) :
    ReflTransGen (cartanAdj M) i j := by
  have h := (isIndecomposable_iff_reflTransGen M).mp hI i j
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · subst heq; exact ih
    · exact ih.tail ⟨heq, hbc⟩

/-- Neighborhood finset of a vertex `c` in the Dynkin graph. -/
def cartanNhd (M : Matrix ι ι ℤ) (c : ι) : Finset ι :=
  Finset.univ.filter fun u => u ≠ c ∧ M c u ≠ 0

lemma mem_cartanNhd_iff {c u : ι} : u ∈ cartanNhd M c ↔ cartanAdj M c u := by
  simp [cartanNhd, cartanAdj, ne_comm]

lemma card_cartanNhd_le_sum_weight (hM : M.IsFiniteCartan) (c : ι) :
    (cartanNhd M c).card ≤ ∑ u ∈ Finset.univ.erase c, M c u * M u c := by
  have hsub : cartanNhd M c ⊆ Finset.univ.erase c := fun u hu =>
    Finset.mem_erase.mpr ⟨((mem_cartanNhd_iff.mp hu).1).symm, Finset.mem_univ u⟩
  calc ((cartanNhd M c).card : ℤ)
      = ∑ _u ∈ cartanNhd M c, (1 : ℤ) := by simp
    _ ≤ ∑ u ∈ cartanNhd M c, M c u * M u c :=
        Finset.sum_le_sum fun u hu => cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp hu)
    _ ≤ ∑ u ∈ Finset.univ.erase c, M c u * M u c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => by
          have hne : c ≠ u := (Finset.mem_erase.mp hu).1.symm
          exact mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos c u hne) (hM.offDiag_nonpos u c hne.symm)

/-- Every vertex of a finite-type Cartan matrix has degree at most `3`. -/
lemma card_cartanNhd_le_three (hM : M.IsFiniteCartan) (c : ι) :
    (cartanNhd M c).card ≤ 3 := by
  have h1 := card_cartanNhd_le_sum_weight hM c
  have h2 := hM.sum_edgeWeight_le_three c
  omega

/-- **No cycles (`Ã_k`)**: a finite-type Cartan matrix has no simple cycle of length `k ≥ 3`. -/
lemma _root_.Matrix.IsFiniteCartan.no_cycle (hM : M.IsFiniteCartan) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → ι) (hf : Injective f)
    (hadj : ∀ t : Fin k, cartanAdj M (f t) (f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let S : Finset ι := Finset.univ.image f
  let v : ι → ℤ := fun x => if x ∈ S then 1 else 0
  have hv_nn : ∀ x, 0 ≤ v x := fun x => by dsimp [v]; split_ifs <;> omega
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv
    have := congrFun hv (f ⟨0, by omega⟩)
    have hmem : f ⟨0, by omega⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
    simp [v, hmem] at this
  · exact hv_nn
  · intro x hx
    have hxS : x ∈ S := by by_contra h; exact hx (by simp [v, h])
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxS
    let tNext : Fin k := ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let tPrev : Fin k := ⟨(t.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hnext_val : tNext.val = if t.val + 1 < k then t.val + 1 else 0 := by
      dsimp [tNext]; split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · have : t.val + 1 = k := by omega
        rw [this, Nat.mod_self]
    have hprev_val : tPrev.val = if t.val = 0 then k - 1 else t.val - 1 := by
      dsimp [tPrev]; split_ifs with h0
      · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show t.val + k - 1 = (t.val - 1) + k by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hnext_ne : tNext ≠ t := fun h => by
      have := congrArg Fin.val h; rw [hnext_val] at this; split_ifs at this <;> omega
    have hprev_ne : tPrev ≠ t := fun h => by
      have := congrArg Fin.val h; rw [hprev_val] at this; split_ifs at this <;> omega
    have hnext_ne_prev : tNext ≠ tPrev := fun h => by
      have := congrArg Fin.val h; rw [hnext_val, hprev_val] at this; split_ifs at this <;> omega
    have hprev_next : ⟨(tPrev.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = t := by
      ext; dsimp; rw [hprev_val]; split_ifs with h0
      · rw [show k - 1 + 1 = k by omega, Nat.mod_self]; omega
      · rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
    have hadj1 : cartanAdj M (f t) (f tNext) := hadj t
    have hadj2 : cartanAdj M (f t) (f tPrev) := by
      have h := hadj tPrev; rw [hprev_next] at h; exact (cartanAdj_symm hM).mp h
    have hft_next : f t ≠ f tNext := fun h => hnext_ne (hf h.symm)
    have hft_prev : f t ≠ f tPrev := fun h => hprev_ne (hf h.symm)
    have hfn_fp : f tNext ≠ f tPrev := fun h => hnext_ne_prev (hf h)
    have hle := hM.mulVec_le_sum hv_nn (f t) {f t, f tNext, f tPrev} (by simp)
    rw [Finset.sum_insert (by simp [hft_next, hft_prev]), Finset.sum_pair hfn_fp, hM.diag (f t)] at hle
    have hv0 : v (f t) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    have hv1 : v (f tNext) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    have hv2 : v (f tPrev) = 1 := ite_eq_left_iff.mpr fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ _)) h
    rw [hv0, hv1, hv2] at hle
    have hm1 := cartanAdj_entry_le_neg_one hM hadj1
    have hm2 := cartanAdj_entry_le_neg_one hM hadj2
    linarith

/-- **No two heavy endpoints on a simple chain** (`D̃_n`, `B̃_n`, `C̃_n`). -/
lemma _root_.Matrix.IsFiniteCartan.no_heavy_chain (hM : M.IsFiniteCartan) {m : ℕ}
    (p : Fin (m + 2) → ι) (hp : Injective p)
    (hsingle : ∀ t : Fin (m + 1), M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1)
    (L R : Finset ι)
    (hL_disj : ∀ a ∈ L, a ∉ Set.range p)
    (hR_disj : ∀ b ∈ R, b ∉ Set.range p)
    (hLR_disj : Disjoint L R)
    (hL_wt : 2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0))
    (hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1)))) :
    False := by
  have hlt := hM.sum_mul_lt_four_of_path p hp
    (fun i => by rw [(hsingle i).1, (hsingle i).2]; norm_num) (s := L ∪ R) (by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact hL_disj _ h ⟨i, rfl⟩
      · exact hR_disj _ h ⟨i, rfl⟩)
  rw [Finset.sum_union hLR_disj] at hlt
  have key : ∀ (S : Finset ι), (∀ a ∈ S, a ∉ Set.range p) → ∀ i : Fin (m + 2),
      ∑ a ∈ S, M (p i) a * M a (p i) ≤ ∑ a ∈ S, ∑ i', M (p i') a * M a (p i') := by
    intro S hS i
    refine Finset.sum_le_sum fun a ha => ?_
    refine Finset.single_le_sum (f := fun i' => M (p i') a * M a (p i')) (fun i' _ => ?_)
      (Finset.mem_univ i)
    have hne : p i' ≠ a := fun h => hS a ha ⟨i', h⟩
    exact mul_nonneg_of_nonpos_of_nonpos (hM.offDiag_nonpos _ _ hne)
      (hM.offDiag_nonpos _ _ hne.symm)
  linarith [key L hL_disj 0, key R hR_disj (Fin.last (m + 1))]

/-! ### Simple paths, tree decomposition, and the Dynkin Classification Theorem -/

/-- A simple (injective) path in the Dynkin graph of `M`, of length `m` (`m + 1` vertices). -/
def IsSimplePath (M : Matrix ι ι ℤ) {m : ℕ} (p : Fin (m + 1) → ι) : Prop :=
  Injective p ∧ ∀ t : Fin m, cartanAdj M (p t.castSucc) (p t.succ)

omit [Fintype ι] in
/-- Every reachability witness in an undirected graph `R` yields an injective simple path. -/
lemma exists_simplePath_of_reflTransGen {R : ι → ι → Prop} {x y : ι} (h : ReflTransGen R x y) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ι),
      Injective p ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      ∀ t : Fin m, R (p t.castSucc) (p t.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => x, fun a b _ => Fin.ext (by omega), rfl, rfl, fun t => Fin.elim0 t⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, p, hp, hp0, hpm, hstep⟩ := ih
    by_cases hc : c ∈ Set.range p
    · obtain ⟨k, hk⟩ := hc
      refine ⟨k.val, fun i => p ⟨i.val, by omega⟩, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        exact Fin.ext (by simpa using congrArg Fin.val (hp hij))
      · exact hp0
      · have hkl : (⟨(Fin.last k.val).val, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simp)
        dsimp only; rw [hkl]; exact hk
      · intro t
        exact hstep ⟨t.val, by omega⟩
    · refine ⟨m + 1, Fin.snoc (α := fun _ => ι) p c, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
          intro hij
        · rfl
        · exfalso
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hc ⟨j', hij.symm⟩
        · exfalso
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact hc ⟨i', hij⟩
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hp hij)
      · change Fin.snoc (α := fun _ => ι) p c (0 : Fin (m + 1)).castSucc = x
        rw [Fin.snoc_castSucc]; exact hp0
      · exact Fin.snoc_last (α := fun _ => ι) c p
      · intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · change R (Fin.snoc (α := fun _ => ι) p c (Fin.last m).castSucc)
            (Fin.snoc (α := fun _ => ι) p c (Fin.last (m + 1)))
          rw [Fin.snoc_castSucc, Fin.snoc_last, hpm]; exact hbc
        · change R (Fin.snoc (α := fun _ => ι) p c t'.castSucc.castSucc)
            (Fin.snoc (α := fun _ => ι) p c t'.succ.castSucc)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep t'

/-- On a simple path in a finite-type Cartan matrix, non-consecutive vertices are non-adjacent
(otherwise they would form a cycle of length `≥ 3`). -/
lemma not_cartanAdj_of_simplePath_nonadj (hM : M.IsFiniteCartan) {m : ℕ} {p : Fin (m + 1) → ι}
    (hp : IsSimplePath M p) {a b : Fin (m + 1)} (hab : a.val + 1 < b.val) :
    ¬ cartanAdj M (p a) (p b) := by
  intro hadj
  set k := b.val - a.val + 1
  have hk : 3 ≤ k := by omega
  let f : Fin k → ι := fun t => p ⟨a.val + t.val, by omega⟩
  have hf : Injective f := fun t₁ t₂ h => by
    have := congrArg Fin.val (hp.1 h); dsimp at this; exact Fin.ext (by omega)
  apply hM.no_cycle hk f hf
  intro t
  by_cases hlast : t.val + 1 < k
  · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt hlast
    have hst := hp.2 ⟨a.val + t.val, by omega⟩
    have h1 : f t = p (⟨a.val + t.val, by omega⟩ : Fin m).castSucc := rfl
    have h2 : f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        p (⟨a.val + t.val, by omega⟩ : Fin m).succ :=
      congrArg p (Fin.ext (by dsimp; rw [hmod]; omega))
    rw [h1, h2]; exact hst
  · have ht_eq : t.val = b.val - a.val := by omega
    have hmod : (t.val + 1) % k = 0 := by
      rw [show t.val + 1 = k by omega, Nat.mod_self]
    have hfa : f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = p a := by
      dsimp [f]; congr 1; ext; dsimp; rw [hmod]; omega
    have hfb : f t = p b := by
      dsimp [f]; congr 1; ext; dsimp; omega
    rw [hfa, hfb]
    exact (cartanAdj_symm hM).mp hadj

/-- Reachability from `u` to `x` in the Dynkin graph of `M` without visiting `c`. -/
def ReachAvoiding (M : Matrix ι ι ℤ) (c u x : ι) : Prop :=
  ReflTransGen (fun a b => a ≠ c ∧ b ≠ c ∧ cartanAdj M a b) u x

lemma reachAvoiding_symm (hM : M.IsFiniteCartan) {c u x : ι} (h : ReachAvoiding M c u x) :
    ReachAvoiding M c x u :=
  reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, (cartanAdj_symm hM).mp h3⟩) h

/-- In a tree (finite-type Cartan matrix), two distinct neighbours `u ≠ v` of `c` cannot reach a
common vertex without passing through `c`. -/
lemma not_reachAvoiding_both (hM : M.IsFiniteCartan) {c u v x : ι}
    (hu : cartanAdj M c u) (hv : cartanAdj M c v) (huv : u ≠ v)
    (hux : ReachAvoiding M c u x) (hvx : ReachAvoiding M c v x) : False := by
  have huv_reach : ReachAvoiding M c u v := hux.trans (reachAvoiding_symm hM hvx)
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ := exists_simplePath_of_reflTransGen huv_reach
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    exact huv (hp0.symm.trans hpm)
  have hc_not : ∀ i : Fin (m + 1), p i ≠ c := fun i => by
    by_cases hi : i.val < m
    · exact (hstep ⟨i.val, hi⟩).1
    · have : i = Fin.last m := Fin.ext (by simp; omega)
      subst this; rw [hpm]; exact hv.1.symm
  -- Form the cycle `c, p 0, p 1, ..., p m` of length `m + 2 ≥ 3`.
  let f : Fin (m + 2) → ι := Fin.cons c p
  have hf : Injective f := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · exfalso; simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
      exact hc_not b' hab.symm
    · exfalso; simp only [f, Fin.cons_zero, Fin.cons_succ] at hab
      exact hc_not a' hab
    · simp only [f, Fin.cons_succ] at hab
      exact congrArg Fin.succ (hp_inj hab)
  apply hM.no_cycle (by omega : 3 ≤ m + 2) f hf
  intro t
  refine Fin.cases ?_ (fun t' => ?_) t
  · have h1 : (⟨((0 : Fin (m + 2)).val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
        Fin.succ 0 := Fin.ext (by
          simp only [Fin.val_zero, Fin.val_succ, zero_add]
          exact Nat.mod_eq_of_lt (by omega))
    rw [h1]; simp only [f, Fin.cons_zero, Fin.cons_succ, hp0]; exact hu
  · by_cases hlast : t'.val + 1 < m + 1
    · have hnext : (⟨(t'.succ.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
          (⟨t'.val + 1, hlast⟩ : Fin (m + 1)).succ := Fin.ext (by
            simp only [Fin.val_succ]
            exact Nat.mod_eq_of_lt (by omega))
      rw [hnext]; simp only [f, Fin.cons_succ]
      exact (hstep ⟨t'.val, by omega⟩).2.2
    · have ht'_eq : t' = Fin.last m := Fin.ext (by simp; omega)
      subst ht'_eq
      have hmod : ((Fin.last m).succ.val + 1) % (m + 2) = 0 := by
        rw [Fin.val_succ, Fin.val_last, Nat.mod_self]
      have hnext : (⟨((Fin.last m).succ.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = 0 := by
        ext; dsimp; exact hmod
      rw [hnext]; simp only [f, Fin.cons_succ, Fin.cons_zero, hpm]
      exact (cartanAdj_symm hM).mp hv

/-- In a connected Dynkin graph, every `x ≠ c` is reachable avoiding `c` from some neighbour of `c`. -/
lemma exists_nhd_reachAvoiding (hI : M.IsIndecomposable) {c x : ι} (hx : x ≠ c) :
    ∃ u ∈ cartanNhd M c, ReachAvoiding M c u x := by
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
    exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI c x)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    exact hx (hpm.symm.trans hp0)
  let u := p ⟨1, by omega⟩
  have hu_nhd : u ∈ cartanNhd M c := by
    rw [mem_cartanNhd_iff, ← hp0]
    exact hstep ⟨0, by omega⟩
  refine ⟨u, hu_nhd, ?_⟩
  -- Walk along `p 1, p 2, ..., p m`, none of which equals `p 0 = c`.
  have hwalk : ∀ k (hk : 1 ≤ k) (hkm : k ≤ m),
      ReachAvoiding M c u (p ⟨k, by omega⟩) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with h0 | hk_pos
      · have hk0 : k = 0 := by omega
        subst hk0; exact ReflTransGen.refl
      · refine (ih (by omega) (by omega)).tail ⟨?_, ?_, hstep ⟨k, by omega⟩⟩
        · intro h; rw [← hp0] at h
          have := congrArg Fin.val (hp_inj h); simp at this; omega
        · intro h; rw [← hp0] at h
          have := congrArg Fin.val (hp_inj h); simp at this
  have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have hfin := hwalk m hm_pos le_rfl
  rwa [hlast, hpm] at hfin

/-- Removing a vertex `u` of degree `≤ 1` from a connected Dynkin graph leaves a connected graph. -/
lemma isIndecomposable_submatrix_erase_leaf (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    {u : ι} (hu : (cartanNhd M u).card ≤ 1) :
    (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
    exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI x y)
  have hnot_u : ∀ i : Fin (m + 1), p i ≠ u := by
    intro i hi
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0
      subst this; exact hx (hp0.symm.trans hi)
    · by_cases him : i.val = m
      · have : i = Fin.last m := Fin.ext him
        subst this; exact hy (hpm.symm.trans hi)
      · -- Interior vertex `p i = u` has TWO distinct neighbours `p (i-1)` and `p (i+1)`.
        have hn1 : p ⟨i.val - 1, by omega⟩ ∈ cartanNhd M u := by
          rw [mem_cartanNhd_iff, ← hi]
          have hst := (cartanAdj_symm hM).mp (hstep ⟨i.val - 1, by omega⟩)
          have h1 : (⟨i.val - 1, by omega⟩ : Fin m).succ = i := Fin.ext (by simp; omega)
          have h2 : (⟨i.val - 1, by omega⟩ : Fin m).castSucc = ⟨i.val - 1, by omega⟩ := rfl
          rwa [h1, h2] at hst
        have hn2 : p ⟨i.val + 1, by omega⟩ ∈ cartanNhd M u := by
          rw [mem_cartanNhd_iff, ← hi]
          exact hstep ⟨i.val, by omega⟩
        have hne : p ⟨i.val - 1, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hp_inj h); dsimp at this; omega
        have hcard : 2 ≤ (cartanNhd M u).card := by
          calc 2 = ({p ⟨i.val - 1, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset ι).card :=
                (Finset.card_pair hne).symm
            _ ≤ (cartanNhd M u).card :=
                Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hn1, Finset.singleton_subset_iff.mpr hn2⟩)
        omega
  have hwalk : ∀ k (hk : k ≤ m),
      ReflTransGen (fun a b : {x : ι // x ≠ u} => M a.1 b.1 ≠ 0) ⟨x, hx⟩
        ⟨p ⟨k, by omega⟩, hnot_u ⟨k, by omega⟩⟩ := by
    intro k hk
    induction k with
    | zero =>
      have : (⟨p ⟨0, by omega⟩, hnot_u ⟨0, by omega⟩⟩ : {x : ι // x ≠ u}) = ⟨x, hx⟩ :=
        Subtype.ext hp0
      rw [this]
    | succ k ih =>
      exact (ih (by omega)).tail (hstep ⟨k, by omega⟩).2
  have hfin : (⟨p ⟨m, by omega⟩, hnot_u ⟨m, by omega⟩⟩ : {x : ι // x ≠ u}) = ⟨y, hy⟩ :=
    Subtype.ext hpm
  simpa [hfin] using hwalk m le_rfl

/-- **Path Lemma**: a nonempty connected finite-type Cartan matrix whose every vertex has degree
`≤ 2` and with a distinguished vertex `v₀` of degree `≤ 1` is a simple path starting at `v₀`. -/
lemma exists_path_equiv_of_deg_le_two :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ},
      Fintype.card ι = n → M.IsFiniteCartan → M.IsIndecomposable →
      (∀ x : ι, (cartanNhd M x).card ≤ 2) →
      ∀ v₀ : ι, (cartanNhd M v₀).card ≤ 1 →
      ∃ e : Fin n ≃ ι, (∀ h0 : 0 < n, e ⟨0, h0⟩ = v₀) ∧
        ∀ i j : Fin n, cartanAdj M (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ _ hcard _ _ _ v₀ _
    exact absurd hcard (@Fintype.card_ne_zero _ _ ⟨v₀⟩)
  | succ n ih =>
    intro ι _ _ M hcard hM hI hdeg v₀ hv₀
    rcases n with _ | n
    · -- `|ι| = 1`: unique vertex `v₀`.
      have huniq : ∀ x : ι, x = v₀ := fun x => by
        by_contra hne
        have h2 : 2 ≤ Fintype.card ι := by
          calc 2 = ({x, v₀} : Finset ι).card := (Finset.card_pair hne).symm
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        omega
      refine ⟨{ toFun := fun _ => v₀, invFun := fun _ => 0,
                left_inv := fun i => Fin.ext (by omega),
                right_inv := fun x => (huniq x).symm }, fun _ => rfl, fun i j => ?_⟩
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj
      simp [cartanAdj_irrefl]
    · -- `|ι| = n + 2 ≥ 2`: `v₀` has a unique neighbour `w`.
      have hex_ne : ∃ y : ι, y ≠ v₀ := by
        by_contra hall; push Not at hall
        have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
          rw [hall a, hall b]
        omega
      obtain ⟨y, hy⟩ := hex_ne
      obtain ⟨w, hw_nhd, -⟩ := exists_nhd_reachAvoiding hI hy
      have hw_ne : w ≠ v₀ := (mem_cartanNhd_iff.mp hw_nhd).1.symm
      have hv₀_nhd_eq : cartanNhd M v₀ = {w} := by
        have hsub : {w} ⊆ cartanNhd M v₀ := Finset.singleton_subset_iff.mpr hw_nhd
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hv₀)).symm
      -- Restrict to `ι' := {x : ι // x ≠ v₀}`.
      let ι' := {x : ι // x ≠ v₀}
      let M' : Matrix ι' ι' ℤ := M.submatrix Subtype.val Subtype.val
      have hcard' : Fintype.card ι' = n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hM' : M'.IsFiniteCartan := hM.submatrix Subtype.val_injective
      have hI' : M'.IsIndecomposable := isIndecomposable_submatrix_erase_leaf hM hI hv₀
      have hnhd_sub : ∀ x : ι', (cartanNhd M' x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          (cartanNhd M x.1).erase v₀ := by
        intro x z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
        rw [Finset.mem_erase, mem_cartanNhd_iff]
        refine ⟨u.2, ?_⟩
        have hadj := mem_cartanNhd_iff.mp hu
        exact ⟨fun h => hadj.1 (Subtype.ext h), hadj.2⟩
      have hdeg' : ∀ x : ι', (cartanNhd M' x).card ≤ 2 := fun x => by
        calc (cartanNhd M' x).card
            = ((cartanNhd M' x).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
          _ ≤ ((cartanNhd M x.1).erase v₀).card := Finset.card_le_card (hnhd_sub x)
          _ ≤ (cartanNhd M x.1).card := Finset.card_erase_le
          _ ≤ 2 := hdeg x.1
      have hw_deg' : (cartanNhd M' ⟨w, hw_ne⟩).card ≤ 1 := by
        have hv₀_mem : v₀ ∈ cartanNhd M w :=
          mem_cartanNhd_iff.mpr ((cartanAdj_symm hM).mp (mem_cartanNhd_iff.mp hw_nhd))
        have h1 : (cartanNhd M' ⟨w, hw_ne⟩).card ≤ ((cartanNhd M w).erase v₀).card := by
          calc (cartanNhd M' ⟨w, hw_ne⟩).card
              = ((cartanNhd M' ⟨w, hw_ne⟩).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                (Finset.card_map _).symm
            _ ≤ ((cartanNhd M w).erase v₀).card := Finset.card_le_card (hnhd_sub ⟨w, hw_ne⟩)
        rw [Finset.card_erase_of_mem hv₀_mem] at h1
        have := hdeg w; omega
      obtain ⟨e', he'0_all, he'_adj⟩ := ih hcard' hM' hI' hdeg' ⟨w, hw_ne⟩ hw_deg'
      have he'0 : e' 0 = ⟨w, hw_ne⟩ := he'0_all (Nat.succ_pos n)
      let e : Fin (n + 2) ≃ ι :=
        { toFun := Fin.cons v₀ (fun i => (e' i).1)
          invFun := fun x => if hx : x = v₀ then 0 else (e'.symm ⟨x, hx⟩).succ
          left_inv := fun i => by
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp
            · simp only [Fin.cons_succ]
              simp [(e' i').2]
          right_inv := fun x => by
            by_cases hx : x = v₀
            · subst hx; simp
            · simp [hx] }
      refine ⟨e, fun _ => rfl, fun i j => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e, cartanAdj_irrefl]
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        rw [← mem_cartanNhd_iff, hv₀_nhd_eq, Finset.mem_singleton]
        constructor
        · intro h
          have hj0 : e' j' = ⟨w, hw_ne⟩ := Subtype.ext h
          have hj'0 : j' = 0 := e'.injective (hj0.trans he'0.symm)
          subst hj'0; left; rfl
        · intro h
          have hj'0 : j' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          subst hj'0; exact congrArg Subtype.val he'0
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        rw [cartanAdj_symm hM, ← mem_cartanNhd_iff, hv₀_nhd_eq, Finset.mem_singleton]
        constructor
        · intro h
          have hi0 : e' i' = ⟨w, hw_ne⟩ := Subtype.ext h
          have hi'0 : i' = 0 := e'.injective (hi0.trans he'0.symm)
          subst hi'0; right; rfl
        · intro h
          have hi'0 : i' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          subst hi'0; exact congrArg Subtype.val he'0
      · simp only [e, Equiv.coe_fn_mk, Fin.cons_succ, Fin.val_succ]
        have hiff : cartanAdj M (e' i').1 (e' j').1 ↔ cartanAdj M' (e' i') (e' j') := by
          simp only [cartanAdj, M', Matrix.submatrix_apply, ne_eq, Subtype.val_injective.eq_iff]
        rw [hiff, he'_adj i' j']
        omega

/-! #### Forbidden affine diagrams `F̃_4`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8` -/

/-- A finite Cartan matrix has no path on five vertices with a nonnegative integral vector `w ≠ 0` on it such that `(M w) t ≤ 0` for every `t` on the path. -/
private lemma no_path_five (hM : M.IsFiniteCartan) (f : Fin 5 → ι) (hf : Injective f) (w : Fin 5 → ℤ) (hw : ∀ t, 0 ≤ w t) (hw0 : 0 < w 0)
    (h0 : 2 * w 0 + M (f 0) (f 1) * w 1 ≤ 0) (h1 : 2 * w 1 + (M (f 1) (f 0) * w 0 + M (f 1) (f 2) * w 2) ≤ 0)
    (h2 : 2 * w 2 + (M (f 2) (f 1) * w 1 + M (f 2) (f 3) * w 3) ≤ 0) (h3 : 2 * w 3 + (M (f 3) (f 2) * w 2 + M (f 3) (f 4) * w 4) ≤ 0)
    (h4 : 2 * w 4 + M (f 4) (f 3) * w 3 ≤ 0) : False := by
  let v : ι → ℤ := fun x => ∑ t : Fin 5, if x = f t then w t else 0
  have hv_f : ∀ t : Fin 5, v (f t) = w t := fun t => by
    dsimp [v]; rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h => absurd (hf h).symm hs
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_nn : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun t _ => by
    split_ifs <;> [exact hw t; exact le_rfl]
  have hne : ∀ a b : Fin 5, a ≠ b → f a ≠ f b := fun a b h => fun h' => h (hf h')
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (f 0); rw [hv_f 0] at this; exact hw0.ne' this
  · exact hv_nn
  · intro x hx
    have hx_mem : ∃ t : Fin 5, x = f t := by
      by_contra h; push Not at h; apply hx
      dsimp [v]; exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr fun h' => absurd h' (h t)
    obtain ⟨t, rfl⟩ := hx_mem
    fin_cases t
    · have hle := hM.mulVec_le_sum hv_nn (f 0) {f 0, f 1} (by simp)
      rw [Finset.sum_pair (hne 0 1 (by decide)), hM.diag _, hv_f 0, hv_f 1] at hle
      exact hle.trans h0
    · have hle := hM.mulVec_le_sum hv_nn (f 1) {f 1, f 0, f 2} (by simp)
      rw [Finset.sum_insert (by simp [hne 1 0 (by decide), hne 1 2 (by decide)]),
        Finset.sum_pair (hne 0 2 (by decide)), hM.diag _, hv_f 1, hv_f 0, hv_f 2] at hle
      exact hle.trans h1
    · have hle := hM.mulVec_le_sum hv_nn (f 2) {f 2, f 1, f 3} (by simp)
      rw [Finset.sum_insert (by simp [hne 2 1 (by decide), hne 2 3 (by decide)]),
        Finset.sum_pair (hne 1 3 (by decide)), hM.diag _, hv_f 2, hv_f 1, hv_f 3] at hle
      exact hle.trans h2
    · have hle := hM.mulVec_le_sum hv_nn (f 3) {f 3, f 2, f 4} (by simp)
      rw [Finset.sum_insert (by simp [hne 3 2 (by decide), hne 3 4 (by decide)]),
        Finset.sum_pair (hne 2 4 (by decide)), hM.diag _, hv_f 3, hv_f 2, hv_f 4] at hle
      exact hle.trans h3
    · have hle := hM.mulVec_le_sum hv_nn (f 4) {f 4, f 3} (by simp)
      rw [Finset.sum_pair (hne 4 3 (by decide)), hM.diag _, hv_f 4, hv_f 3] at hle
      exact hle.trans h4

/-- **Forbidden `F̃_4` (long-side extension)**: no 5-vertex path `u₂ - u₁ - u₀ => v₀ - v₁`. -/
lemma _root_.Matrix.IsFiniteCartan.no_affineF4_left (hM : M.IsFiniteCartan)
    (f : Fin 5 → ι) (hf : Injective f)
    (h01 : M (f 0) (f 1) = -1 ∧ M (f 1) (f 0) = -1)
    (h12 : M (f 1) (f 2) = -1 ∧ M (f 2) (f 1) = -1)
    (h23 : M (f 2) (f 3) = -2 ∧ M (f 3) (f 2) = -1)
    (h34 : M (f 3) (f 4) = -1 ∧ M (f 4) (f 3) = -1) : False := by
  refine no_path_five hM f hf ![1, 2, 3, 2, 1] (fun t => by fin_cases t <;> decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;>
    simp [h01.1, h01.2, h12.1, h12.2, h23.1, h23.2, h34.1, h34.2]

/-- **Forbidden `F̃_4` (short-side extension)**: no 5-vertex path `u₁ - u₀ => v₀ - v₁ - v₂`. -/
lemma _root_.Matrix.IsFiniteCartan.no_affineF4_right (hM : M.IsFiniteCartan)
    (f : Fin 5 → ι) (hf : Injective f)
    (h01 : M (f 0) (f 1) = -1 ∧ M (f 1) (f 0) = -1)
    (h12 : M (f 1) (f 2) = -2 ∧ M (f 2) (f 1) = -1)
    (h23 : M (f 2) (f 3) = -1 ∧ M (f 3) (f 2) = -1)
    (h34 : M (f 3) (f 4) = -1 ∧ M (f 4) (f 3) = -1) : False := by
  refine no_path_five hM f hf ![2, 4, 3, 2, 1] (fun t => by fin_cases t <;> decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;>
    simp [h01.1, h01.2, h12.1, h12.2, h23.1, h23.2, h34.1, h34.2]

/-- Helper for simply-laced forbidden affine diagrams (`Ẽ_6`, `Ẽ_7`, `Ẽ_8`): given `k` distinct
vertices `f : Fin k → ι` with weights `w : Fin k → ℤ` (`0 < w t`), if at every vertex `t` the sum
of weights of `f`-neighbours of `f t` is `≥ 2 * w t`, we get a contradiction. -/
lemma _root_.Matrix.IsFiniteCartan.no_simplyLaced_subdiagram (hM : M.IsFiniteCartan) {k : ℕ}
    (hk : 0 < k) (f : Fin k → ι) (hf : Injective f) (w : Fin k → ℤ) (hw : ∀ t, 0 < w t)
    (hdom : ∀ t : Fin k, 2 * w t ≤
      ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s) : False := by
  let v : ι → ℤ := fun x => ∑ t : Fin k, if x = f t then w t else 0
  have hv_f : ∀ t : Fin k, v (f t) = w t := fun t => by
    dsimp [v]; rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h => absurd (hf h).symm hs
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_nn : ∀ x, 0 ≤ v x := fun x => Finset.sum_nonneg fun t _ => by
    split_ifs with h
    · exact (hw t).le
    · exact le_rfl
  apply hM.not_exists_nonneg_mulVec_nonpos v
  · intro hv; have := congrFun hv (f ⟨0, hk⟩); rw [hv_f ⟨0, hk⟩] at this
    exact (hw ⟨0, hk⟩).ne' this
  · exact hv_nn
  · intro x hx
    have hx_mem : ∃ t : Fin k, x = f t := by
      by_contra h; push Not at h; apply hx
      dsimp [v]; exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr fun h' => absurd h' (h t)
    obtain ⟨t, rfl⟩ := hx_mem
    let N := Finset.univ.filter (fun s : Fin k => M (f t) (f s) ≤ -1)
    have ht_notN : t ∉ N := by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, hM.diag (f t)]; omega
    have hle := hM.mulVec_le_sum hv_nn (f t) (insert (f t) (N.image f)) (by simp)
    have hft_not : f t ∉ N.image f := fun h => by
      obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp h
      exact ht_notN (hf hfs ▸ hs)
    rw [Finset.sum_insert hft_not, hM.diag (f t), hv_f t, Finset.sum_image (fun a _ b _ h => hf h)] at hle
    have hN_le : ∑ s ∈ N, M (f t) (f s) * v (f s) ≤ -(∑ s ∈ N, w s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [hv_f s]
      have hms : M (f t) (f s) ≤ -1 := (Finset.mem_filter.mp hs).2
      nlinarith [hw s]
    linarith [hdom t]

/-! #### Main Dynkin Classification Theorem -/

/-- Helper: every adjacent pair in a finite-type Cartan matrix has `(M i j, M j i)` in the five
standard pairs. -/
lemma cartanAdj_entry_cases (hM : M.IsFiniteCartan) {i j : ι} (h : cartanAdj M i j) :
    (M i j = -1 ∧ M j i = -1) ∨
    (M i j = -2 ∧ M j i = -1) ∨ (M i j = -1 ∧ M j i = -2) ∨
    (M i j = -3 ∧ M j i = -1) ∨ (M i j = -1 ∧ M j i = -3) := by
  have h1 := cartanAdj_entry_le_neg_one hM h
  have h2 := cartanAdj_entry_le_neg_one hM ((cartanAdj_symm hM).mp h)
  have h3 := hM.mul_comm_le_three h.1
  have hb1 : -3 ≤ M i j := by nlinarith
  have hb2 : -3 ≤ M j i := by nlinarith
  interval_cases (M i j) <;> interval_cases (M j i) <;> omega

/-- A vertex `c` is *heavy* if either it has degree `3` or it is incident to an edge of weight `≥ 2`.
In a connected finite-type Cartan matrix without triple edges, any two distinct heavy features are
forbidden by `no_heavy_chain`. -/
private lemma exists_unique_heavy_feature (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (hno3 : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 2) :
    -- Either no branch point and no double edge,
    ((∀ x : ι, (cartanNhd M x).card ≤ 2) ∧ ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1) ∨
    -- Or no branch point and a unique double edge `(u, v)` with `M u v = -2`, `M v u = -1`,
    ((∀ x : ι, (cartanNhd M x).card ≤ 2) ∧
      ∃ u v : ι, u ≠ v ∧ M u v = -2 ∧ M v u = -1 ∧
        ∀ i j : ι, i ≠ j → M i j * M j i = 2 → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) ∨
    -- Or no double edge and a unique branch point `c` of degree `3`.
    ((∀ i j : ι, i ≠ j → M i j * M j i ≤ 1) ∧
      ∃ c : ι, (cartanNhd M c).card = 3 ∧ ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) := by
  -- Helper: weight of a subset `S ⊆ cartanNhd M x`.
  have hno_branch_and_double_same : ∀ c u : ι, (cartanNhd M c).card = 3 →
      c ≠ u → M c u * M u c ≠ 2 := by
    intro c u hdeg hcu hwt
    have hu_mem : u ∈ cartanNhd M c := mem_cartanNhd_iff.mpr ⟨hcu, fun h0 => by simp [h0] at hwt⟩
    have hsub : cartanNhd M c ⊆ Finset.univ.erase c := fun x hx =>
      Finset.mem_erase.mpr ⟨((mem_cartanNhd_iff.mp hx).1).symm, Finset.mem_univ x⟩
    have hsum_ge : 4 ≤ ∑ x ∈ Finset.univ.erase c, M c x * M x c := by
      have h1 : ∑ x ∈ cartanNhd M c, M c x * M x c ≤
          ∑ x ∈ Finset.univ.erase c, M c x * M x c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
          mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos c x (Finset.mem_erase.mp hx).1.symm)
            (hM.offDiag_nonpos x c (Finset.mem_erase.mp hx).1)
      have h2 : ∑ x ∈ (cartanNhd M c).erase u, (1 : ℤ) ≤
          ∑ x ∈ (cartanNhd M c).erase u, M c x * M x c :=
        Finset.sum_le_sum fun x hx =>
          cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hx).2)
      rw [← Finset.add_sum_erase _ _ hu_mem, hwt] at h1
      have hcard : ((cartanNhd M c).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_mem, hdeg]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h2
      norm_cast at h2
      linarith
    linarith [hM.sum_edgeWeight_le_three c]
  have hno_two_double_same : ∀ c u v : ι, c ≠ u → c ≠ v → u ≠ v →
      M c u * M u c = 2 → M c v * M v c ≠ 2 := by
    intro c u v hcu hcv huv hwu hwv
    have hsub : ({u, v} : Finset ι) ⊆ Finset.univ.erase c :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hcu.symm, Finset.mem_univ _⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hcv.symm, Finset.mem_univ _⟩)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => M c x * M x c) hsub
      fun x hx _ => mul_nonneg_of_nonpos_of_nonpos
        (hM.offDiag_nonpos c x (Finset.mem_erase.mp hx).1.symm)
        (hM.offDiag_nonpos x c (Finset.mem_erase.mp hx).1)
    rw [Finset.sum_pair huv, hwu, hwv] at hle
    linarith [hM.sum_edgeWeight_le_three c]
  -- Core contradiction: if there are two distinct heavy vertices `x ≠ y` with disjoint sets `L, R`
  -- of external neighbours of weight `≥ 2` on the shortest path between `x` and `y`, pick a MINIMAL
  -- simple path between any two heavy vertices where a vertex is heavy if `deg = 3` or it has a
  -- double-edge neighbour not on the path.
  -- Actually even cleaner: define a "feature" as either a degree-3 vertex `c` or a double edge `{u, v}`.
  -- First prove: no TWO DISTINCT DOUBLE EDGES, no TWO BRANCH POINTS, AND no BRANCH POINT + DOUBLE EDGE.
  -- Helper: given a simple path `p : Fin (m + 2) → ι` with all edges single, and `L ⊆ cartanNhd M (p 0)`
  -- excluding `p 1` with weight `≥ 2`, and `R ⊆ cartanNhd M (p (m+1))` excluding `p m` with weight `≥ 2`,
  -- obtain `False` via `no_heavy_chain`.
  have hkill_chain : ∀ {m : ℕ} (p : Fin (m + 2) → ι), IsSimplePath M p →
      (∀ t : Fin (m + 1), M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1) →
      ∀ (L R : Finset ι),
        (∀ a ∈ L, cartanAdj M (p 0) a ∧ a ≠ p 1) →
        (∀ b ∈ R, cartanAdj M (p (Fin.last (m + 1))) b ∧ b ≠ p (Fin.last m).castSucc) →
        2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) →
        2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) →
        False := by
    intro m p hp hsingle L R hL hR hLwt hRwt
    have hL_disj : ∀ a ∈ L, a ∉ Set.range p := by
      rintro a ha ⟨k, rfl⟩
      have hk0 : k ≠ 0 := fun h => (hL _ ha).1.1 (by rw [h])
      have hk1 : k ≠ 1 := fun h => (hL _ ha).2 (by rw [h])
      have hgt : (0 : Fin (m + 2)).val + 1 < k.val := by
        have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        simp; omega
      exact not_cartanAdj_of_simplePath_nonadj hM hp hgt (hL _ ha).1
    have hR_disj : ∀ b ∈ R, b ∉ Set.range p := by
      rintro b hb ⟨k, rfl⟩
      have hkm1 : k ≠ Fin.last (m + 1) := fun h => (hR _ hb).1.1 (by rw [h])
      have hkm : k ≠ (Fin.last m).castSucc := fun h => (hR _ hb).2 (by rw [h])
      have hlt : k.val + 1 < (Fin.last (m + 1)).val := by
        have h1 : k.val ≠ m + 1 := fun h => hkm1 (Fin.ext h)
        have h2 : k.val ≠ m := fun h => hkm (Fin.ext h)
        have := k.isLt; simp; omega
      exact not_cartanAdj_of_simplePath_nonadj hM hp hlt ((cartanAdj_symm hM).mp (hR _ hb).1)
    have hLR_disj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro z hzL hzR
      -- `p 0 - p 1 - ... - p (m+1) - z - p 0` is a simple cycle of length `m + 3 ≥ 3`.
      let f : Fin (m + 3) → ι := Fin.snoc p z
      have hf : Injective f := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
          intro hab
        · rfl
        · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd ⟨b', hab.symm⟩ (hL_disj z hzL)
        · simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd ⟨a', hab⟩ (hL_disj z hzL)
        · simp only [f, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hp.1 hab)
      apply hM.no_cycle (by omega : 3 ≤ m + 3) f hf
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · have hmod : ((Fin.last (m + 2)).val + 1) % (m + 3) = 0 := by
          rw [Fin.val_last, Nat.mod_self]
        have h0 : (⟨((Fin.last (m + 2)).val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            (0 : Fin (m + 2)).castSucc := by ext; dsimp; exact hmod
        rw [h0]; simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
        exact (cartanAdj_symm hM).mp (hL z hzL).1
      · by_cases ht : t'.val + 1 < m + 2
        · have hmod : (t'.castSucc.val + 1) % (m + 3) = t'.val + 1 := by
            rw [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
          have hnext : (⟨(t'.castSucc.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
              (⟨t'.val + 1, ht⟩ : Fin (m + 2)).castSucc := by ext; dsimp; exact hmod
          rw [hnext]; simp only [f, Fin.snoc_castSucc]
          exact hp.2 ⟨t'.val, by omega⟩
        · have ht_eq : t' = Fin.last (m + 1) := Fin.ext (by simp; omega)
          subst ht_eq
          have hmod : ((Fin.last (m + 1)).castSucc.val + 1) % (m + 3) = m + 2 := by
            rw [Fin.val_castSucc, Fin.val_last]; exact Nat.mod_eq_of_lt (by omega)
          have hnext : (⟨((Fin.last (m + 1)).castSucc.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ :
              Fin (m + 3)) = Fin.last (m + 2) := by ext; dsimp; exact hmod
          rw [hnext]; simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
          exact (hR z hzR).1
    exact hM.no_heavy_chain p hp.1 hsingle L R hL_disj hR_disj hLR_disj hLwt hRwt
  -- Helper: on any path with an interior double edge, truncate to the first double edge.
  -- Actually let's prove directly:
  -- (A) If there is a double edge `u₀ - v₀`, then there is no other double edge and no branch point.
  have hdouble_unique : ∀ u₀ v₀ : ι, u₀ ≠ v₀ → M u₀ v₀ * M v₀ u₀ = 2 →
      (∀ x : ι, (cartanNhd M x).card ≤ 2) ∧
      ∀ i j : ι, i ≠ j → M i j * M j i = 2 → (i = u₀ ∧ j = v₀) ∨ (i = v₀ ∧ j = u₀) := by
    intro u₀ v₀ huv₀ hwt₀
    -- Define the set of vertices that are EITHER a branch point OR an endpoint of a double edge
    -- other than `{u₀, v₀}`: call such a vertex `Bad`.
    let Bad (x : ι) : Prop :=
      (cartanNhd M x).card = 3 ∨
        ∃ y : ι, x ≠ y ∧ M x y * M y x = 2 ∧ ¬ ((x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀))
    suffices hnoBad : ∀ x : ι, ¬ Bad x by
      refine ⟨fun x => ?_, fun i j hij hwt => ?_⟩
      · have hle := card_cartanNhd_le_three hM x
        have hne : (cartanNhd M x).card ≠ 3 := fun h => hnoBad x (Or.inl h)
        omega
      · by_contra hnot
        exact hnoBad i (Or.inr ⟨j, hij, hwt, hnot⟩)
    intro x₀ hx₀
    -- Take a simple path from `u₀` to `x₀` of MINIMAL length among all `(start ∈ {u₀, v₀}, target with Bad)`.
    -- Induct on the length `m` of a simple path `p` from `{u₀, v₀}` to a `Bad` vertex.
    have hex_path : ∃ (m : ℕ) (p : Fin (m + 1) → ι),
        IsSimplePath M p ∧ (p 0 = u₀ ∨ p 0 = v₀) ∧ Bad (p (Fin.last m)) := by
      obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
        exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI u₀ x₀)
      exact ⟨m, p, ⟨hp_inj, hstep⟩, Or.inl hp0, hpm ▸ hx₀⟩
    -- Take the minimum `m`.
    classical
    obtain ⟨p, hp, hp0, hpm⟩ := Nat.find_spec hex_path
    have hmin : ∀ m' < Nat.find hex_path, ∀ p' : Fin (m' + 1) → ι,
        IsSimplePath M p' → (p' 0 = u₀ ∨ p' 0 = v₀) → ¬ Bad (p' (Fin.last m')) :=
      fun m' hm' p' hp' hp'0 hbad' => Nat.find_min hex_path hm' ⟨p', hp', hp'0, hbad'⟩
    generalize hfind : Nat.find hex_path = d at p hp hp0 hpm hmin
    -- Check `d = 0`: `p 0 ∈ {u₀, v₀}` cannot be `Bad`.
    rcases d with _ | m
    · simp only [Fin.last_zero] at hpm
      rcases hpm with hdeg | ⟨y, hny, hwy, hnot⟩
      · rcases hp0 with h | h
        · exact hno_branch_and_double_same u₀ v₀ (h ▸ hdeg) huv₀ hwt₀
        · exact hno_branch_and_double_same v₀ u₀ (h ▸ hdeg) huv₀.symm (by linarith)
      · rcases hp0 with h | h
        · rw [h] at hny hwy hnot
          have hy_ne : y ≠ v₀ := fun hy => hnot (Or.inl ⟨rfl, hy⟩)
          exact hno_two_double_same u₀ v₀ y huv₀ hny hy_ne.symm hwt₀ hwy
        · rw [h] at hny hwy hnot
          have hy_ne : y ≠ u₀ := fun hy => hnot (Or.inr ⟨rfl, hy⟩)
          exact hno_two_double_same v₀ u₀ y huv₀.symm hny hy_ne.symm (by linarith) hwy
    · -- `m + 1 ≥ 1`: First note `p 1 ∉ {u₀, v₀}` (otherwise truncate from `p 1`, shorter path).
      have hp1_not : p 1 ≠ u₀ ∧ p 1 ≠ v₀ := by
        constructor <;> intro h1
        · exact hmin m (Nat.lt_succ_self m) (fun i => p i.succ)
            ⟨fun a b h => Fin.succ_injective _ (hp.1 h), fun t => hp.2 t.succ⟩ (Or.inl h1) hpm
        · exact hmin m (Nat.lt_succ_self m) (fun i => p i.succ)
            ⟨fun a b h => Fin.succ_injective _ (hp.1 h), fun t => hp.2 t.succ⟩ (Or.inr h1) hpm
      -- Second, no interior vertex `p t` (`t < m + 1`) is `Bad`.
      have hno_bad_lt : ∀ t : Fin (m + 1), ¬ Bad (p t.castSucc) := fun t hbad =>
        hmin t.val (by omega) (fun i : Fin (t.val + 1) => p ⟨i.val, by omega⟩)
          ⟨fun a b h => Fin.ext (by simpa using congrArg Fin.val (hp.1 h)),
           fun s => hp.2 ⟨s.val, by omega⟩⟩
          hp0 (by
            have hidx : (⟨(Fin.last t.val).val, by omega⟩ : Fin (m + 2)) = t.castSucc :=
              Fin.ext (by simp)
            rwa [hidx])
      -- Therefore every edge `t` along `p` is a SINGLE edge.
      have hsingle : ∀ t : Fin (m + 1),
          M (p t.castSucc) (p t.succ) = -1 ∧ M (p t.succ) (p t.castSucc) = -1 := by
        intro t
        have hadj := hp.2 t
        have hle2 := hno3 _ _ hadj.1
        have hne2 : M (p t.castSucc) (p t.succ) * M (p t.succ) (p t.castSucc) ≠ 2 := by
          intro hwt2
          by_cases hsame : (p t.castSucc = u₀ ∧ p t.succ = v₀) ∨ (p t.castSucc = v₀ ∧ p t.succ = u₀)
          · have hts_in : p t.succ = u₀ ∨ p t.succ = v₀ := by tauto
            have hshort : m + 1 - t.succ.val < m + 1 := by rw [Fin.val_succ]; omega
            exact hmin (m + 1 - t.succ.val) hshort
              (fun i : Fin (m + 1 - t.succ.val + 1) => p ⟨t.succ.val + i.val, by omega⟩)
              ⟨fun a b h => Fin.ext (by have := congrArg Fin.val (hp.1 h); dsimp at this; omega),
               fun s => hp.2 ⟨t.succ.val + s.val, by omega⟩⟩
              hts_in (by
                have hidx : (⟨t.succ.val + (Fin.last (m + 1 - t.succ.val)).val, by omega⟩ :
                    Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp; omega)
                rwa [hidx])
          · exact hno_bad_lt t (Or.inr ⟨p t.succ, hadj.1, hwt2, hsame⟩)
        rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
        · exact h
        · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
        · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
        · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
        · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
      -- Left set `L`: the other endpoint of the double edge `{u₀, v₀}`.
      let wL : ι := if p 0 = u₀ then v₀ else u₀
      have hwL_adj : cartanAdj M (p 0) wL := by
        rcases hp0 with h | h
        · simp only [wL, h, ↓reduceIte]
          exact ⟨huv₀, fun h0 => by simp [h0] at hwt₀⟩
        · simp only [wL, h, huv₀.symm, ↓reduceIte]
          exact ⟨huv₀.symm, fun h0 => by simp [h0] at hwt₀⟩
      have hwL_ne1 : wL ≠ p 1 := by
        dsimp [wL]; split_ifs <;> [exact hp1_not.2.symm; exact hp1_not.1.symm]
      have hwL_wt : M (p 0) wL * M wL (p 0) = 2 := by
        rcases hp0 with h | h
        · simp [wL, h, hwt₀]
        · simp only [wL, h, huv₀.symm, ↓reduceIte]; linarith
      -- Right set `R`: from `Bad (p (Fin.last (m + 1)))`.
      rcases hpm with hdegR | ⟨yR, hnyR, hwyR, hnotR⟩
      · -- Branch point at right end: `R = (cartanNhd M (p (last (m+1)))).erase (p (last m).castSucc)`.
        let R := (cartanNhd M (p (Fin.last (m + 1)))).erase (p (Fin.last m).castSucc)
        have hprev_mem : p (Fin.last m).castSucc ∈ cartanNhd M (p (Fin.last (m + 1))) := by
          rw [mem_cartanNhd_iff]
          have hs := hp.2 (Fin.last m)
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs
          exact (cartanAdj_symm hM).mp hs
        have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hprev_mem, hdegR]
        have hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) := by
          calc (2 : ℤ) = ∑ _b ∈ R, (1 : ℤ) := by simp [hR_card]
            _ ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) :=
                Finset.sum_le_sum fun b hb =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2)
        exact hkill_chain p hp hsingle {wL} R
          (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨hwL_adj, hwL_ne1⟩)
          (fun b hb => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩)
          (by simp [hwL_wt]) hR_wt
      · -- Double edge at right end: `yR ≠ p (last m).castSucc` (since the last edge of `p` is single).
        have hyR_ne : yR ≠ p (Fin.last m).castSucc := by
          intro h
          have hs := (hsingle (Fin.last m)).2
          have hs1 := (hsingle (Fin.last m)).1
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs hs1
          rw [h, hs, hs1] at hwyR; norm_num at hwyR
        have hyR_adj : cartanAdj M (p (Fin.last (m + 1))) yR :=
          ⟨hnyR, fun h0 => by simp [h0] at hwyR⟩
        exact hkill_chain p hp hsingle {wL} {yR}
          (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨hwL_adj, hwL_ne1⟩)
          (fun b hb => by rw [Finset.mem_singleton.mp hb]; exact ⟨hyR_adj, hyR_ne⟩)
          (by simp [hwL_wt]) (by simp [hwyR])
  -- Now split on whether any double edge exists.
  by_cases hdouble : ∃ u v : ι, u ≠ v ∧ M u v * M v u = 2
  · obtain ⟨u, v, huv, hwt⟩ := hdouble
    obtain ⟨hdeg, huniq⟩ := hdouble_unique u v huv hwt
    right; left
    refine ⟨hdeg, ?_⟩
    rcases cartanAdj_entry_cases hM ⟨huv, fun h0 => by simp [h0] at hwt⟩ with h | h | h | h | h
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
    · exact ⟨u, v, huv, h.1, h.2, huniq⟩
    · exact ⟨v, u, huv.symm, h.2, h.1, fun i j hij hw => (huniq i j hij hw).symm⟩
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
    · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
  · -- No double edge. Every adjacent pair is `(-1, -1)`.
    push Not at hdouble
    have hsingle_all : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1 := fun i j hij => by
      have hle2 := hno3 i j hij
      have hne2 := hdouble i j hij
      omega
    have hsingle_adj : ∀ i j : ι, cartanAdj M i j → M i j = -1 ∧ M j i = -1 := fun i j hadj => by
      have hle1 := hsingle_all i j hadj.1
      rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
      · exact h
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    by_cases hbranch : ∃ c : ι, (cartanNhd M c).card = 3
    · obtain ⟨c, hc⟩ := hbranch
      right; right
      refine ⟨hsingle_all, c, hc, fun x hx => ?_⟩
      have hle3 := card_cartanNhd_le_three hM x
      suffices hne3 : (cartanNhd M x).card ≠ 3 by omega
      intro hx3
      -- Two distinct branch points `c ≠ x`: kill with `hkill_chain`.
      obtain ⟨m, p, hp_inj, hp0, hpm, hstep⟩ :=
        exists_simplePath_of_reflTransGen (reflTransGen_cartanAdj_of_isIndecomposable hI c x)
      rcases m with _ | m
      · exact hx (hpm.symm.trans hp0)
      · let L := (cartanNhd M (p 0)).erase (p 1)
        let R := (cartanNhd M (p (Fin.last (m + 1)))).erase (p (Fin.last m).castSucc)
        have h1_mem : p 1 ∈ cartanNhd M (p 0) := mem_cartanNhd_iff.mpr (hstep 0)
        have hprev_mem : p (Fin.last m).castSucc ∈ cartanNhd M (p (Fin.last (m + 1))) := by
          rw [mem_cartanNhd_iff]
          have hs := hstep (Fin.last m)
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [h1] at hs; exact (cartanAdj_symm hM).mp hs
        have hL_card : L.card = 2 := by rw [Finset.card_erase_of_mem h1_mem, hp0, hc]
        have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hprev_mem, hpm, hx3]
        have hL_wt : 2 ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) := by
          calc (2 : ℤ) = ∑ _a ∈ L, (1 : ℤ) := by simp [hL_card]
            _ ≤ ∑ a ∈ L, M (p 0) a * M a (p 0) :=
                Finset.sum_le_sum fun a ha =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp ha).2)
        have hR_wt : 2 ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) := by
          calc (2 : ℤ) = ∑ _b ∈ R, (1 : ℤ) := by simp [hR_card]
            _ ≤ ∑ b ∈ R, M (p (Fin.last (m + 1))) b * M b (p (Fin.last (m + 1))) :=
                Finset.sum_le_sum fun b hb =>
                  cartanAdj_weight_pos hM (mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2)
        exact hkill_chain p ⟨hp_inj, hstep⟩ (fun t => hsingle_adj _ _ (hstep t)) L R
          (fun a ha => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩)
          (fun b hb => ⟨mem_cartanNhd_iff.mp (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩)
          hL_wt hR_wt
    · push Not at hbranch
      left
      exact ⟨fun x => by have := card_cartanNhd_le_three hM x; have := hbranch x; omega,
        hsingle_all⟩

/-- Every nonempty connected finite-type Cartan matrix has a vertex of degree `≤ 1`. -/
lemma exists_deg_le_one [Nonempty ι] (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    ∃ v₀ : ι, (cartanNhd M v₀).card ≤ 1 := by
  by_cases hsub : Subsingleton ι
  · obtain ⟨v₀⟩ := ‹Nonempty ι›
    refine ⟨v₀, ?_⟩
    have hemp : cartanNhd M v₀ = ∅ := by
      ext u; simp [mem_cartanNhd_iff, cartanAdj, Subsingleton.elim v₀ u]
    simp [hemp]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨i, j, hij, hMij, huniq⟩ := hM.exists_ne_and_apply_ne_zero_and hI
    refine ⟨i, ?_⟩
    have hsub : cartanNhd M i ⊆ {j} := fun k hk => by
      rw [Finset.mem_singleton]
      have hadj := mem_cartanNhd_iff.mp hk
      exact huniq k hadj.1.symm hadj.2
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper: decompose a branch `C_u := {x | ReachAvoiding M c u x}` at a vertex `c` into a path
starting at `u`, when every vertex outside `c` has degree `≤ 2`. -/
private lemma exists_branch_path (hM : M.IsFiniteCartan)
    {c u : ι} (hu : cartanAdj M c u)
    (hdeg : ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) :
    ∃ (len : ℕ) (hlen : 1 ≤ len) (f : Fin len ≃ {x : ι // ReachAvoiding M c u x}),
      (f ⟨0, hlen⟩).1 = u ∧
      ∀ i j : Fin len, cartanAdj M (f i).1 (f j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  classical
  let B := {x : ι // ReachAvoiding M c u x}
  let MB : Matrix B B ℤ := M.submatrix Subtype.val Subtype.val
  have hMB : MB.IsFiniteCartan := hM.submatrix Subtype.val_injective
  have hu_mem : ReachAvoiding M c u u := ReflTransGen.refl
  have hB_ne : ∀ x : B, x.1 ≠ c := fun ⟨x, hx⟩ => by
    induction hx with
    | refl => exact hu.1.symm
    | tail _ hbc _ => exact hbc.2.1
  have hIB : MB.IsIndecomposable := by
    rw [isIndecomposable_iff_reflTransGen]
    have hto : ∀ x : B, ReflTransGen (fun a b : B => MB a b ≠ 0) ⟨u, hu_mem⟩ x := by
      rintro ⟨x, hx⟩
      induction hx with
      | refl => exact ReflTransGen.refl
      | @tail y z hyz hstep ih =>
        exact ih.tail hstep.2.2.2
    have hsym : ∀ a b : B, MB a b ≠ 0 → MB b a ≠ 0 := fun a b h =>
      (not_iff_not.mpr (hMB.zero_comm a b)).mp h
    intro a b
    exact (reflTransGen_symm hsym (hto a)).trans (hto b)
  have hnhd_sub : ∀ x : B, (cartanNhd MB x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (cartanNhd M x.1).erase c := by
    intro x z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    rw [Finset.mem_erase, mem_cartanNhd_iff]
    have hadj := mem_cartanNhd_iff.mp hy
    exact ⟨hB_ne y, fun h => hadj.1 (Subtype.ext h), hadj.2⟩
  have hdegB : ∀ x : B, (cartanNhd MB x).card ≤ 2 := fun x => by
    calc (cartanNhd MB x).card
        = ((cartanNhd MB x).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (Finset.card_map _).symm
      _ ≤ ((cartanNhd M x.1).erase c).card := Finset.card_le_card (hnhd_sub x)
      _ ≤ (cartanNhd M x.1).card := Finset.card_erase_le
      _ ≤ 2 := hdeg x.1 (hB_ne x)
  have hu_degB : (cartanNhd MB ⟨u, hu_mem⟩).card ≤ 1 := by
    have hc_mem : c ∈ cartanNhd M u := mem_cartanNhd_iff.mpr ((cartanAdj_symm hM).mp hu)
    have h1 : (cartanNhd MB ⟨u, hu_mem⟩).card ≤ ((cartanNhd M u).erase c).card := by
      calc (cartanNhd MB ⟨u, hu_mem⟩).card
          = ((cartanNhd MB ⟨u, hu_mem⟩).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
        _ ≤ ((cartanNhd M u).erase c).card := Finset.card_le_card (hnhd_sub ⟨u, hu_mem⟩)
    rw [Finset.card_erase_of_mem hc_mem] at h1
    have := hdeg u hu.1.symm; omega
  have hpos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨u, hu_mem⟩⟩
  obtain ⟨f, hf0, hfadj⟩ := exists_path_equiv_of_deg_le_two (Fintype.card B) rfl hMB hIB hdegB
    ⟨u, hu_mem⟩ hu_degB
  refine ⟨Fintype.card B, hpos, f, ?_, fun i j => ?_⟩
  · exact congrArg Subtype.val (hf0 hpos)
  · have hiff : cartanAdj M (f i).1 (f j).1 ↔ cartanAdj MB (f i) (f j) := by
      simp only [cartanAdj, MB, Matrix.submatrix_apply, ne_eq, Subtype.val_injective.eq_iff]
    exact hiff.trans (hfadj i j)

/-- Pure arithmetic helper for the adjacency relation of `CartanMatrix.E (r + 4)` in terms of
branch tags `(arm, index)`. -/
private lemma idxE_adj_iff (a b : ℕ) :
    (let f : ℕ → ℕ × ℕ := fun k =>
      if k = 0 then (2, 1) else if k = 1 then (1, 0)
      else if k = 2 then (2, 0) else if k = 3 then (0, 0) else (3, k - 4)
     let u := f a; let v := f b
     (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.2 = 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0 ∧ u.2 = 0) ∨
     (u.1 = v.1 ∧ u.1 ≠ 0 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2))) ↔
    ((a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) ∨
     (a = 1 ∧ b = 3) ∨ (b = 1 ∧ a = 3) ∨
     (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a)) := by
  dsimp only
  split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 400000 in
-- The proof is long and does not elaborate within the default limit.
/-- Case III of the Dynkin classification: a simply-laced connected finite-type Cartan matrix with
a unique branch point `c` of degree `3` is isomorphic to `D_n` (`n ≥ 4`), `E_6`, `E_7`, or `E_8`. -/
private lemma exists_canonical_type_branch (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable)
    (hsingle : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 1)
    {c : ι} (hc3 : (cartanNhd M c).card = 3)
    (hdeg_other : ∀ x : ι, x ≠ c → (cartanNhd M x).card ≤ 2) :
    ∃ (t : SimpleDynkinType), t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ ι, M.submatrix e e = t.cartanMatrix := by
  classical
  have hsingle_adj : ∀ i j : ι, cartanAdj M i j → M i j = -1 ∧ M j i = -1 := fun i j hadj => by
    have hle1 := hsingle i j hadj.1
    rcases cartanAdj_entry_cases hM hadj with h | h | h | h | h
    · exact h
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
    · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
  obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hnhd_eq⟩ := Finset.card_eq_three.mp hc3
  have hadj₁ : cartanAdj M c u₁ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  have hadj₂ : cartanAdj M c u₂ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  have hadj₃ : cartanAdj M c u₃ := mem_cartanNhd_iff.mp (hnhd_eq ▸ by simp)
  obtain ⟨l₁, hl₁, f₁, hf₁0, hf₁_adj⟩ := exists_branch_path hM hadj₁ hdeg_other
  obtain ⟨l₂, hl₂, f₂, hf₂0, hf₂_adj⟩ := exists_branch_path hM hadj₂ hdeg_other
  obtain ⟨l₃, hl₃, f₃, hf₃0, hf₃_adj⟩ := exists_branch_path hM hadj₃ hdeg_other
  have hsort : ∃ (a b d : ι) (p q r : ℕ) (hp : 1 ≤ p) (hq : p ≤ q) (hr : q ≤ r)
      (ga : Fin p ≃ {x : ι // ReachAvoiding M c a x})
      (gb : Fin q ≃ {x : ι // ReachAvoiding M c b x})
      (gd : Fin r ≃ {x : ι // ReachAvoiding M c d x}),
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ cartanNhd M c = {a, b, d} ∧
      (ga ⟨0, by omega⟩).1 = a ∧ (gb ⟨0, by omega⟩).1 = b ∧ (gd ⟨0, by omega⟩).1 = d ∧
      (∀ i j, cartanAdj M (ga i).1 (ga j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ i j, cartanAdj M (gb i).1 (gb j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ i j, cartanAdj M (gd i).1 (gd j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    rcases le_total l₁ l₂ with h12 | h21
    · rcases le_total l₂ l₃ with h23 | h32
      · exact ⟨u₁, u₂, u₃, l₁, l₂, l₃, hl₁, h12, h23, f₁, f₂, f₃, hu₁₂, hu₁₃, hu₂₃, hnhd_eq,
          hf₁0, hf₂0, hf₃0, hf₁_adj, hf₂_adj, hf₃_adj⟩
      · rcases le_total l₁ l₃ with h13 | h31
        · exact ⟨u₁, u₃, u₂, l₁, l₃, l₂, hl₁, h13, h32, f₁, f₃, f₂, hu₁₃, hu₁₂, hu₂₃.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₁0, hf₃0, hf₂0, hf₁_adj, hf₃_adj, hf₂_adj⟩
        · exact ⟨u₃, u₁, u₂, l₃, l₁, l₂, hl₃, h31, h12, f₃, f₁, f₂, hu₁₃.symm, hu₂₃.symm, hu₁₂,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₃0, hf₁0, hf₂0, hf₃_adj, hf₁_adj, hf₂_adj⟩
    · rcases le_total l₁ l₃ with h13 | h31
      · exact ⟨u₂, u₁, u₃, l₂, l₁, l₃, hl₂, h21, h13, f₂, f₁, f₃, hu₁₂.symm, hu₂₃, hu₁₃,
          by rw [hnhd_eq]; ext x; simp; tauto, hf₂0, hf₁0, hf₃0, hf₂_adj, hf₁_adj, hf₃_adj⟩
      · rcases le_total l₂ l₃ with h23 | h32
        · exact ⟨u₂, u₃, u₁, l₂, l₃, l₁, hl₂, h23, h31, f₂, f₃, f₁, hu₂₃, hu₁₂.symm, hu₁₃.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₂0, hf₃0, hf₁0, hf₂_adj, hf₃_adj, hf₁_adj⟩
        · exact ⟨u₃, u₂, u₁, l₃, l₂, l₁, hl₃, h32, h21, f₃, f₂, f₁, hu₂₃.symm, hu₁₃.symm, hu₁₂.symm,
            by rw [hnhd_eq]; ext x; simp; tauto, hf₃0, hf₂0, hf₁0, hf₃_adj, hf₂_adj, hf₁_adj⟩
  obtain ⟨a, b, d, p, q, r, hp1, hpq, hqr, ga, gb, gd, hab, had, hbd, hnhd_abd,
    hga0, hgb0, hgd0, hga_adj, hgb_adj, hgd_adj⟩ := hsort
  have hadja : cartanAdj M c a := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hadjb : cartanAdj M c b := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hadjd : cartanAdj M c d := mem_cartanNhd_iff.mp (hnhd_abd ▸ by simp)
  have hdisj_ab : ∀ i j, (ga i).1 ≠ (gb j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjb hab (ga i).2 (h ▸ (gb j).2)
  have hdisj_ad : ∀ i j, (ga i).1 ≠ (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjd had (ga i).2 (h ▸ (gd j).2)
  have hdisj_bd : ∀ i j, (gb i).1 ≠ (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadjb hadjd hbd (gb i).2 (h ▸ (gd j).2)
  have hne_c_a : ∀ i, (ga i).1 ≠ c := fun i => by
    rcases ga i with ⟨x, hx⟩
    induction hx with | refl => exact hadja.1.symm | tail _ h _ => exact h.2.1
  have hne_c_b : ∀ i, (gb i).1 ≠ c := fun i => by
    rcases gb i with ⟨x, hx⟩
    induction hx with | refl => exact hadjb.1.symm | tail _ h _ => exact h.2.1
  have hne_c_d : ∀ i, (gd i).1 ≠ c := fun i => by
    rcases gd i with ⟨x, hx⟩
    induction hx with | refl => exact hadjd.1.symm | tail _ h _ => exact h.2.1
  have hno_edge_ab : ∀ i j, ¬ cartanAdj M (ga i).1 (gb j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjb hab
      ((ga i).2.tail ⟨hne_c_a i, hne_c_b j, h⟩) (gb j).2
  have hno_edge_ad : ∀ i j, ¬ cartanAdj M (ga i).1 (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadja hadjd had
      ((ga i).2.tail ⟨hne_c_a i, hne_c_d j, h⟩) (gd j).2
  have hno_edge_bd : ∀ i j, ¬ cartanAdj M (gb i).1 (gd j).1 := fun i j h =>
    not_reachAvoiding_both hM hadjb hadjd hbd
      ((gb i).2.tail ⟨hne_c_b i, hne_c_d j, h⟩) (gd j).2
  have hc_adj_a : ∀ i : Fin p, cartanAdj M c (ga i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact congrArg Fin.val (ga.injective (Subtype.ext (h.trans hga0.symm)))
      · exact absurd (h.trans hgb0.symm) (hdisj_ab i ⟨0, by omega⟩)
      · exact absurd (h.trans hgd0.symm) (hdisj_ad i ⟨0, by omega⟩)
    · intro h; left; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hga0]
  have hc_adj_b : ∀ i : Fin q, cartanAdj M c (gb i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (h.trans hga0.symm).symm (hdisj_ab ⟨0, by omega⟩ i)
      · exact congrArg Fin.val (gb.injective (Subtype.ext (h.trans hgb0.symm)))
      · exact absurd (h.trans hgd0.symm) (hdisj_bd i ⟨0, by omega⟩)
    · intro h; right; left; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hgb0]
  have hc_adj_d : ∀ i : Fin r, cartanAdj M c (gd i).1 ↔ i.val = 0 := fun i => by
    rw [← mem_cartanNhd_iff, hnhd_abd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (h.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ i)
      · exact absurd (h.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ i)
      · exact congrArg Fin.val (gd.injective (Subtype.ext (h.trans hgd0.symm)))
    · intro h; right; right; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hgd0]
  have hcover : ∀ x : ι, x = c ∨ (∃ i, (ga i).1 = x) ∨ (∃ i, (gb i).1 = x) ∨ (∃ i, (gd i).1 = x) := by
    intro x
    by_cases hxc : x = c
    · exact Or.inl hxc
    · obtain ⟨u, hu_nhd, hreach⟩ := exists_nhd_reachAvoiding hI hxc
      rw [hnhd_abd] at hu_nhd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_nhd
      rcases hu_nhd with rfl | rfl | rfl
      · right; left; exact ⟨ga.symm ⟨x, hreach⟩, congrArg Subtype.val (ga.apply_symm_apply _)⟩
      · right; right; left; exact ⟨gb.symm ⟨x, hreach⟩, congrArg Subtype.val (gb.apply_symm_apply _)⟩
      · right; right; right; exact ⟨gd.symm ⟨x, hreach⟩, congrArg Subtype.val (gd.apply_symm_apply _)⟩
  have hM_eq : ∀ x y : ι, M x y = if x = y then 2 else if cartanAdj M x y then -1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hM.diag]
    · simp only [hxy, ↓reduceIte]
      by_cases hadj : cartanAdj M x y
      · rw [ite_eq_left_iff.mpr (fun h => absurd hadj h)]
        exact (hsingle_adj x y hadj).1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hadj)]
        by_contra hne0; exact hadj ⟨hxy, hne0⟩
  have hM_le_neg1 : ∀ x y : ι, cartanAdj M x y → M x y ≤ -1 := fun x y h =>
    cartanAdj_entry_le_neg_one hM h
  let treeMap : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ι
    | Sum.inl () => c
    | Sum.inr (Sum.inl i) => (ga i).1
    | Sum.inr (Sum.inr (Sum.inl i)) => (gb i).1
    | Sum.inr (Sum.inr (Sum.inr i)) => (gd i).1
  have htreeMap_inj : Injective treeMap := by
    rintro (⟨⟩ | i | i | i) (⟨⟩ | j | j | j) h
    all_goals first
      | rfl
      | exact absurd h.symm (hne_c_a _)
      | exact absurd h.symm (hne_c_b _)
      | exact absurd h.symm (hne_c_d _)
      | exact absurd h (hne_c_a _)
      | exact absurd h (hne_c_b _)
      | exact absurd h (hne_c_d _)
      | exact absurd h (hdisj_ab _ _)
      | exact absurd h.symm (hdisj_ab _ _)
      | exact absurd h (hdisj_ad _ _)
      | exact absurd h.symm (hdisj_ad _ _)
      | exact absurd h (hdisj_bd _ _)
      | exact absurd h.symm (hdisj_bd _ _)
      | exact congrArg (Sum.inr ∘ Sum.inl) (ga.injective (Subtype.ext h))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (gb.injective (Subtype.ext h))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (gd.injective (Subtype.ext h))
  -- Rule out `p ≥ 2` (`Ẽ_6`):
  have hp_eq_one : p = 1 := by
    by_contra hp2
    have h2p : 2 ≤ p := by omega
    let idx : Fin 7 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
      match t.val with
      | 0 => Sum.inl ()
      | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
      | 2 => Sum.inr (Sum.inl ⟨1, by omega⟩)
      | 3 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
      | 4 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
      | 5 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
      | _ => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
    let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
      | Sum.inl () => 0
      | Sum.inr (Sum.inl j) => 1 + j.val
      | Sum.inr (Sum.inr (Sum.inl j)) => 3 + j.val
      | Sum.inr (Sum.inr (Sum.inr j)) => 5 + j.val
    have hinv : ∀ t : Fin 7, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
    let f : Fin 7 → ι := treeMap ∘ idx
    have hf : Injective f := htreeMap_inj.comp fun i j hij =>
      Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
    let w : Fin 7 → ℤ := ![3, 2, 1, 2, 1, 2, 1]
    apply hM.no_simplyLaced_subdiagram (by omega : 0 < 7) f hf w (fun t => by fin_cases t <;> decide)
    intro t
    have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
    have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
    have ha01 : M (ga ⟨0, by omega⟩).1 (ga ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hga_adj _ _).mpr (Or.inl rfl))
    have ha10 : M (ga ⟨1, by omega⟩).1 (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hga_adj _ _).mpr (Or.inr rfl))
    have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
    have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
    have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
    have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
    have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
    have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
    have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
    have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
    have hsub_sum : ∀ (S : Finset (Fin 7)),
        (∀ s ∈ S, M (f t) (f s) ≤ -1) →
        ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
      fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
        (fun s _ _ => by fin_cases s <;> decide)
    fin_cases t
    · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 3, 5} : Finset (Fin 7)), w s)
        (hsub_sum {1, 3, 5} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0, 2} : Finset (Fin 7)), w s)
        (hsub_sum {0, 2} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({1} : Finset (Fin 7)), w s)
        (hsub_sum {1} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha10)
    · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({0, 4} : Finset (Fin 7)), w s)
        (hsub_sum {0, 4} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({3} : Finset (Fin 7)), w s)
        (hsub_sum {3} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb10)
    · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({0, 6} : Finset (Fin 7)), w s)
        (hsub_sum {0, 6} fun s hs => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
    · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5} : Finset (Fin 7)), w s)
        (hsub_sum {5} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd10)
  -- Now `p = 1`. Split on `q = 1` (`D (r + 3)`) vs `q ≥ 2` (`E_6`, `E_7`, `E_8`).
  by_cases hq1 : q = 1
  · let toF : Fin (r + 3) → ι := fun i =>
      if h1 : i.val < r then (gd ⟨r - 1 - i.val, by omega⟩).1
      else if i.val = r then c
      else if i.val = r + 1 then a
      else b
    have htoF_inj : Injective toF := by
      intro i j hij
      dsimp only [toF] at hij
      split_ifs at hij with h1 h2 h3 h4 h5 h6 h7 h8 h9
      · have := congrArg Fin.val (gd.injective (Subtype.ext hij)); dsimp at this
        exact Fin.ext (by omega)
      · exact absurd hij (hne_c_d _)
      · exact absurd (hij.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ _)
      · exact absurd (hij.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ _)
      · exact absurd hij.symm (hne_c_d _)
      · exact Fin.ext (by omega)
      · exact absurd hij hadja.1
      · exact absurd hij hadjb.1
      · exact absurd (hij.symm.trans hga0.symm).symm (hdisj_ad ⟨0, by omega⟩ _)
      · exact absurd hij.symm hadja.1
      · exact Fin.ext (by omega)
      · exact absurd hij hab
      · exact absurd (hij.symm.trans hgb0.symm).symm (hdisj_bd ⟨0, by omega⟩ _)
      · exact absurd hij.symm hadjb.1
      · exact absurd hij hab.symm
      · exact Fin.ext (by omega)
    have htoF_surj : Function.Surjective toF := by
      intro x
      rcases hcover x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨⟨r, by omega⟩, by simp [toF]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0, hga0]
        exact ⟨⟨r + 1, by omega⟩, by simp [toF]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0, hgb0]
        exact ⟨⟨r + 2, by omega⟩, by simp [toF]⟩
      · refine ⟨⟨r - 1 - i.val, by omega⟩, ?_⟩
        have hlt : r - 1 - i.val < r := by omega
        simp only [toF, hlt, ↓reduceDIte]
        congr 2; ext; dsimp; omega
    let eD : Fin (r + 3) ≃ ι := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
    refine ⟨SimpleDynkinType.D (r + 3), show 4 ≤ r + 3 by omega, eD, ?_⟩
    change M.submatrix eD eD = CartanMatrix.DBourbaki (r + 3)
    ext i j
    change M (toF i) (toF j) = CartanMatrix.DBourbaki (r + 3) i j
    simp only [CartanMatrix.DBourbaki, Matrix.of_apply]
    rw [hM_eq]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : toF i ≠ toF j := fun h => hij (htoF_inj h)
      simp only [hij, hne, ↓reduceIte]
      have hadj_iff : cartanAdj M (toF i) (toF j) ↔
          (i.val + 1 = j.val ∧ j.val + 2 < r + 3) ∨
          (j.val + 1 = i.val ∧ i.val + 2 < r + 3) ∨
          (i.val + 3 = r + 3 ∧ (j.val + 2 = r + 3 ∨ j.val + 1 = r + 3)) ∨
          (j.val + 3 = r + 3 ∧ (i.val + 2 = r + 3 ∨ i.val + 1 = r + 3)) := by
        dsimp only [toF]
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
        · rw [hgd_adj]; dsimp; omega
        · rw [cartanAdj_symm hM, hc_adj_d]; dsimp; omega
        · rw [← hga0]; exact ⟨fun h => absurd h (fun h' => hno_edge_ad _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · rw [← hgb0]; exact ⟨fun h => absurd h (fun h' => hno_edge_bd _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · rw [hc_adj_d]; dsimp; omega
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => hadja⟩
        · exact ⟨fun _ => by omega, fun _ => hadjb⟩
        · rw [← hga0]; exact ⟨fun h => absurd h (hno_edge_ad _ _), fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => (cartanAdj_symm hM).mp hadja⟩
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
        · rw [← hga0, ← hgb0]; exact ⟨fun h => absurd h (hno_edge_ab _ _), fun h => by omega⟩
        · rw [← hgb0]; exact ⟨fun h => absurd h (hno_edge_bd _ _), fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => (cartanAdj_symm hM).mp hadjb⟩
        · rw [← hgb0, ← hga0]; exact ⟨fun h => absurd h (fun h' => hno_edge_ab _ _ ((cartanAdj_symm hM).mp h')),
            fun h => by omega⟩
        · exact ⟨fun h => absurd h cartanAdj_irrefl, fun h => by omega⟩
      have hle2 : ¬ r + 3 ≤ 2 := by omega
      simp only [hle2, ↓reduceIte]
      by_cases hcond : cartanAdj M (toF i) (toF j)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hcond' := hadj_iff.mp hcond
        split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        have hnot := mt hadj_iff.mpr hcond
        split_ifs
        all_goals first | rfl | (exfalso; apply hnot; omega)
  · -- `p = 1`, `2 ≤ q ≤ r`.
    -- Rule out `q ≥ 3` (`Ẽ_7`):
    have hq_eq_two : q = 2 := by
      by_contra hq3
      have h3q : 3 ≤ q := by omega
      let idx : Fin 8 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
        match t.val with
        | 0 => Sum.inl ()
        | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | 2 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
        | 3 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
        | 4 => Sum.inr (Sum.inr (Sum.inl ⟨2, by omega⟩))
        | 5 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
        | 6 => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
        | _ => Sum.inr (Sum.inr (Sum.inr ⟨2, by omega⟩))
      let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl j)) => 2 + j.val
        | Sum.inr (Sum.inr (Sum.inr j)) => 5 + j.val
      have hinv : ∀ t : Fin 8, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
      let f : Fin 8 → ι := treeMap ∘ idx
      have hf : Injective f := htreeMap_inj.comp fun i j hij =>
        Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
      let w : Fin 8 → ℤ := ![4, 2, 3, 2, 1, 3, 2, 1]
      apply hM.no_simplyLaced_subdiagram (by omega : 0 < 8) f hf w (fun t => by fin_cases t <;> decide)
      intro t
      have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
      have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
      have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
      have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
      have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hb12 : M (gb ⟨1, by omega⟩).1 (gb ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb21 : M (gb ⟨2, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
      have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
      have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd12 : M (gd ⟨1, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd21 : M (gd ⟨2, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hsub_sum : ∀ (S : Finset (Fin 8)),
          (∀ s ∈ S, M (f t) (f s) ≤ -1) →
          ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
        fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
          (fun s _ _ => by fin_cases s <;> decide)
      fin_cases t
      · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 2, 5} : Finset (Fin 8)), w s)
          (hsub_sum {1, 2, 5} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0} : Finset (Fin 8)), w s)
          (hsub_sum {0} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha0')
      · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({0, 3} : Finset (Fin 8)), w s)
          (hsub_sum {0, 3} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({2, 4} : Finset (Fin 8)), w s)
          (hsub_sum {2, 4} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({3} : Finset (Fin 8)), w s)
          (hsub_sum {3} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb21)
      · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({0, 6} : Finset (Fin 8)), w s)
          (hsub_sum {0, 6} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5, 7} : Finset (Fin 8)), w s)
          (hsub_sum {5, 7} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 7 : ℤ) ≤ ∑ s ∈ ({6} : Finset (Fin 8)), w s)
          (hsub_sum {6} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd21)
    -- Rule out `r ≥ 5` (`Ẽ_8`):
    have hr_le_four : r ≤ 4 := by
      by_contra hr5
      have h5r : 5 ≤ r := by omega
      let idx : Fin 9 → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun t =>
        match t.val with
        | 0 => Sum.inl ()
        | 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | 2 => Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
        | 3 => Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
        | 4 => Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
        | 5 => Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))
        | 6 => Sum.inr (Sum.inr (Sum.inr ⟨2, by omega⟩))
        | 7 => Sum.inr (Sum.inr (Sum.inr ⟨3, by omega⟩))
        | _ => Sum.inr (Sum.inr (Sum.inr ⟨4, by omega⟩))
      let inv : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl j)) => 2 + j.val
        | Sum.inr (Sum.inr (Sum.inr j)) => 4 + j.val
      have hinv : ∀ t : Fin 9, inv (idx t) = t.val := fun t => by fin_cases t <;> rfl
      let f : Fin 9 → ι := treeMap ∘ idx
      have hf : Injective f := htreeMap_inj.comp fun i j hij =>
        Fin.ext ((hinv i).symm.trans ((congrArg inv hij).trans (hinv j)))
      let w : Fin 9 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      apply hM.no_simplyLaced_subdiagram (by omega : 0 < 9) f hf w (fun t => by fin_cases t <;> decide)
      intro t
      have ha0 : M c (ga ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_a _).mpr rfl)
      have ha0' : M (ga ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_a _).mpr rfl))
      have hb0 : M c (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_b _).mpr rfl)
      have hb0' : M (gb ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_b _).mpr rfl))
      have hb01 : M (gb ⟨0, by omega⟩).1 (gb ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inl rfl))
      have hb10 : M (gb ⟨1, by omega⟩).1 (gb ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgb_adj _ _).mpr (Or.inr rfl))
      have hd0 : M c (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hc_adj_d _).mpr rfl)
      have hd0' : M (gd ⟨0, by omega⟩).1 c ≤ -1 := hM_le_neg1 _ _ ((cartanAdj_symm hM).mp ((hc_adj_d _).mpr rfl))
      have hd01 : M (gd ⟨0, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd10 : M (gd ⟨1, by omega⟩).1 (gd ⟨0, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd12 : M (gd ⟨1, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd21 : M (gd ⟨2, by omega⟩).1 (gd ⟨1, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd23 : M (gd ⟨2, by omega⟩).1 (gd ⟨3, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd32 : M (gd ⟨3, by omega⟩).1 (gd ⟨2, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hd34 : M (gd ⟨3, by omega⟩).1 (gd ⟨4, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inl rfl))
      have hd43 : M (gd ⟨4, by omega⟩).1 (gd ⟨3, by omega⟩).1 ≤ -1 := hM_le_neg1 _ _ ((hgd_adj _ _).mpr (Or.inr rfl))
      have hsub_sum : ∀ (S : Finset (Fin 9)),
          (∀ s ∈ S, M (f t) (f s) ≤ -1) →
          ∑ s ∈ S, w s ≤ ∑ s ∈ Finset.univ.filter (fun s => M (f t) (f s) ≤ -1), w s :=
        fun S hS => Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS s hs⟩)
          (fun s _ _ => by fin_cases s <;> decide)
      fin_cases t
      · exact le_trans (by simp [w] : (2 * w 0 : ℤ) ≤ ∑ s ∈ ({1, 2, 4} : Finset (Fin 9)), w s)
          (hsub_sum {1, 2, 4} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 1 : ℤ) ≤ ∑ s ∈ ({0} : Finset (Fin 9)), w s)
          (hsub_sum {0} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ha0')
      · exact le_trans (by simp [w] : (2 * w 2 : ℤ) ≤ ∑ s ∈ ({0, 3} : Finset (Fin 9)), w s)
          (hsub_sum {0, 3} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 3 : ℤ) ≤ ∑ s ∈ ({2} : Finset (Fin 9)), w s)
          (hsub_sum {2} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hb10)
      · exact le_trans (by simp [w] : (2 * w 4 : ℤ) ≤ ∑ s ∈ ({0, 5} : Finset (Fin 9)), w s)
          (hsub_sum {0, 5} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 5 : ℤ) ≤ ∑ s ∈ ({4, 6} : Finset (Fin 9)), w s)
          (hsub_sum {4, 6} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 6 : ℤ) ≤ ∑ s ∈ ({5, 7} : Finset (Fin 9)), w s)
          (hsub_sum {5, 7} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 7 : ℤ) ≤ ∑ s ∈ ({6, 8} : Finset (Fin 9)), w s)
          (hsub_sum {6, 8} fun s hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption)
      · exact le_trans (by simp [w] : (2 * w 8 : ℤ) ≤ ∑ s ∈ ({7} : Finset (Fin 9)), w s)
          (hsub_sum {7} fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hd43)
    -- Now `p = 1`, `q = 2`, `r ∈ {2, 3, 4}`. Build `eE : Fin (r + 4) ≃ ι` matching `CartanMatrix.E (r + 4)`.
    let idxE : Fin (r + 4) → Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r := fun i =>
      if i.val = 0 then Sum.inr (Sum.inr (Sum.inl ⟨1, by omega⟩))
      else if i.val = 1 then Sum.inr (Sum.inl ⟨0, by omega⟩)
      else if i.val = 2 then Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
      else if i.val = 3 then Sum.inl ()
      else Sum.inr (Sum.inr (Sum.inr ⟨i.val - 4, by omega⟩))
    let invE : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ
      | Sum.inl () => 3
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr (Sum.inl j)) => if j.val = 0 then 2 else 0
      | Sum.inr (Sum.inr (Sum.inr j)) => j.val + 4
    have hinvE : ∀ i : Fin (r + 4), invE (idxE i) = i.val := fun i => by
      dsimp only [idxE]; split_ifs <;> simp [invE] <;> omega
    let toE : Fin (r + 4) → ι := treeMap ∘ idxE
    have htoE_inj : Injective toE := htreeMap_inj.comp fun i j hij =>
      Fin.ext ((hinvE i).symm.trans ((congrArg invE hij).trans (hinvE j)))
    have htoE_surj : Function.Surjective toE := by
      intro x
      rcases hcover x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨⟨3, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0]; exact ⟨⟨1, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [this]; exact ⟨⟨2, by omega⟩, by simp [toE, idxE, treeMap]⟩
        · have : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact ⟨⟨0, by omega⟩, by simp [toE, idxE, treeMap]⟩
      · refine ⟨⟨i.val + 4, by omega⟩, ?_⟩
        have h0 : i.val + 4 ≠ 0 := by omega
        have h1 : i.val + 4 ≠ 1 := by omega
        have h2 : i.val + 4 ≠ 2 := by omega
        have h3 : i.val + 4 ≠ 3 := by omega
        simp only [toE, Function.comp_apply, idxE, h0, h1, h2, h3, ↓reduceIte, treeMap]
        exact congrArg (fun k => (gd k).1) (Fin.ext (by dsimp; omega))
    let eE : Fin (r + 4) ≃ ι := Equiv.ofBijective toE ⟨htoE_inj, htoE_surj⟩
    have hE_mat : M.submatrix eE eE = CartanMatrix.E (r + 4) := by
      ext i j
      change M (toE i) (toE j) = CartanMatrix.E (r + 4) i j
      simp only [CartanMatrix.E, Matrix.of_apply]
      rw [hM_eq]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : toE i ≠ toE j := fun h => hij (htoE_inj h)
        simp only [hij, hne, ↓reduceIte]
        let tagOf : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r → ℕ × ℕ
          | Sum.inl () => (0, 0)
          | Sum.inr (Sum.inl k) => (1, k.val)
          | Sum.inr (Sum.inr (Sum.inl k)) => (2, k.val)
          | Sum.inr (Sum.inr (Sum.inr k)) => (3, k.val)
        have htree_adj : ∀ u v : Unit ⊕ Fin p ⊕ Fin q ⊕ Fin r,
            cartanAdj M (treeMap u) (treeMap v) ↔
            ((tagOf u).1 = 0 ∧ (tagOf v).1 ≠ 0 ∧ (tagOf v).2 = 0) ∨
            ((tagOf v).1 = 0 ∧ (tagOf u).1 ≠ 0 ∧ (tagOf u).2 = 0) ∨
            ((tagOf u).1 = (tagOf v).1 ∧ (tagOf u).1 ≠ 0 ∧
              ((tagOf u).2 + 1 = (tagOf v).2 ∨ (tagOf v).2 + 1 = (tagOf u).2)) := by
          rintro (⟨⟩ | i' | i' | i') (⟨⟩ | j' | j' | j')
          all_goals dsimp only [treeMap, tagOf]
          · exact ⟨fun h => absurd h cartanAdj_irrefl, by omega⟩
          · exact (hc_adj_a j').trans (by omega)
          · exact (hc_adj_b j').trans (by omega)
          · exact (hc_adj_d j').trans (by omega)
          · exact ((cartanAdj_symm hM).trans (hc_adj_a i')).trans (by omega)
          · exact (hga_adj i' j').trans (by omega)
          · exact ⟨fun h => absurd h (hno_edge_ab i' j'), by omega⟩
          · exact ⟨fun h => absurd h (hno_edge_ad i' j'), by omega⟩
          · exact ((cartanAdj_symm hM).trans (hc_adj_b i')).trans (by omega)
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_ab j' i'), by omega⟩
          · exact (hgb_adj i' j').trans (by omega)
          · exact ⟨fun h => absurd h (hno_edge_bd i' j'), by omega⟩
          · exact ((cartanAdj_symm hM).trans (hc_adj_d i')).trans (by omega)
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_ad j' i'), by omega⟩
          · exact ⟨fun h => absurd ((cartanAdj_symm hM).mp h) (hno_edge_bd j' i'), by omega⟩
          · exact (hgd_adj i' j').trans (by omega)
        have htag_idx : ∀ k : Fin (r + 4), tagOf (idxE k) =
            (if k.val = 0 then (2, 1) else if k.val = 1 then (1, 0)
             else if k.val = 2 then (2, 0) else if k.val = 3 then (0, 0)
             else (3, k.val - 4)) := fun k => by
          dsimp only [idxE]; split_ifs <;> rfl
        have hadj_iff : cartanAdj M (toE i) (toE j) ↔
            (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
            (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
            (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val) := by
          dsimp only [toE, Function.comp_apply]
          rw [htree_adj, htag_idx i, htag_idx j]
          exact idxE_adj_iff i.val j.val
        by_cases hcond : cartanAdj M (toE i) (toE j)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
            ite_eq_left_iff.mpr (fun h => absurd (hadj_iff.mp hcond) h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
            ite_eq_right_iff.mpr (fun h => absurd (hadj_iff.mpr h) hcond)]
    have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact ⟨SimpleDynkinType.E6, trivial, eE, hE_mat⟩
    · exact ⟨SimpleDynkinType.E7, trivial, eE, hE_mat⟩
    · exact ⟨SimpleDynkinType.E8, trivial, eE, hE_mat⟩

/-- **Dynkin Classification Theorem (Existence)**: every nonempty indecomposable finite-type
Cartan matrix `M : Matrix ι ι ℤ` is simultaneously permutation-equivalent (`M.submatrix e e`) to
the Cartan matrix of a canonical simple Dynkin type `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`),
`C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `G₂`, `F₄`, `E₆`, `E₇`, or `E₈`. -/
theorem _root_.Matrix.IsFiniteCartan.exists_canonical_type [Nonempty ι]
    (hM : M.IsFiniteCartan) (hI : M.IsIndecomposable) :
    ∃ (t : SimpleDynkinType), t.IsCanonical ∧
      ∃ e : Fin t.rank ≃ ι, M.submatrix e e = t.cartanMatrix := by
  classical
  -- Step 1: Check for a triple edge (`G₂`).
  by_cases h3 : ∃ i j : ι, i ≠ j ∧ M i j * M j i = 3
  · obtain ⟨i, j, hij, hwt⟩ := h3
    -- Orient `(i, j)` so `M i j = -3, M j i = -1`.
    have horient : ∃ a b : ι, a ≠ b ∧ M a b = -3 ∧ M b a = -1 := by
      rcases cartanAdj_entry_cases hM ⟨hij, fun h0 => by simp [h0] at hwt⟩ with h | h | h | h | h
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exfalso; rw [h.1, h.2] at hwt; norm_num at hwt
      · exact ⟨i, j, hij, h.1, h.2⟩
      · exact ⟨j, i, hij.symm, h.2, h.1⟩
    obtain ⟨a, b, hab, hMab, hMba⟩ := horient
    have hother : ∀ x : ι, x ≠ a → x ≠ b → M a x = 0 ∧ M b x = 0 := by
      intro x hxa hxb
      constructor
      · by_contra hne
        have hsub : ({b, x} : Finset ι) ⊆ Finset.univ.erase a :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩)⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => M a u * M u a) hsub
          fun u hu _ => mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos a u (Finset.mem_erase.mp hu).1.symm)
            (hM.offDiag_nonpos u a (Finset.mem_erase.mp hu).1)
        rw [Finset.sum_pair hxb.symm, hMab, hMba] at hle
        have hax := cartanAdj_weight_pos hM ⟨hxa.symm, hne⟩
        linarith [hM.sum_edgeWeight_le_three a]
      · by_contra hne
        have hsub : ({a, x} : Finset ι) ⊆ Finset.univ.erase b :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ _⟩)⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => M b u * M u b) hsub
          fun u hu _ => mul_nonneg_of_nonpos_of_nonpos
            (hM.offDiag_nonpos b u (Finset.mem_erase.mp hu).1.symm)
            (hM.offDiag_nonpos u b (Finset.mem_erase.mp hu).1)
        rw [Finset.sum_pair hxa.symm, hMab, hMba] at hle
        have hbx := cartanAdj_weight_pos hM ⟨hxb.symm, hne⟩
        linarith [hM.sum_edgeWeight_le_three b]
    have hall : ∀ x : ι, x = a ∨ x = b := by
      intro x
      have hreach := reflTransGen_cartanAdj_of_isIndecomposable hI a x
      induction hreach with
      | refl => exact Or.inl rfl
      | @tail y z _ hyz ih =>
        by_contra hnot; push Not at hnot
        rcases ih with rfl | rfl
        · exact hyz.2 (hother z hnot.1 hnot.2).1
        · exact hyz.2 (hother z hnot.1 hnot.2).2
    let e : Fin 2 ≃ ι :=
      { toFun := ![a, b]
        invFun := fun x => if x = a then 0 else 1
        left_inv := fun k => by fin_cases k <;> simp [hab.symm]
        right_inv := fun x => by
          rcases hall x with rfl | rfl <;> simp [hab.symm] }
    refine ⟨SimpleDynkinType.G2, trivial, e, ?_⟩
    change M.submatrix e e = CartanMatrix.G₂
    ext r s; fin_cases r <;> fin_cases s <;>
      dsimp [e, CartanMatrix.G₂] <;> simp [hM.diag, hMab, hMba]
  -- Step 2: No triple edge. Apply `exists_unique_heavy_feature`.
  push Not at h3
  have hno3 : ∀ i j : ι, i ≠ j → M i j * M j i ≤ 2 := fun i j hij => by
    have := hM.mul_comm_le_three hij; have := h3 i j hij; omega
  rcases exists_unique_heavy_feature hM hI hno3 with
    ⟨hdeg, hsingle⟩ | ⟨hdeg, u, v, huv, hMuv, hMvu, huniq⟩ | ⟨hsingle, c, hc3, hdeg_other⟩
  · -- Case I: Simply-laced path → `A_n` (`n = card ι ≥ 1`).
    obtain ⟨v₀, hv₀⟩ := exists_deg_le_one hM hI
    obtain ⟨e, _, he_adj⟩ := exists_path_equiv_of_deg_le_two (Fintype.card ι) rfl hM hI hdeg v₀ hv₀
    refine ⟨SimpleDynkinType.A (Fintype.card ι), Fintype.card_pos, e, ?_⟩
    change M.submatrix e e = CartanMatrix.A (Fintype.card ι)
    ext i j
    simp only [Matrix.submatrix_apply, CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hM.diag]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [ite_eq_left_iff.mpr (fun h => absurd hadj h)]
        have hca := (he_adj i j).mpr hadj
        have hle1 := hsingle _ _ hca.1
        rcases cartanAdj_entry_cases hM hca with h | h | h | h | h
        · exact h.1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
        · exfalso; rw [h.1, h.2] at hle1; norm_num at hle1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hadj)]
        by_contra hne0
        exact hadj ((he_adj i j).mp ⟨fun h => hij (e.injective h), hne0⟩)
  · -- Case II: Path with unique double edge `(u, v)` (`M u v = -2, M v u = -1`) → `B_n`, `C_n`, or `F_4`.
    obtain ⟨v₀, hv₀⟩ := exists_deg_le_one hM hI
    set n := Fintype.card ι with hn_def
    obtain ⟨e₀, _, he₀_adj⟩ := exists_path_equiv_of_deg_le_two n rfl hM hI hdeg v₀ hv₀
    have hu_adj_v : cartanAdj M u v := ⟨huv, by omega⟩
    have hpos_uv : (e₀.symm u).val + 1 = (e₀.symm v).val ∨ (e₀.symm v).val + 1 = (e₀.symm u).val := by
      rw [← he₀_adj (e₀.symm u) (e₀.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hu_adj_v
    -- Orient the path `e : Fin n ≃ ι` so `e k = u` and `e (k + 1) = v` (i.e. `M (e k) (e (k+1)) = -2`).
    have horient : ∃ (e : Fin n ≃ ι) (k : ℕ) (hk : k + 1 < n),
        (∀ i j : Fin n, cartanAdj M (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        e ⟨k, by omega⟩ = u ∧ e ⟨k + 1, hk⟩ = v := by
      rcases hpos_uv with h | h
      · exact ⟨e₀, (e₀.symm u).val, by omega, he₀_adj, by simp,
          by have : (⟨(e₀.symm u).val + 1, by omega⟩ : Fin n) = e₀.symm v := Fin.ext h
             rw [this, Equiv.apply_symm_apply]⟩
      · let e₁ : Fin n ≃ ι := Fin.revPerm.trans e₀
        refine ⟨e₁, (Fin.rev (e₀.symm u)).val, ?_, ?_, ?_, ?_⟩
        · simp only [Fin.val_rev]; omega
        · intro i j
          change cartanAdj M (e₀ i.rev) (e₀ j.rev) ↔ _
          rw [he₀_adj]
          simp only [Fin.val_rev]; omega
        · simp only [e₁, Equiv.trans_apply, Fin.revPerm_apply]
          have : Fin.rev (⟨(Fin.rev (e₀.symm u)).val, by simp [Fin.val_rev]; omega⟩ : Fin n) =
              e₀.symm u := by ext; simp [Fin.val_rev]; omega
          rw [this, Equiv.apply_symm_apply]
        · simp only [e₁, Equiv.trans_apply, Fin.revPerm_apply]
          have : Fin.rev (⟨(Fin.rev (e₀.symm u)).val + 1, by simp [Fin.val_rev]; omega⟩ : Fin n) =
              e₀.symm v := by ext; simp [Fin.val_rev]; omega
          rw [this, Equiv.apply_symm_apply]
    obtain ⟨e, k, hk, he_adj, heu, hev⟩ := horient
    -- Every edge of `e` other than `(k, k + 1)` is `(-1, -1)`.
    have hsingle_e : ∀ i j : Fin n, i.val + 1 = j.val → i.val ≠ k →
        M (e i) (e j) = -1 ∧ M (e j) (e i) = -1 := by
      intro i j hij hik
      have hca : cartanAdj M (e i) (e j) := (he_adj i j).mpr (Or.inl hij)
      have hne2 : M (e i) (e j) * M (e j) (e i) ≠ 2 := by
        intro hwt2
        rcases huniq (e i) (e j) hca.1 hwt2 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hik (congrArg Fin.val (e.injective (h1.trans heu.symm)))
        · have hi_eq : i.val = k + 1 := congrArg Fin.val (e.injective (h1.trans hev.symm))
          have hj_eq : j.val = k := congrArg Fin.val (e.injective (h2.trans heu.symm))
          omega
      have hle2 := hno3 _ _ hca.1
      rcases cartanAdj_entry_cases hM hca with h | h | h | h | h
      · exact h
      · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
      · exfalso; exact hne2 (by rw [h.1, h.2]; norm_num)
      · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
      · exfalso; rw [h.1, h.2] at hle2; norm_num at hle2
    -- Now split on `k + 1 = n - 1` (`B_n`), `k = 0` (`C_n`), or interior (`F_4`).
    by_cases hright : k + 1 = n - 1
    · -- `B_n` (`n ≥ 2`).
      refine ⟨SimpleDynkinType.B n, show 2 ≤ n by omega, e, ?_⟩
      change M.submatrix e e = CartanMatrix.B n
      ext i j
      simp only [Matrix.submatrix_apply, CartanMatrix.B, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [hM.diag]
      · simp only [hij, ↓reduceIte]
        by_cases h1 : i.val + 1 = j.val
        · simp only [h1, ↓reduceIte]
          by_cases hj : j.val = n - 1
          · simp only [hj, ↓reduceIte]
            have hei : e i = u := by
              rw [show i = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (by dsimp; omega)]; exact heu
            have hej : e j = v := by
              rw [show j = ⟨k + 1, hk⟩ from Fin.ext (by dsimp; omega)]; exact hev
            rw [hei, hej]; exact hMuv
          · simp only [hj, ↓reduceIte]
            exact (hsingle_e i j h1 (by omega)).1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j.val + 1 = i.val
          · simp only [h2, ↓reduceIte]
            by_cases hi : i.val = n - 1
            · have hei : e i = v := by
                rw [show i = ⟨k + 1, hk⟩ from Fin.ext (by dsimp; omega)]; exact hev
              have hej : e j = u := by
                rw [show j = ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (by dsimp; omega)]; exact heu
              rw [hei, hej]; exact hMvu
            · exact (hsingle_e j i h2 (by omega)).2
          · simp only [h2, ↓reduceIte]
            by_contra hne0
            have := (he_adj i j).mp ⟨fun h => hij (e.injective h), hne0⟩
            exact h1 (this.resolve_right h2)
    · by_cases hleft : k = 0
      · -- `k = 0` and `k + 1 < n - 1` ⇒ `n ≥ 3`: reverse `e` to get `C_n`.
        let e' : Fin n ≃ ι := Fin.revPerm.trans e
        refine ⟨SimpleDynkinType.C n, show 3 ≤ n by omega, e', ?_⟩
        change M.submatrix e' e' = CartanMatrix.C n
        ext i j
        simp only [Matrix.submatrix_apply, CartanMatrix.C, Matrix.of_apply, e',
          Equiv.trans_apply, Fin.revPerm_apply]
        by_cases hij : i = j
        · subst hij; simp [hM.diag]
        · simp only [hij, ↓reduceIte]
          by_cases h1 : i.val + 1 = j.val
          · simp only [h1, ↓reduceIte]
            have hrev : j.rev.val + 1 = i.rev.val := by simp [Fin.val_rev]; omega
            by_cases hj : j.val = n - 1
            · have hi_eq : i.rev = ⟨k + 1, hk⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
              have hj_eq : j.rev = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
              rw [hi_eq, hj_eq, heu, hev]; exact hMvu
            · exact (hsingle_e j.rev i.rev hrev (by simp [Fin.val_rev]; omega)).2
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j.val + 1 = i.val
            · simp only [h2, ↓reduceIte]
              have hrev : i.rev.val + 1 = j.rev.val := by simp [Fin.val_rev]; omega
              by_cases hi : i.val = n - 1
              · simp only [hi, ↓reduceIte]
                have hi_eq : i.rev = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
                have hj_eq : j.rev = ⟨k + 1, hk⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
                rw [hi_eq, hj_eq, heu, hev]; exact hMuv
              · simp only [hi, ↓reduceIte]
                exact (hsingle_e i.rev j.rev hrev (by simp [Fin.val_rev]; omega)).1
            · simp only [h2, ↓reduceIte]
              by_contra hne0
              have := (he_adj i.rev j.rev).mp ⟨fun h => hij (Fin.rev_injective (e.injective h)), hne0⟩
              simp only [Fin.val_rev] at this
              omega
      · -- `k ≥ 1` and `k + 1 < n - 1`: rule out `k ≥ 2` (`no_affineF4_left`) and `k + 3 < n` (`no_affineF4_right`).
        have hk_lt2 : ¬ 2 ≤ k := fun hk2 => by
          let f : Fin 5 → ι := fun t => e ⟨k - 2 + t.val, by omega⟩
          have hf : Injective f := fun a b h => Fin.ext (by
            have := congrArg Fin.val (e.injective h); dsimp at this; omega)
          have hf_at : ∀ (t : Fin 5) (m : ℕ) (hm : m < n), k - 2 + t.val = m → f t = e ⟨m, hm⟩ :=
            fun t m hm h => congrArg e (Fin.ext h)
          apply hM.no_affineF4_left f hf
          · rw [hf_at 0 (k - 2) (by omega) (by simp), hf_at 1 (k - 1) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 1 (k - 1) (by omega) (by simp; omega), hf_at 2 k (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 2 k (by omega) (by simp; omega), hf_at 3 (k + 1) hk (by simp; omega), heu, hev]
            exact ⟨hMuv, hMvu⟩
          · rw [hf_at 3 (k + 1) hk (by simp; omega), hf_at 4 (k + 2) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k + 1, hk⟩ ⟨k + 2, by omega⟩ (by simp) (by simp)
        have hn_lt5 : ¬ k + 3 < n := fun hk3 => by
          let f : Fin 5 → ι := fun t => e ⟨k - 1 + t.val, by omega⟩
          have hf : Injective f := fun a b h => Fin.ext (by
            have := congrArg Fin.val (e.injective h); dsimp at this; omega)
          have hf_at : ∀ (t : Fin 5) (m : ℕ) (hm : m < n), k - 1 + t.val = m → f t = e ⟨m, hm⟩ :=
            fun t m hm h => congrArg e (Fin.ext h)
          apply hM.no_affineF4_right f hf
          · rw [hf_at 0 (k - 1) (by omega) (by simp), hf_at 1 k (by omega) (by simp; omega)]
            exact hsingle_e ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by simp; omega) (by simp; omega)
          · rw [hf_at 1 k (by omega) (by simp; omega), hf_at 2 (k + 1) hk (by simp; omega), heu, hev]
            exact ⟨hMuv, hMvu⟩
          · rw [hf_at 2 (k + 1) hk (by simp; omega), hf_at 3 (k + 2) (by omega) (by simp; omega)]
            exact hsingle_e ⟨k + 1, hk⟩ ⟨k + 2, by omega⟩ (by simp) (by simp)
          · rw [hf_at 3 (k + 2) (by omega) (by simp; omega), hf_at 4 (k + 3) hk3 (by simp; omega)]
            exact hsingle_e ⟨k + 2, by omega⟩ ⟨k + 3, hk3⟩ (by simp) (by dsimp; omega)
        have hk1 : k = 1 := by omega
        have hn4 : n = 4 := by omega
        subst hk1
        let e4 : Fin 4 ≃ ι := (finCongr hn4.symm).trans e
        refine ⟨SimpleDynkinType.F4, trivial, e4, ?_⟩
        change M.submatrix e4 e4 = CartanMatrix.F₄
        have h01 := hsingle_e ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
        have h23 := hsingle_e ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        have he4_at : ∀ (a : Fin 4), e4 a = e ⟨a.val, by omega⟩ := fun _ => rfl
        have hnonadj : ∀ (a b : Fin n), a.val ≠ b.val → ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
            M (e a) (e b) = 0 := fun a b hab h => by
          by_contra h0
          exact h ((he_adj a b).mp ⟨fun h' => hab (congrArg Fin.val (e.injective h')), h0⟩)
        ext i j
        simp only [Matrix.submatrix_apply, he4_at]
        fin_cases i <;> fin_cases j <;> dsimp [CartanMatrix.F₄]
        · exact hM.diag _
        · exact h01.1
        · exact hnonadj ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        · exact h01.2
        · exact hM.diag _
        · rw [heu, hev]; exact hMuv
        · exact hnonadj ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
        · rw [heu, hev]; exact hMvu
        · exact hM.diag _
        · exact h23.1
        · exact hnonadj ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
        · exact hnonadj ⟨3, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
        · exact h23.2
        · exact hM.diag _
  · -- Case III: Simply-laced tree with unique branch point `c` of degree `3` → `D_n`, `E_6`, `E_7`, `E_8`.
    exact exists_canonical_type_branch hM hI hsingle hc3 hdeg_other

end GraphStructure

end GroupScheme

end AlgebraicGeometry
