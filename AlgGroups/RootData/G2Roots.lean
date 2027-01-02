/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.RootSystem.Base
import AlgGroups.RootData.ChainPairing

/-!
# Roots of a reduced root pairing with a `G₂` base

Let `P` be a finite reduced root pairing over `ℤ` with a base `B` whose support is `{i, j}`,
where `α = P.root i` is short and `β = P.root j` is long, i.e. `⟨β, α^∨⟩ = -3`,
`⟨α, β^∨⟩ = -1` (so the Cartan matrix is that of `G₂`).  We prove

* the positive roots are exactly `α, β, α + β, 2α + β, 3α + β, 3α + 2β`
  (`RootPairing.G2.isPos_iff`);
* the values of `⟨·, α^∨⟩` on them (`coroot'_*`);
* `β, 3α + β, 3α + 2β` are the positive roots of an `A₂` subsystem (`A2_*`);
* `s_α` swaps `β` and `3α + β` and fixes `3α + 2β` (`reflection_*`).
-/

open Set RootPairing

namespace RootPairing
namespace G2

local instance (priority := low) hasUniqueDiv_of_torsionFree {X : Type*} [AddCommGroup X]
    [Module.IsTorsionFree ℤ X] : HasUniqueDiv X := .of_isTorsionFree ℤ X

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.IsTorsionFree ℤ X]
  {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]

/-- `B` is a base of `P` with support `{i, j}` (`mem_support_iff`) of type `G₂`: `i` is the short and `j` the long
simple root, `⟨β, α^∨⟩ = -3` and `⟨α, β^∨⟩ = -1`. -/
structure IsG2Base (B : P.Base) (i j : ι) : Prop where
  mem_support_iff : ∀ x, x ∈ B.support ↔ x = i ∨ x = j
  ne : i ≠ j
  pairing_long_short : P.pairing j i = -3
  pairing_short_long : P.pairing i j = -1

/-- The six positive roots of `G₂`, in terms of `α = root i`, `β = root j`. -/
def positiveRoots (α β : X) : Set X :=
  {α, β, α + β, (2 : ℕ) • α + β, (3 : ℕ) • α + β, (3 : ℕ) • α + (2 : ℕ) • β}

omit [Finite ι] [Module.IsTorsionFree ℤ X] [P.IsReduced] [P.IsCrystallographic] in
lemma coroot'_self (i : ι) : P.coroot' i (P.root i) = 2 := by simp

variable {B : P.Base} {i j : ι} (h : IsG2Base B i j)
include h

omit [Finite ι] [Module.IsTorsionFree ℤ X] [P.IsReduced] [P.IsCrystallographic] in
lemma mem_support_left : i ∈ B.support := (h.mem_support_iff i).2 (Or.inl rfl)
omit [Finite ι] [Module.IsTorsionFree ℤ X] [P.IsReduced] [P.IsCrystallographic] in
lemma mem_support_right : j ∈ B.support := (h.mem_support_iff j).2 (Or.inr rfl)

-- Spell out the original instance arguments and base witness together to retain their order.
omit h in
lemma linearIndependent_pair {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) : LinearIndependent ℤ ![P.root i, P.root j] :=
  B.linearIndependent_pair_of_ne (i := ⟨i, mem_support_left h⟩) (j := ⟨j, mem_support_right h⟩)
    (by simpa using h.ne)

omit h in
lemma linearIndependent_pair' {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) : LinearIndependent ℤ ![P.root j, P.root i] :=
  B.linearIndependent_pair_of_ne (i := ⟨j, mem_support_right h⟩) (j := ⟨i, mem_support_left h⟩)
    (by simpa using h.ne.symm)

omit h in
lemma chainTop_left_right {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) : P.chainTopCoeff i j = 3 := by
  have := B.chainTopCoeff_eq_of_ne (i := ⟨i, mem_support_left h⟩) (j := ⟨j, mem_support_right h⟩)
    (by simpa using h.ne)
  have h2 := P.algebraMap_pairingIn ℤ j i
  simp only [eq_intCast, Int.cast_id, h.pairing_long_short] at h2
  simp only at this
  omega

omit h in
lemma chainTop_right_left {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) : P.chainTopCoeff j i = 1 := by
  have := B.chainTopCoeff_eq_of_ne (i := ⟨j, mem_support_right h⟩) (j := ⟨i, mem_support_left h⟩)
    (by simpa using h.ne.symm)
  have h2 := P.algebraMap_pairingIn ℤ i j
  simp only [eq_intCast, Int.cast_id, h.pairing_short_long] at h2
  simp only at this
  omega

/-- `β + nα` is a root iff `n ≤ 3`. -/
lemma add_nsmul_left_mem_iff (n : ℕ) :
    P.root j + n • P.root i ∈ range P.root ↔ n ≤ 3 := by
  rw [P.root_add_nsmul_mem_range_iff_le_chainTopCoeff (linearIndependent_pair h), chainTop_left_right h]

/-- `α + nβ` is a root iff `n ≤ 1`. -/
lemma add_nsmul_right_mem_iff (n : ℕ) :
    P.root i + n • P.root j ∈ range P.root ↔ n ≤ 1 := by
  have := P.root_add_nsmul_mem_range_iff_le_chainTopCoeff (n := n)
    (linearIndependent_pair' h)
  rw [this, chainTop_right_left h]

omit [Finite ι] [Module.IsTorsionFree ℤ X] [P.IsReduced] [P.IsCrystallographic] in
lemma coroot'_left_right : P.coroot' i (P.root j) = -3 := by
  rw [P.root_coroot'_eq_pairing, h.pairing_long_short]
omit [Finite ι] [Module.IsTorsionFree ℤ X] [P.IsReduced] [P.IsCrystallographic] in
lemma coroot'_right_left : P.coroot' j (P.root i) = -1 := by
  rw [P.root_coroot'_eq_pairing, h.pairing_short_long]


lemma isRoot_alpha_add_beta : P.root i + P.root j ∈ range P.root := by
  simpa using (add_nsmul_right_mem_iff h 1).2 le_rfl

lemma isRoot_two_alpha_add_beta : (2 : ℕ) • P.root i + P.root j ∈ range P.root := by
  simpa [add_comm] using (add_nsmul_left_mem_iff h 2).2 (by norm_num)

lemma isRoot_three_alpha_add_beta : (3 : ℕ) • P.root i + P.root j ∈ range P.root := by
  simpa [add_comm] using (add_nsmul_left_mem_iff h 3).2 le_rfl

omit h in
lemma reflection_left_beta {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) :
    P.reflection i (P.root j) = (3 : ℕ) • P.root i + P.root j := by
  rw [P.reflection_apply, coroot'_left_right h]; simp [add_comm]; norm_cast

omit h in
lemma reflection_left_three_alpha_add_beta
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) :
    P.reflection i ((3 : ℕ) • P.root i + P.root j) = P.root j := by
  rw [P.reflection_apply]
  simp only [map_add, map_nsmul, coroot'_self, coroot'_left_right h]
  module

omit h in
lemma coroot'_left_three_alpha_two_beta {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) :
    P.coroot' i ((3 : ℕ) • P.root i + (2 : ℕ) • P.root j) = 0 := by
  simp only [map_add, map_nsmul, coroot'_self, coroot'_left_right h]
  norm_num

/-- `s_α` fixes `3α + 2β`. -/
lemma reflection_left_three_alpha_two_beta :
    P.reflection i ((3 : ℕ) • P.root i + (2 : ℕ) • P.root j) =
      (3 : ℕ) • P.root i + (2 : ℕ) • P.root j := by
  rw [P.reflection_apply, coroot'_left_three_alpha_two_beta h]; simp

lemma isRoot_three_alpha_two_beta :
    (3 : ℕ) • P.root i + (2 : ℕ) • P.root j ∈ range P.root := by
  obtain ⟨k, hk⟩ := isRoot_three_alpha_add_beta h
  refine ⟨P.reflectionPerm j k, ?_⟩
  rw [P.root_reflectionPerm, P.reflection_apply, hk]
  simp only [map_add, map_nsmul, coroot'_right_left h, coroot'_self]
  module

omit h in
lemma coroot'_left_alpha_add_beta {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) : P.coroot' i (P.root i + P.root j) = -1 := by
  simp only [map_add, coroot'_self, coroot'_left_right h]; norm_num

omit h in
lemma coroot'_left_two_alpha_add_beta {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) :
    P.coroot' i ((2 : ℕ) • P.root i + P.root j) = 1 := by
  simp only [map_add, map_nsmul, coroot'_self, coroot'_left_right h]; norm_num

omit h in
lemma coroot'_left_three_alpha_add_beta {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] {P : RootPairing ι ℤ X Y} [P.IsReduced] [P.IsCrystallographic]
    {B : P.Base} {i j : ι} (h : IsG2Base B i j) :
    P.coroot' i ((3 : ℕ) • P.root i + P.root j) = 3 := by
  simp only [map_add, map_nsmul, coroot'_self, coroot'_left_right h]; norm_num

/-- Every positive root of `B` lies in the list of the six positive roots of `G₂`. -/
lemma root_mem_positiveRoots_of_isPos {k : ι} (hk : B.IsPos k) :
    P.root k ∈ positiveRoots (P.root i) (P.root j) := by
  refine hk.induction_on_add (p := fun k => P.root k ∈ positiveRoots (P.root i) (P.root j))
    ?_ ?_
  · intro k hk
    rcases (h.mem_support_iff k).1 hk with rfl | rfl
    · simp [positiveRoots]
    · simp [positiveRoots]
  · intro a s k hk hp hs
    have hαβ := isRoot_alpha_add_beta h
    have hnot : ∀ v, v ∉ range P.root → P.root k ≠ v := by
      intro v hv hkv; exact hv ⟨k, hkv⟩
    have n2 : ∀ x, x ∈ range P.root → (2 : ℕ) • x ∉ range P.root := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact P.nsmul_notMem_range_root
    have n3 : ∀ x, x ∈ range P.root → (3 : ℕ) • x ∉ range P.root := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact P.nsmul_notMem_range_root
    have a2 := (add_nsmul_left_mem_iff h 4)
    have b2 := (add_nsmul_right_mem_iff h 2)
    simp only [positiveRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    rcases (h.mem_support_iff s).1 hs with hs | hs
    · -- add α
      rw [hs] at hk
      rcases hp with hp | hp | hp | hp | hp | hp <;> rw [hp] at hk
      · exfalso
        have : P.root k = (2 : ℕ) • P.root i := by rw [hk]; module
        exact n2 _ (mem_range_self i) (this ▸ mem_range_self k)
      · right; right; left; rw [hk]; module
      · right; right; right; left; rw [hk]; module
      · right; right; right; right; left; rw [hk]; module
      · exfalso
        have : P.root k = P.root j + (4 : ℕ) • P.root i := by
          rw [hk]; module
        exact (by omega : ¬ (4 : ℕ) ≤ 3) (a2.1 (this ▸ mem_range_self k))
      · exfalso
        have : P.root k = (2 : ℕ) • ((2 : ℕ) • P.root i + P.root j) := by
          rw [hk]; module
        exact n2 _ (isRoot_two_alpha_add_beta h) (this ▸ mem_range_self k)
    · rw [hs] at hk
      rcases hp with hp | hp | hp | hp | hp | hp <;> rw [hp] at hk
      · right; right; left; exact hk
      · exfalso
        have : P.root k = (2 : ℕ) • P.root j := by rw [hk]; module
        exact n2 _ (mem_range_self j) (this ▸ mem_range_self k)
      · exfalso
        have : P.root k = P.root i + (2 : ℕ) • P.root j := by
          rw [hk]; module
        exact (by omega : ¬ (2 : ℕ) ≤ 1) (b2.1 (this ▸ mem_range_self k))
      · exfalso
        have : P.root k = (2 : ℕ) • (P.root i + P.root j) := by
          rw [hk]; module
        exact n2 _ hαβ (this ▸ mem_range_self k)
      · right; right; right; right; right; rw [hk]; module
      · exfalso
        have : P.root k = (3 : ℕ) • (P.root i + P.root j) := by
          rw [hk]; module
        exact n3 _ hαβ (this ▸ mem_range_self k)


/-- Comparing coefficients with respect to `α, β`. -/
lemma coeff_eq {a b c d : ℤ}
    (e : a • P.root i + b • P.root j = c • P.root i + d • P.root j) : a = c ∧ b = d := by
  have := (LinearIndependent.pair_iff.1 (linearIndependent_pair h)) (a - c) (b - d) (by
    have : (a - c) • P.root i + (b - d) • P.root j =
        (a • P.root i + b • P.root j) - (c • P.root i + d • P.root j) := by module
    rw [this, e, sub_self])
  omega

-- Positivity uses only the base, but existing calls pass the G₂ witness h first.
set_option linter.unusedSectionVars false in
lemma isPos_of_root_eq_add {a s k : ι} (ha : B.IsPos a) (hs : s ∈ B.support)
    (hk : P.root k = P.root a + P.root s) : B.IsPos k :=
  ha.add (B.isPos_of_mem_support hs) hk

/-- The six positive roots of `G₂` are positive. -/
lemma isPos_of_root_mem_positiveRoots {k : ι}
    (hk : P.root k ∈ positiveRoots (P.root i) (P.root j)) : B.IsPos k := by
  have hi := B.isPos_of_mem_support (mem_support_left h)
  have hj := B.isPos_of_mem_support (mem_support_right h)
  obtain ⟨k1, hk1⟩ := isRoot_alpha_add_beta h
  have p1 : B.IsPos k1 := hi.add hj (by rw [hk1])
  obtain ⟨k2, hk2⟩ := isRoot_two_alpha_add_beta h
  have p2 : B.IsPos k2 := isPos_of_root_eq_add h p1 (mem_support_left h)
    (by rw [hk2, hk1]; module)
  obtain ⟨k3, hk3⟩ := isRoot_three_alpha_add_beta h
  have p3 : B.IsPos k3 := isPos_of_root_eq_add h p2 (mem_support_left h)
    (by rw [hk3, hk2]; module)
  obtain ⟨k4, hk4⟩ := isRoot_three_alpha_two_beta h
  have p4 : B.IsPos k4 := isPos_of_root_eq_add h p3 (mem_support_right h)
    (by rw [hk4, hk3]; module)
  simp only [positiveRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with hk | hk | hk | hk | hk | hk
  · have := P.root.injective hk; rw [this]; exact hi
  · have := P.root.injective hk; rw [this]; exact hj
  · have := P.root.injective (hk.trans hk1.symm); rw [this]; exact p1
  · have := P.root.injective (hk.trans hk2.symm); rw [this]; exact p2
  · have := P.root.injective (hk.trans hk3.symm); rw [this]; exact p3
  · have := P.root.injective (hk.trans hk4.symm); rw [this]; exact p4

/-- The positive roots of a `G₂` base are exactly `α, β, α + β, 2α + β, 3α + β, 3α + 2β`. -/
theorem isPos_iff {k : ι} :
    B.IsPos k ↔ P.root k ∈ positiveRoots (P.root i) (P.root j) :=
  ⟨root_mem_positiveRoots_of_isPos h, isPos_of_root_mem_positiveRoots h⟩

/-- The six positive roots of `G₂` are roots. -/
lemma mem_range_root_of_mem_positiveRoots {v : X} (hv : v ∈ positiveRoots (P.root i) (P.root j)) :
    v ∈ range P.root := by
  simp only [positiveRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_range_self i
  · exact mem_range_self j
  · exact isRoot_alpha_add_beta h
  · exact isRoot_two_alpha_add_beta h
  · exact isRoot_three_alpha_add_beta h
  · exact isRoot_three_alpha_two_beta h

/-- Every root is a positive root of `G₂` or the negative of one. -/
theorem mem_range_root_iff (v : X) :
    v ∈ range P.root ↔
      v ∈ positiveRoots (P.root i) (P.root j) ∨ -v ∈ positiveRoots (P.root i) (P.root j) := by
  constructor
  · rintro ⟨k, rfl⟩
    let := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg B k with hk | hk
    · exact Or.inl ((isPos_iff h).1 hk)
    · right
      have := (isPos_iff h).1 hk
      have e : P.root (-k) = -P.root k := by
        show P.root (P.reflectionPerm k k) = _
        rw [root_reflectionPerm, reflection_apply_self]
      rwa [e] at this
  · rintro (hv | hv)
    · exact mem_range_root_of_mem_positiveRoots h hv
    · obtain ⟨k, hk⟩ := mem_range_root_of_mem_positiveRoots h hv
      refine ⟨P.reflectionPerm k k, ?_⟩
      rw [P.root_reflectionPerm, P.reflection_apply_self, hk, neg_neg]

-- The coefficient list is combinatorial, but callers supply h before the membership proof.
set_option linter.unusedSectionVars false in
lemma exists_coeffs_of_mem_positiveRoots {v : X} (hv : v ∈ positiveRoots (P.root i) (P.root j)) :
    ∃ c d : ℤ, ((c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 1) ∨ (c = 2 ∧ d = 1) ∨
      (c = 3 ∧ d = 1) ∨ (c = 3 ∧ d = 2)) ∧ v = c • P.root i + d • P.root j := by
  simp only [positiveRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by simp, by module⟩
  · exact ⟨0, 1, by simp, by module⟩
  · exact ⟨1, 1, by simp, by module⟩
  · exact ⟨2, 1, by simp, by module⟩
  · exact ⟨3, 1, by simp, by module⟩
  · exact ⟨3, 2, by simp, by module⟩

/-- `β, 3α + β, 3α + 2β` are the positive roots of an `A₂` subsystem with simple roots `β` and
`3α + β`: for `(m, n) ≠ (0, 0)`, `m(3α + β) + nβ` is a root iff `(m, n) ∈ {(1,0), (0,1), (1,1)}`. -/
theorem A2_mem_range_iff (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    m • ((3 : ℕ) • P.root i + P.root j) + n • P.root j ∈ range P.root ↔
      (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 1) := by
  have hexp : m • ((3 : ℕ) • P.root i + P.root j) + n • P.root j =
      ((3 * m : ℕ) : ℤ) • P.root i + ((m + n : ℕ) : ℤ) • P.root j := by
    push_cast; module
  constructor
  · intro hv
    rw [mem_range_root_iff h] at hv
    rcases hv with hv | hv
    · obtain ⟨c, d, hcd, he⟩ := exists_coeffs_of_mem_positiveRoots h hv
      have := coeff_eq h (hexp.symm.trans he)
      omega
    · obtain ⟨c, d, hcd, he⟩ := exists_coeffs_of_mem_positiveRoots h hv
      have := coeff_eq h (a := -((3 * m : ℕ) : ℤ)) (b := -((m + n : ℕ) : ℤ)) (c := c) (d := d)
        (by rw [← he, hexp]; module)
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using isRoot_three_alpha_add_beta h
    · simp
    · have := isRoot_three_alpha_two_beta h
      convert this using 1; module

-- The proof uses the general root lemma. Keep the original G₂ argument h for callers.
set_option linter.unusedSectionVars false in
/-- `3α + β - β = 3α` is not a root. -/
lemma three_alpha_add_beta_sub_beta_not_mem :
    (3 : ℕ) • P.root i + P.root j - P.root j ∉ range P.root := by
  rw [add_sub_cancel_right]; exact P.nsmul_notMem_range_root

end G2
end RootPairing
