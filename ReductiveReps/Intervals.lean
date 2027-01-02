/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.Order.ModularLattice
import Mathlib.Order.Atoms
import Mathlib.Order.WellFounded

/-!
# Complemented intervals in modular lattices

For `X ≤ Y` in a modular lattice, `Compl X Y` says that the interval `[X, Y]` is complemented. In the lattice of submodules of a module this means that
`Y / X` is semisimple.

* `Compl.sup`, `compl_of_covBy`, `exists_covBy_covBy`: a sum of semisimple modules is semisimple; a module `U / R` with `S / R` simple and `U / S`
  semisimple is semisimple if this holds for all extensions `Q / R` with `Q / S` simple; a nonsemisimple module has a nonsemisimple subquotient of length two.
* `Duality`: an involution `o` of the lattice which reverses the order (`X ↦ X^⊥`), and a family of additive functions `m` (the dimensions of the
  weight spaces) with `m (o X) = m ⊤ - m X`.
* `Duality.two_mul_le`, `Duality.lt_of_not_compl`: lower bounds for the length of a nonsemisimple module with a form.
-/

namespace LatticeIntervals

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- The interval `[X, Y]` is complemented. -/
def Compl (X Y : L) : Prop := ∀ N, X ≤ N → N ≤ Y → ∃ N', N ⊓ N' = X ∧ N ⊔ N' = Y

theorem Compl.lower {X Y Z : L} (h : Compl X Y) (hXZ : X ≤ Z) (hZY : Z ≤ Y) : Compl X Z := fun N h1 h2 => by
  obtain ⟨N', h3, h4⟩ := h N h1 (h2.trans hZY)
  refine ⟨N' ⊓ Z, ?_, ?_⟩
  · rw [← inf_assoc, h3, inf_eq_left.2 hXZ]
  · rw [← sup_inf_assoc_of_le _ h2, h4, inf_eq_right.2 hZY]

theorem Compl.upper {X Y Z : L} (h : Compl X Y) (hXZ : X ≤ Z) (hZY : Z ≤ Y) : Compl Z Y := fun N h1 h2 => by
  obtain ⟨N', h3, h4⟩ := h N (hXZ.trans h1) h2
  refine ⟨N' ⊔ Z, ?_, ?_⟩
  · rw [← inf_sup_assoc_of_le _ h1, h3, sup_eq_right.2 hXZ]
  · rw [← sup_assoc, h4, sup_eq_left.2 hZY]

omit [IsModularLattice L] in
theorem compl_self (X : L) : Compl X X := fun _ h1 h2 => ⟨X, inf_eq_right.2 h1, sup_eq_right.2 h2⟩

omit [IsModularLattice L] in
theorem compl_of_covBy {X Y : L} (h : X ⋖ Y) : Compl X Y := fun N h1 h2 => by
  rcases h.eq_or_eq h1 h2 with rfl | rfl
  · exact ⟨Y, inf_eq_left.2 h2, sup_eq_right.2 h2⟩
  · exact ⟨X, inf_eq_right.2 h1, sup_eq_left.2 h1⟩

variable [WellFoundedGT L]

omit [IsModularLattice L] in
theorem exists_maximal_mem {P : L → Prop} {X : L} (h : P X) : ∃ Y, X ≤ Y ∧ P Y ∧ ∀ Z, Y ≤ Z → P Z → Z = Y := by
  obtain ⟨Y, hY, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := L)) {Y | X ≤ Y ∧ P Y} ⟨X, le_rfl, h⟩
  exact ⟨Y, hY.1, hY.2, fun Z hZ hP => by
    by_contra hne
    exact hmax Z ⟨hY.1.trans hZ, hP⟩ (lt_of_le_of_ne hZ (Ne.symm hne))⟩

theorem Compl.sup {R X Y : L} (hRX : R ≤ X) (hRY : R ≤ Y) (hX : Compl R X) (hY : Compl R Y) : Compl R (X ⊔ Y) := fun N h1 h2 => by
  obtain ⟨M, hRM, ⟨hM1, hM2⟩, hmax⟩ := exists_maximal_mem (P := fun M => N ⊓ M = R ∧ M ≤ X ⊔ Y) (X := R)
    ⟨inf_eq_right.2 h1, hRX.trans le_sup_left⟩
  have key : ∀ Z, R ≤ Z → Z ≤ X ⊔ Y → Compl R Z → Z ≤ N ⊔ M := fun Z hZ hZ2 hc => by
    obtain ⟨Z', h3, h4⟩ := hc ((N ⊔ M) ⊓ Z) (le_inf (h1.trans le_sup_left) hZ) inf_le_right
    have hZ' : Z' ≤ Z := le_sup_right.trans h4.le
    have hZR : R ≤ Z' := h3.ge.trans inf_le_right
    have h5 : (N ⊔ M) ⊓ Z' = R := by rw [← h3, inf_assoc, inf_eq_right.2 hZ']
    have h6 : (N ⊔ M) ⊓ (M ⊔ Z') = M := by
      rw [inf_comm, sup_inf_assoc_of_le _ (le_sup_right : M ≤ N ⊔ M), inf_comm, h5, sup_eq_left.2 hRM]
    have h7 : M ⊔ Z' = M := hmax _ le_sup_left ⟨by
      calc N ⊓ (M ⊔ Z') = N ⊓ ((N ⊔ M) ⊓ (M ⊔ Z')) := by rw [← inf_assoc, inf_eq_left.2 (le_sup_left : N ≤ N ⊔ M)]
        _ = R := by rw [h6, hM1], sup_le hM2 (hZ'.trans hZ2)⟩
    have h8 : Z' ≤ (N ⊔ M) ⊓ Z' := le_inf ((le_sup_right.trans h7.le).trans le_sup_right) le_rfl
    rw [h5] at h8
    have h9 : Z' ≤ (N ⊔ M) ⊓ Z := h8.trans (le_inf (h1.trans le_sup_left) hZ)
    rw [sup_eq_left.2 h9] at h4
    exact inf_eq_right.1 h4
  exact ⟨M, hM1, le_antisymm (sup_le h2 hM2) (sup_le (key X hRX le_sup_left hX) (key Y hRY le_sup_right hY))⟩

variable [WellFoundedLT L]

omit [IsModularLattice L] [WellFoundedGT L] in
theorem exists_covBy {X Y : L} (h : X < Y) : ∃ S, X ⋖ S ∧ S ≤ Y := by
  obtain ⟨S, hS, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := L)) {S | X < S ∧ S ≤ Y} ⟨Y, h, le_rfl⟩
  exact ⟨S, ⟨hS.1, fun Z h1 h2 => hmin Z ⟨h1, h2.le.trans hS.2⟩ h2⟩, hS.2⟩

theorem exists_ext_of_not_compl {R S U : L} (hS : R ⋖ S) (hSU : S ≤ U) (h1 : Compl S U) (h2 : ¬ Compl R U) :
    ∃ Q, S ⋖ Q ∧ Q ≤ U ∧ ¬ Compl R Q := by
  by_contra! h
  obtain ⟨X, hSX, ⟨hX1, hX2⟩, hmax⟩ := exists_maximal_mem (P := fun X => Compl R X ∧ X ≤ U) (X := S) ⟨compl_of_covBy hS, hSU⟩
  obtain ⟨X', h3, h4⟩ := h1 X hSX hX2
  rcases eq_or_lt_of_le (h3.ge.trans inf_le_right : S ≤ X') with h5 | h5
  · rw [← h5, sup_eq_left.2 hSX] at h4
    exact h2 (h4 ▸ hX1)
  obtain ⟨Q, hQ, hQX⟩ := exists_covBy h5
  have hQU : Q ≤ U := hQX.trans (le_sup_right.trans h4.le)
  have h6 := hmax (X ⊔ Q) le_sup_left ⟨hX1.sup (hS.le.trans hSX) (hS.le.trans hQ.le) (h Q hQ hQU), sup_le hX2 hQU⟩
  exact hQ.lt.not_ge ((le_inf (le_sup_right.trans h6.le) hQX).trans h3.le)

/-- A nonsemisimple module has a nonsemisimple subquotient of length two. -/
theorem exists_covBy_covBy {R U : L} (hRU : R ≤ U) (h : ¬ Compl R U) : ∃ X Y Z, R ≤ X ∧ X ⋖ Y ∧ Y ⋖ Z ∧ Z ≤ U ∧ ¬ Compl X Z := by
  obtain ⟨X, hX, ⟨hXU, hnc⟩, hmax⟩ := exists_maximal_mem (P := fun X => X ≤ U ∧ ¬ Compl X U) (X := R) ⟨hRU, h⟩
  have hlt : X < U := lt_of_le_of_ne hXU fun h0 => hnc (h0 ▸ compl_self X)
  obtain ⟨Y, hY, hYU⟩ := exists_covBy hlt
  have hYc : Compl Y U := by
    by_contra h1
    exact hY.lt.ne' (hmax Y hY.le ⟨hYU, h1⟩)
  obtain ⟨Z, hZ, hZU, hZc⟩ := exists_ext_of_not_compl hY hYU hYc hnc
  exact ⟨X, Y, Z, hX, hY, hZ, hZU, hZc⟩

/-- An order-reversing involution `o` with a family of additive functions, and a strictly increasing additive function `d`. -/
structure Duality [BoundedOrder L] {M : Type*} (o : L → L) (m : M → L → ℕ) (d : L → ℕ) : Prop where
  invol : ∀ X, o (o X) = X
  anti : Antitone o
  add : ∀ μ X Y, m μ (X ⊔ Y) + m μ (X ⊓ Y) = m μ X + m μ Y
  dual : ∀ μ X, m μ (o X) + m μ X = m μ ⊤
  d_add : ∀ X Y, d (X ⊔ Y) + d (X ⊓ Y) = d X + d Y
  d_dual : ∀ X, d (o X) + d X = d ⊤
  d_lt : StrictMono d

namespace Duality

variable [BoundedOrder L] {M : Type*} {o : L → L} {m : M → L → ℕ} {d : L → ℕ} (h : Duality o m d)
include h

omit [IsModularLattice L] [WellFoundedGT L] [WellFoundedLT L] in
theorem o_sup (X Y : L) : o (X ⊔ Y) = o X ⊓ o Y := by
  refine le_antisymm (le_inf (h.anti le_sup_left) (h.anti le_sup_right)) ?_
  rw [← h.invol (o X ⊓ o Y)]
  refine h.anti (sup_le ?_ ?_)
  · exact (h.invol X).ge.trans (h.anti inf_le_left)
  · exact (h.invol Y).ge.trans (h.anti inf_le_right)

omit h in
/-- The dual infimum identity. The original interval hypotheses are retained
as explicit typeclass binders for compatibility. -/
theorem o_inf {L : Type*} [Lattice L] [IsModularLattice L] [WellFoundedGT L]
    [WellFoundedLT L] [BoundedOrder L] {M : Type*} {o : L → L} {m : M → L → ℕ}
    {d : L → ℕ} (h : Duality o m d) (X Y : L) : o (X ⊓ Y) = o X ⊔ o Y := by
  rw [← h.invol (o X ⊔ o Y), h.o_sup, h.invol, h.invol]

omit [IsModularLattice L] [WellFoundedGT L] [WellFoundedLT L] in
/-- For `R = U ∩ U^⊥` and `R ⋖ S ≤ U`, either `S ∩ S^⊥ = R` or `S ≤ S^⊥`. -/
theorem inf_o_eq {R S U : L} (hR : U ⊓ o U = R) (hS : R ⋖ S) (hSU : S ≤ U) : S ⊓ o S = R ∨ S ≤ o S := by
  rcases hS.eq_or_eq (le_inf hS.le ((hR.ge.trans inf_le_right).trans (h.anti hSU))) inf_le_left with h1 | h1
  · exact .inl h1
  · exact .inr (inf_eq_left.1 h1)

/-- For `R = U ∩ U^⊥` and `R ≤ S ≤ U ∩ S^⊥`, the radical of `U' = U ∩ S^⊥` is `S`. -/
theorem radical_eq {R S U : L} (hR : U ⊓ o U = R) (hS : R ≤ S) (hSU : S ≤ U) (hSS : S ≤ o S) : (U ⊓ o S) ⊓ o (U ⊓ o S) = S := by
  rw [h.o_inf, h.invol, sup_comm, inf_comm, sup_inf_assoc_of_le _ (le_inf hSU hSS)]
  refine sup_eq_left.2 (le_trans ?_ hS)
  rw [← hR]
  exact le_inf (inf_le_right.trans inf_le_left) inf_le_left

theorem d_sub {R S U : L} (hR : U ⊓ o U = R) (hS : R ≤ S) (hSU : S ≤ U) : d (U ⊓ o S) + d S = d U + d R := by
  have h1 := h.d_dual (U ⊓ o S)
  rw [h.o_inf, h.invol] at h1
  have h2 := h.d_add (o U) S
  have h3 : o U ⊓ S = R := le_antisymm (hR ▸ le_inf (inf_le_right.trans hSU) inf_le_left) (le_inf (hR.ge.trans inf_le_right) hS)
  rw [h3] at h2
  have h4 := h.d_dual U
  omega

variable (htop : ∀ X Y Z, X ⋖ Y → Y ⋖ Z → (∀ μ, m μ Z + m μ X = 2 * m μ Y) → Compl X Z)
include htop

/-- The case in which `S^⊥ / R` is semisimple. -/
theorem compl_of_compl {R S U : L} (hR : U ⊓ o U = R) (hS : R ⋖ S) (hSU : S ≤ U) (hSS : S ≤ o S) (hc : Compl R (U ⊓ o S)) : Compl R U := by
  by_cases hU : U ⊓ o S = U
  · rwa [hU] at hc
  have hSU' : S ≤ U ⊓ o S := le_inf hSU hSS
  obtain ⟨N, h1, h2⟩ := hc S hS.le hSU'
  have hN : N ≤ U ⊓ o S := le_sup_right.trans h2.le
  have hRN : R ≤ N := h1.ge.trans inf_le_right
  have hNc : Compl R N := hc.lower hRN hN
  set P := U ⊓ o N with hP
  have hRU : o R = o U ⊔ U := by rw [← hR, h.o_inf, h.invol]
  have hSP : S ≤ P := le_inf hSU (by rw [← h.invol S]; exact h.anti (hN.trans inf_le_right))
  have hPS : P ⊓ o S = S := by
    have h3 : P ⊓ o S = (U ⊓ o S) ⊓ o (U ⊓ o S) := by
      rw [← h2, h.o_sup, h2]
      refine le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (le_inf inf_le_right (inf_le_left.trans inf_le_right))) ?_
      exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)) (inf_le_right.trans inf_le_left)
    rw [h3, h.radical_eq hR hS.le hSU hSS]
  have hNP : N ⊔ P = U := by
    rw [hP, inf_comm, ← sup_inf_assoc_of_le _ (hN.trans inf_le_left)]
    refine inf_eq_right.2 ?_
    have h3 : N ⊓ o N ≤ R := by
      have h4 : N ⊓ o N ≤ S := by
        rw [← h.radical_eq hR hS.le hSU hSS]
        refine le_inf (inf_le_left.trans hN) ?_
        rw [← h2, h.o_sup]
        exact le_inf (inf_le_left.trans (hN.trans inf_le_right)) inf_le_right
      rw [← h1]; exact le_inf h4 inf_le_left
    have h5 := h.anti h3
    rw [h.o_inf, h.invol, hRU, sup_comm (o N)] at h5
    exact le_sup_right.trans h5
  have hRP : R ≤ P := hS.le.trans hSP
  -- `P / S` is simple
  have hSP' : S ≠ P := fun h0 => hU (by rw [← h2, sup_comm, h0, hNP])
  have hcov : S ⋖ P := by
    refine ⟨lt_of_le_of_ne hSP hSP', fun X hX hXP => ?_⟩
    have h3 : R ≤ S ⊓ o X := le_inf hS.le ((hR.ge.trans inf_le_right).trans (h.anti (hXP.le.trans inf_le_left)))
    rcases hS.eq_or_eq h3 inf_le_left with h4 | h4
    · have h5 : o S ⊔ X = o R := by rw [← h4, h.o_inf, h.invol]
      have h6 : P ≤ X ⊔ S := by
        rw [← hPS, inf_comm P, ← sup_inf_assoc_of_le _ hXP.le, sup_comm X, h5]
        exact le_inf (by rw [hRU]; exact inf_le_left.trans le_sup_right) le_rfl
      rw [sup_eq_left.2 hX.le] at h6
      exact hXP.not_ge h6
    · have h5 : X ≤ o S := by rw [← h.invol X]; exact h.anti (inf_eq_left.1 h4)
      exact hX.not_ge ((le_inf hXP.le h5).trans hPS.le)
  have hsup : P ⊔ o S = o R := by
    rw [← h.invol (P ⊔ o S), h.o_sup, h.invol]
    congr 1
    have h3 : R ≤ S ⊓ o P := le_inf hS.le ((hR.ge.trans inf_le_right).trans (h.anti inf_le_left))
    rcases hS.eq_or_eq h3 inf_le_left with h4 | h4
    · rw [inf_comm, h4]
    · have h5 : P ≤ o S := by rw [← h.invol P]; exact h.anti (inf_eq_left.1 h4)
      exact absurd (hPS.symm.trans (inf_eq_left.2 h5)) hSP'
  have hPc : Compl R P := htop R S P hS hcov fun μ => by
    have h3 := h.add μ P (o S)
    rw [hPS, hsup] at h3
    have h4 := h.dual μ S
    have h5 := h.dual μ R
    omega
  rw [← hNP]
  exact hNc.sup hRN hRP hPc

/-- If all nonsemisimple subquotients have length at least `b`, then the nonsemisimple module `U / (U ∩ U^⊥)` does not have length `b`. -/
theorem lt_of_not_compl {b : ℕ} (hb : ∀ X Y, X ≤ Y → ¬ Compl X Y → b + d X ≤ d Y) {R U : L} (hR : U ⊓ o U = R) (hc : ¬ Compl R U) : b + d R < d U := by
  have hRU : R ≤ U := hR.ge.trans inf_le_left
  refine lt_of_le_of_ne (hb R U hRU hc) fun h0 => ?_
  have hall : ∀ X Y, R ≤ X → X ≤ Y → Y ≤ U → (R ≠ X ∨ Y ≠ U) → Compl X Y := fun X Y h1 h2 h3 h4 => by
    by_contra h5
    have h6 := hb X Y h2 h5
    have h7 := h.d_lt.monotone h1
    have h8 := h.d_lt.monotone h3
    rcases h4 with h4 | h4
    · have := h.d_lt (lt_of_le_of_ne h1 h4); omega
    · have := h.d_lt (lt_of_le_of_ne h3 h4); omega
  have hlt : R < U := lt_of_le_of_ne hRU fun h1 => hc (h1 ▸ compl_self R)
  obtain ⟨S, hS, hSU⟩ := exists_covBy hlt
  rcases h.inf_o_eq hR hS hSU with h1 | h1
  · -- `U = S ⊥ (U ∩ S^⊥)`
    have h2 : S ⊔ U ⊓ o S = U := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ hSU]
      refine inf_eq_right.2 ?_
      have h3 : o R = o S ⊔ S := by rw [← h1, h.o_inf, h.invol]
      rw [sup_comm, ← h3, ← hR, h.o_inf, h.invol]; exact le_sup_right
    have h3 : U ⊓ o S ≠ U := fun h4 => by
      have h5 : S ≤ o S := hSU.trans (inf_eq_left.1 h4)
      rw [inf_eq_left.2 h5] at h1
      exact hS.lt.ne' h1
    have h4 : R ≤ U ⊓ o S := le_inf hRU (h1.ge.trans inf_le_right)
    refine hc ?_
    rw [← h2]
    exact (compl_of_covBy hS).sup hS.le h4 (hall R _ le_rfl h4 inf_le_left (.inr h3))
  · by_cases h3 : U ⊓ o S = U
    · have h4 := h.radical_eq hR hS.le hSU h1
      rw [h3, hR] at h4
      exact hS.lt.ne h4
    · have h4 : R ≤ U ⊓ o S := hS.le.trans (le_inf hSU h1)
      exact hc (h.compl_of_compl htop hR hS hSU h1 (hall R _ le_rfl h4 inf_le_left (.inr h3)))

/-- If all nonsemisimple subquotients have length at least `b`, and there is no simple subquotient with a nondegenerate form, then a nonsemisimple module with a
nondegenerate form has length at least `2 b`. -/
theorem two_mul_le (hE : ∀ X Y, X ⋖ Y → Y ⊓ o Y ≠ X) {b : ℕ} (hb : ∀ X Y, X ≤ Y → ¬ Compl X Y → b + d X ≤ d Y) :
    ∀ (n : ℕ) {R U : L}, d U - d R ≤ n → U ⊓ o U = R → ¬ Compl R U → 2 * b + d R ≤ d U := by
  intro n
  induction n with
  | zero =>
    intro R U hn hR hc
    have hRU : R ≤ U := hR.ge.trans inf_le_left
    have hlt : R < U := lt_of_le_of_ne hRU fun h1 => hc (h1 ▸ compl_self R)
    have := h.d_lt hlt
    omega
  | succ n ih =>
    intro R U hn hR hc
    have hRU : R ≤ U := hR.ge.trans inf_le_left
    have hlt : R < U := lt_of_le_of_ne hRU fun h1 => hc (h1 ▸ compl_self R)
    obtain ⟨S, hS, hSU⟩ := exists_covBy hlt
    have h1 := (h.inf_o_eq hR hS hSU).resolve_left (hE R S hS)
    have hSU' : S ≤ U ⊓ o S := le_inf hSU h1
    have hrad := h.radical_eq hR hS.le hSU h1
    have hdS := h.d_lt hS.lt
    have hdU := h.d_sub hR hS.le hSU
    have hdSU := h.d_lt.monotone hSU'
    by_cases h2 : Compl S (U ⊓ o S)
    · have h3 : ¬ Compl R (U ⊓ o S) := fun h4 => hc (h.compl_of_compl htop hR hS hSU h1 h4)
      obtain ⟨Q, hQ, hQU, hQc⟩ := exists_ext_of_not_compl hS hSU' h2 h3
      have h4 := hb R Q (hS.le.trans hQ.le) hQc
      have h5 := (h.inf_o_eq hrad hQ hQU).resolve_left (hE S Q hQ)
      have h6 := h.d_sub hrad hQ.le hQU
      have h7 := h.d_lt.monotone (le_inf hQU h5)
      omega
    · have := ih (by omega) hrad h2
      omega

end Duality

end LatticeIntervals
