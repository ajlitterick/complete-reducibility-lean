import Papers.OnRelativeCompleteReducibility.GL.Weights.Diagonal

/-!
# Opposite signs and Levi intersections in the cyclic example

Point calculation for Example 2.3 of *On relative complete reducibility*.
We test the ambient GL parabolic and Levi on all products of a diagonal unit
matrix and a cyclic shift. These are the matrices of the eight components.
The calculation uses all integral diagonal weights. Identifying those weights
with all cocharacters of the disconnected group is done in CyclicMonomial.
The full group-scheme counterexample is in CyclicCounterexample.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] [Nontrivial R]

namespace CyclicOpposition

/-- The parameters (diagonal entries, shift) of the matrices in Example 2.3. -/
abbrev Params (R : Type u) [CommRing R] := (Fin 8 → Rˣ) × Fin 8

/-- The preimage of the ambient parabolic on our matrices. -/
def parabolic (R : Type u) [CommRing R] (w : Fin 8 → ℤ) : Set (Params R) :=
  {p | GL.ofMatrix R (GL.monomialMatrix p.1 (Equiv.addRight p.2)) ∈
    dynamicParabolic R (GLHopf R (Fin 8)) (GL.cocharOfWeights R w)}

/-- The analogous preimage of the ambient Levi. -/
def levi (R : Type u) [CommRing R] (w : Fin 8 → ℤ) : Set (Params R) :=
  {p | GL.ofMatrix R (GL.monomialMatrix p.1 (Equiv.addRight p.2)) ∈
    dynamicLevi R (GLHopf R (Fin 8)) (GL.cocharOfWeights R w)}

theorem mem_parabolic_iff (w : Fin 8 → ℤ) (p : Params R) :
    p ∈ parabolic R w ↔ ∀ i, w (i + p.2) = w i :=
  GL.monomial_mem_dynamicParabolic_iff w p.1 (Equiv.addRight p.2)

theorem parabolic_eq_levi (w : Fin 8 → ℤ) : parabolic R w = levi R w := by
  ext p
  exact (mem_parabolic_iff w p).trans
    (GL.monomial_mem_dynamicLevi_iff w p.1 (Equiv.addRight p.2)).symm

theorem parabolic_neg (w : Fin 8 → ℤ) : parabolic R (-w) = parabolic R w := by
  ext p
  simp only [mem_parabolic_iff, Pi.neg_apply, neg_inj]

/-- Weights with periods two and four respectively. -/
def two (i : Fin 8) : ℤ := i.val % 2
def four (i : Fin 8) : ℤ := i.val % 4

private theorem period_nsmul {w : Fin 8 → ℤ} {r : Fin 8} (h : ∀ i, w (i + r) = w i)
    (m : ℕ) (i : Fin 8) : w (i + m • r) = w i := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ← add_assoc, h, ih]

/-- A shift not preserving the two-periodic weight generates all shifts. -/
private theorem period_or_generator :
    ∀ r : Fin 8, (∀ i, two (i + r) = two i) ∨ ∀ s : Fin 8, ∃ j : Fin 8, j.val • r = s := by
  decide

theorem le_two_of_proper (w : Fin 8 → ℤ) (hp : parabolic R w ≠ Set.univ) :
    parabolic R w ⊆ parabolic R two := by
  intro p h
  rcases period_or_generator p.2 with h₂ | hgen
  · exact (mem_parabolic_iff _ _).mpr h₂
  · exfalso
    apply hp
    refine Set.eq_univ_of_forall fun q => (mem_parabolic_iff _ _).mpr ?_
    obtain ⟨j, hj⟩ := hgen q.2
    rw [← hj]
    exact period_nsmul ((mem_parabolic_iff _ _).mp h) j.val

theorem two_proper : parabolic R two ≠ Set.univ := by
  intro h
  have h₁ : (1, 1) ∈ parabolic R two := h.symm ▸ Set.mem_univ _
  exact (by decide : two (0 + 1) ≠ two 0) ((mem_parabolic_iff _ _).mp h₁ 0)

theorem four_lt_two : parabolic R four ⊂ parabolic R two := by
  constructor
  · intro p hp
    have h : ∀ r : Fin 8, (∀ i, four (i + r) = four i) → ∀ i, two (i + r) = two i := by
      decide
    exact (mem_parabolic_iff _ _).mpr (h p.2 ((mem_parabolic_iff _ _).mp hp))
  · intro h
    have h₂ : (1, 2) ∈ parabolic R two :=
      (mem_parabolic_iff _ _).mpr (by change ∀ i, two (i + 2) = two i; decide)
    exact (by decide : four (0 + 2) ≠ four 0) ((mem_parabolic_iff _ _).mp (h h₂) 0)

/-- Membership in the family of maximal proper restrictions. -/
def IsMaximalProper (S : Set (Params R)) : Prop :=
  Maximal (fun T => (∃ w, T = parabolic R w) ∧ T ≠ Set.univ) S

theorem isMaximalProper_iff {S : Set (Params R)} :
    IsMaximalProper S ↔ S = parabolic R two := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := h.prop.1
    exact h.eq_of_le ⟨⟨two, rfl⟩, two_proper⟩ (le_two_of_proper w h.prop.2)
  · rintro rfl
    refine ⟨⟨⟨two, rfl⟩, two_proper⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hp⟩ _
    exact le_two_of_proper w hp

/-- The two-periodic parabolic is maximal proper. Its intersection with the
four-periodic parabolic is a Levi, but the latter is neither maximal nor a
partner under negation of any representative of the former. -/
theorem ambient_levi_counterexample (R : Type u) [CommRing R] [Nontrivial R] :
    IsMaximalProper (parabolic R two) ∧
    parabolic R two ∩ parabolic R four = levi R four ∧
    ¬ IsMaximalProper (parabolic R four) ∧
    ¬ ∃ w, parabolic R two = parabolic R w ∧ parabolic R four = parabolic R (-w) := by
  have h : parabolic R four ⊂ parabolic R two := four_lt_two
  refine ⟨isMaximalProper_iff.mpr rfl, ?_, fun h' => h.ne (isMaximalProper_iff.mp h'), ?_⟩
  · rw [Set.inter_eq_self_of_subset_right h.1, parabolic_eq_levi]
  · rintro ⟨w, h₂, h₄⟩
    exact h.ne (h₄.trans ((parabolic_neg w).trans h₂.symm))

/-- In particular the smaller parabolic fails the intersection test of Example 2.3. -/
theorem four_not_reconstructed (R : Type u) [CommRing R] [Nontrivial R] :
    parabolic R four ≠ sInf {S | IsMaximalProper S ∧ parabolic R four ⊆ S} := by
  have h : parabolic R four ⊂ parabolic R two := four_lt_two
  intro he
  apply h.2
  rw [he]
  exact le_sInf fun _ hS => (isMaximalProper_iff.mp hS.1).ge

end CyclicOpposition

end AlgebraicGeometry.GroupScheme
