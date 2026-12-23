/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.ExtendedDynkin

/-!
# Herpel's lemma and torsion primes, for root data

For a root datum `P`, a prime `p` and closed subsystems `Ψ`: characterisations of good primes and torsion primes by the torsion of the quotients by
`ℤΨ` and `ℤΨ^∨` (`not_isTorsionPrimeRootDatum_iff_no_closed_coroot_p_torsion`), and Herpel's lemma (`herpel_lemma_rootDatum`).
-/

open Matrix Function Relation

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### Good Primes, Herpel's Lemma, and Combinatorial Steinberg Theorem -/

section MainHerpelTheorems

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **Core inductive theorem (roots)**: if `p` is a good prime for `P` (not a bad prime for any
component of a base `b`), then for every closed subsystem `Ψ ⊆ ι`, `ℤΦ ⧸ ℤΨ` has no `p`-torsion. -/
theorem no_p_torsion_rootSpan_quot_of_not_isBadPrime
    {ι : Type*} [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {p : ℕ} (hp : p.Prime)
    (hgood : ∀ C : Component b, ¬ (compDynkinType b C).IsBadPrime p)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P Ψ) :
    x ∈ subsystemRootSpan P Ψ := by
  classical
  -- Strong induction on `n = Nat.card ι`, quantifying over all `ι` (in the same universe).
  suffices hrec : ∀ n : ℕ, ∀ {ι' : Type _} [Finite ι'] {P' : RootDatum ι' X Y} [P'.IsReduced]
      (b' : P'.Base), Nat.card ι' = n →
      (∀ C : Component b', ¬ (compDynkinType b' C).IsBadPrime p) →
      ∀ {Ψ' : Set ι'}, IsClosedSubsystem P' Ψ' →
      ∀ {x : X}, x ∈ P'.rootSpan ℤ → p • x ∈ subsystemRootSpan P' Ψ' →
        x ∈ subsystemRootSpan P' Ψ' from
    hrec (Nat.card ι) b rfl hgood hΨ hx hpx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι' _ P' _ b' hcard hgood' Ψ' hΨ' x hx hpx
    -- Step 1: reduce to each irreducible component `C : Component b'`.
    refine no_p_torsion_rootSpan_quot_of_components b' (fun C xC hxC hpxC => ?_) x hx hpx
    let P_C := restrictComponent b' C
    have : P_C.IsReduced := isReduced_restrictSubsystem P' (compRoots b' C) (isClosedSubsystem_compRoots b' C)
    let b_C := compBase b' C
    have : Subsingleton (Component b_C) := subsingleton_component_compBase b' C
    let Ψ_C : Set (compRoots b' C) := {α | α.1 ∈ Ψ'}
    have hΨ_C : IsClosedSubsystem P_C Ψ_C :=
      { neg_mem := fun hi h => hΨ'.neg_mem hi h
        add_mem := fun hi hj h => hΨ'.add_mem hi hj h }
    -- If `Ψ_C = Set.univ`, trivial.
    by_cases huniv : Ψ_C = Set.univ
    · change xC ∈ subsystemRootSpan P_C Ψ_C
      rw [huniv]
      simpa [P_C, RootPairing.rootSpan, subsystemRootSpan] using hxC
    · -- Since `b_C` is irreducible and `Ψ_C` is proper, apply Borel–de Siebenthal.
      obtain ⟨j₀⟩ : Nonempty (compSupport b' C) := inferInstance
      obtain ⟨eC, _⟩ := compBase_support_equiv b' C
      let C₀ : Component b_C := Quotient.mk (cartanSetoid b_C) (eC j₀)
      obtain ⟨w, i, hlevi | ⟨hci, hext⟩⟩ := borel_de_siebenthal_containment b_C C₀ hΨ_C huniv
      · -- Case L: `weylImage w Ψ_C ⊆ leviSubsystem b_C i`.
        refine (no_p_torsion_rootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ xC hxC hpxC
        intro u hu hpu
        let L := leviSubsystem b_C i
        let hL := isClosedSubsystem_leviSubsystem b_C i
        let P_L := restrictSubsystem P_C L hL
        have : P_L.IsReduced := isReduced_restrictSubsystem P_C L hL
        have hsub : weylImage w Ψ_C ⊆ L := hlevi
        have hpu_L : p • u ∈ subsystemRootSpan P_C L := Submodule.span_mono (Set.image_mono hsub) hpu
        have hu_L : u ∈ subsystemRootSpan P_C L := no_torsion_levi_rootSpan b_C i hp.pos hu hpu_L
        -- `Nat.card L < n`.
        have hcard_L : Nat.card L < n := by
          have h1 : Nat.card L < Nat.card (compRoots b' C) := by
            let : Fintype L := Fintype.ofFinite _
            let : Fintype (compRoots b' C) := Fintype.ofFinite _
            have hne : L ≠ Set.univ := leviSubsystem_ne_univ b_C i
            have hlt : (Set.toFinite L).toFinset.card < (Finset.univ : Finset (compRoots b' C)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hne ?_⟩)
              ext α; simp only [Set.mem_univ, iff_true]
              have : α ∈ (Set.toFinite L).toFinset := by rw [heq]; exact Finset.mem_univ _
              exact (Set.Finite.mem_toFinset _).mp this
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have heqL : Fintype.card L = (Set.toFinite L).toFinset.card := by
              rw [← Set.toFinset_card]; rfl
            rw [heqL]; exact hlt
          have h2 : Nat.card (compRoots b' C) ≤ Nat.card ι' :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          omega
        -- Apply IH to `P_L` with base `leviBase b_C i` and closed subsystem `Ψ_L := {α : L | α.1 ∈ weylImage w Ψ_C}`.
        have hgood_L : ∀ C' : Component (leviBase b_C i),
            ¬ (compDynkinType (leviBase b_C i) C').IsBadPrime p := fun C' hbad => by
          have hbad0 := (heredity_leviBase b_C C₀ i C').1 p hbad
          rw [compDynkinType_compBase_eq b' C C₀] at hbad0
          exact hgood' C hbad0
        let Ψ_L : Set L := {α | α.1 ∈ weylImage w Ψ_C}
        have hΨ_L : IsClosedSubsystem P_L Ψ_L :=
          { neg_mem := fun hi h => (hΨ_C.weylImage w).neg_mem hi h
            add_mem := fun hi hj h => (hΨ_C.weylImage w).add_mem hi hj h }
        have hspan_eq : subsystemRootSpan P_L Ψ_L = subsystemRootSpan P_C (weylImage w Ψ_C) := by
          simp only [subsystemRootSpan]; congr 1; ext z
          simp only [Set.mem_image, Ψ_L, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← rootSpan_restrictSubsystem P_C L hL] at hu_L
        exact ih (Nat.card L) hcard_L (leviBase b_C i) rfl hgood_L hΨ_L hu_L hpu
      · -- Case E: `weylImage w Ψ_C ⊆ extSubsystem b_C C₀ i` (`2 ≤ c_i`).
        refine (no_p_torsion_rootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ xC hxC hpxC
        intro u hu hpu
        let E := extSubsystem b_C C₀ i
        let hE := isClosedSubsystem_extSubsystem b_C C₀ i
        let P_E := restrictSubsystem P_C E hE
        have : P_E.IsReduced := isReduced_restrictSubsystem P_C E hE
        have hsub : weylImage w Ψ_C ⊆ E := hext
        have hpu_E : p • u ∈ subsystemRootSpan P_C E := Submodule.span_mono (Set.image_mono hsub) hpu
        have hndvd : ¬ ((p : ℤ) ∣ rootCoeff b_C (highestRootOfComp b_C C₀) i) := fun hdvd => by
          have hbad0 : (compDynkinType b_C C₀).IsBadPrime p :=
            (comp_isBadPrime_iff b_C C₀ hp).mp ⟨⟨i, Subsingleton.elim _ _⟩, hdvd⟩
          rw [compDynkinType_compBase_eq b' C C₀] at hbad0
          exact hgood' C hbad0
        have hu_E : u ∈ subsystemRootSpan P_C E := no_p_torsion_ext_rootSpan b_C C₀ i hp hndvd hu hpu_E
        have hcard_E : Nat.card E < n := by
          have h1 : Nat.card E < Nat.card (compRoots b' C) := by
            let : Fintype E := Fintype.ofFinite _
            let : Fintype (compRoots b' C) := Fintype.ofFinite _
            have hne : E ≠ Set.univ := extSubsystem_ne_univ b_C C₀ i hci
            have hlt : (Set.toFinite E).toFinset.card < (Finset.univ : Finset (compRoots b' C)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hne ?_⟩)
              ext α; simp only [Set.mem_univ, iff_true]
              have : α ∈ (Set.toFinite E).toFinset := by rw [heq]; exact Finset.mem_univ _
              exact (Set.Finite.mem_toFinset _).mp this
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have heqE : Fintype.card E = (Set.toFinite E).toFinset.card := by
              rw [← Set.toFinset_card]; rfl
            rw [heqE]; exact hlt
          have h2 : Nat.card (compRoots b' C) ≤ Nat.card ι' :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          omega
        have hgood_E : ∀ C' : Component (extBase b_C C₀ i hci),
            ¬ (compDynkinType (extBase b_C C₀ i hci) C').IsBadPrime p := fun C' hbad => by
          have hbad0 := (heredity_extBase b_C C₀ i hci C').1 p hbad
          rw [compDynkinType_compBase_eq b' C C₀] at hbad0
          exact hgood' C hbad0
        let Ψ_E : Set E := {α | α.1 ∈ weylImage w Ψ_C}
        have hΨ_E : IsClosedSubsystem P_E Ψ_E :=
          { neg_mem := fun hi h => (hΨ_C.weylImage w).neg_mem hi h
            add_mem := fun hi hj h => (hΨ_C.weylImage w).add_mem hi hj h }
        have hspan_eq : subsystemRootSpan P_E Ψ_E = subsystemRootSpan P_C (weylImage w Ψ_C) := by
          simp only [subsystemRootSpan]; congr 1; ext z
          simp only [Set.mem_image, Ψ_E, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← rootSpan_restrictSubsystem P_C E hE] at hu_E
        exact ih (Nat.card E) hcard_E (extBase b_C C₀ i hci) rfl hgood_E hΨ_E hu_E hpu

/-- **Core inductive theorem (coroots)**: if `p` is not a torsion prime of `Φ` (not a torsion prime
for any component of a base `b`), then for every closed subsystem `Ψ ⊆ ι`, `ℤΦ^∨ ⧸ ℤΨ^∨` has no
`p`-torsion. -/
theorem no_p_torsion_corootSpan_quot_of_not_isTorsionPrime
    {ι : Type*} [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {p : ℕ} (hp : p.Prime)
    (hntor : ∀ C : Component b, ¬ (compDynkinType b C).IsTorsionPrime p)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    {y : Y} (hy : y ∈ P.corootSpan ℤ) (hpy : p • y ∈ subsystemCorootSpan P Ψ) :
    y ∈ subsystemCorootSpan P Ψ := by
  classical
  suffices hrec : ∀ n : ℕ, ∀ {ι' : Type _} [Finite ι'] {P' : RootDatum ι' X Y} [P'.IsReduced]
      (b' : P'.Base), Nat.card ι' = n →
      (∀ C : Component b', ¬ (compDynkinType b' C).IsTorsionPrime p) →
      ∀ {Ψ' : Set ι'}, IsClosedSubsystem P' Ψ' →
      ∀ {y : Y}, y ∈ P'.corootSpan ℤ → p • y ∈ subsystemCorootSpan P' Ψ' →
        y ∈ subsystemCorootSpan P' Ψ' from
    hrec (Nat.card ι) b rfl hntor hΨ hy hpy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι' _ P' _ b' hcard hntor' Ψ' hΨ' y hy hpy
    refine no_p_torsion_corootSpan_quot_of_components b' (fun C yC hyC hpyC => ?_) y hy hpy
    let P_C := restrictComponent b' C
    have : P_C.IsReduced := isReduced_restrictSubsystem P' (compRoots b' C) (isClosedSubsystem_compRoots b' C)
    let b_C := compBase b' C
    have : Subsingleton (Component b_C) := subsingleton_component_compBase b' C
    let Ψ_C : Set (compRoots b' C) := {α | α.1 ∈ Ψ'}
    have hΨ_C : IsClosedSubsystem P_C Ψ_C :=
      { neg_mem := fun hi h => hΨ'.neg_mem hi h
        add_mem := fun hi hj h => hΨ'.add_mem hi hj h }
    by_cases huniv : Ψ_C = Set.univ
    · change yC ∈ subsystemCorootSpan P_C Ψ_C
      rw [huniv]
      simpa [P_C, RootPairing.corootSpan, subsystemCorootSpan] using hyC
    · obtain ⟨j₀⟩ : Nonempty (compSupport b' C) := inferInstance
      obtain ⟨eC, _⟩ := compBase_support_equiv b' C
      let C₀ : Component b_C := Quotient.mk (cartanSetoid b_C) (eC j₀)
      obtain ⟨w, i, hlevi | ⟨hci, hext⟩⟩ := borel_de_siebenthal_containment b_C C₀ hΨ_C huniv
      · -- Case L: `weylImage w Ψ_C ⊆ leviSubsystem b_C i`.
        refine (no_p_torsion_corootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ yC hyC hpyC
        intro u hu hpu
        let L := leviSubsystem b_C i
        let hL := isClosedSubsystem_leviSubsystem b_C i
        let P_L := restrictSubsystem P_C L hL
        have : P_L.IsReduced := isReduced_restrictSubsystem P_C L hL
        have hsub : weylImage w Ψ_C ⊆ L := hlevi
        have hpu_L : p • u ∈ subsystemCorootSpan P_C L := Submodule.span_mono (Set.image_mono hsub) hpu
        have hu_L : u ∈ subsystemCorootSpan P_C L := no_torsion_levi_corootSpan b_C i hp.pos hu hpu_L
        have hcard_L : Nat.card L < n := by
          have h1 : Nat.card L < Nat.card (compRoots b' C) := by
            let : Fintype L := Fintype.ofFinite _
            let : Fintype (compRoots b' C) := Fintype.ofFinite _
            have hne : L ≠ Set.univ := leviSubsystem_ne_univ b_C i
            have hlt : (Set.toFinite L).toFinset.card < (Finset.univ : Finset (compRoots b' C)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hne ?_⟩)
              ext α; simp only [Set.mem_univ, iff_true]
              have : α ∈ (Set.toFinite L).toFinset := by rw [heq]; exact Finset.mem_univ _
              exact (Set.Finite.mem_toFinset _).mp this
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have heqL : Fintype.card L = (Set.toFinite L).toFinset.card := by
              rw [← Set.toFinset_card]; rfl
            rw [heqL]; exact hlt
          have h2 : Nat.card (compRoots b' C) ≤ Nat.card ι' :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          omega
        have hntor_L : ∀ C' : Component (leviBase b_C i),
            ¬ (compDynkinType (leviBase b_C i) C').IsTorsionPrime p := fun C' htor => by
          have htor0 := (heredity_leviBase b_C C₀ i C').2 p htor
          rw [compDynkinType_compBase_eq b' C C₀] at htor0
          exact hntor' C htor0
        let Ψ_L : Set L := {α | α.1 ∈ weylImage w Ψ_C}
        have hΨ_L : IsClosedSubsystem P_L Ψ_L :=
          { neg_mem := fun hi h => (hΨ_C.weylImage w).neg_mem hi h
            add_mem := fun hi hj h => (hΨ_C.weylImage w).add_mem hi hj h }
        have hspan_eq : subsystemCorootSpan P_L Ψ_L = subsystemCorootSpan P_C (weylImage w Ψ_C) := by
          simp only [subsystemCorootSpan]; congr 1; ext z
          simp only [Set.mem_image, Ψ_L, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← corootSpan_restrictSubsystem P_C L hL] at hu_L
        exact ih (Nat.card L) hcard_L (leviBase b_C i) rfl hntor_L hΨ_L hu_L hpu
      · -- Case E: `weylImage w Ψ_C ⊆ extSubsystem b_C C₀ i` (`2 ≤ c_i`).
        refine (no_p_torsion_corootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ yC hyC hpyC
        intro u hu hpu
        let E := extSubsystem b_C C₀ i
        let hE := isClosedSubsystem_extSubsystem b_C C₀ i
        let P_E := restrictSubsystem P_C E hE
        have : P_E.IsReduced := isReduced_restrictSubsystem P_C E hE
        have hsub : weylImage w Ψ_C ⊆ E := hext
        have hpu_E : p • u ∈ subsystemCorootSpan P_C E := Submodule.span_mono (Set.image_mono hsub) hpu
        have hndvd : ¬ ((p : ℤ) ∣ corootCoeff b_C (highestRootOfComp b_C C₀) i) := fun hdvd => by
          have htor0 : (compDynkinType b_C C₀).IsTorsionPrime p :=
            (comp_isTorsionPrime_iff b_C C₀ hp).mp ⟨⟨i, Subsingleton.elim _ _⟩, hdvd⟩
          rw [compDynkinType_compBase_eq b' C C₀] at htor0
          exact hntor' C htor0
        have hu_E : u ∈ subsystemCorootSpan P_C E := no_p_torsion_ext_corootSpan b_C C₀ i hp hndvd hu hpu_E
        have hcard_E : Nat.card E < n := by
          have h1 : Nat.card E < Nat.card (compRoots b' C) := by
            let : Fintype E := Fintype.ofFinite _
            let : Fintype (compRoots b' C) := Fintype.ofFinite _
            have hne : E ≠ Set.univ := extSubsystem_ne_univ b_C C₀ i hci
            have hlt : (Set.toFinite E).toFinset.card < (Finset.univ : Finset (compRoots b' C)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hne ?_⟩)
              ext α; simp only [Set.mem_univ, iff_true]
              have : α ∈ (Set.toFinite E).toFinset := by rw [heq]; exact Finset.mem_univ _
              exact (Set.Finite.mem_toFinset _).mp this
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have heqE : Fintype.card E = (Set.toFinite E).toFinset.card := by
              rw [← Set.toFinset_card]; rfl
            rw [heqE]; exact hlt
          have h2 : Nat.card (compRoots b' C) ≤ Nat.card ι' :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          omega
        have hntor_E : ∀ C' : Component (extBase b_C C₀ i hci),
            ¬ (compDynkinType (extBase b_C C₀ i hci) C').IsTorsionPrime p := fun C' htor => by
          have htor0 := (heredity_extBase b_C C₀ i hci C').2 p htor
          rw [compDynkinType_compBase_eq b' C C₀] at htor0
          exact hntor' C htor0
        let Ψ_E : Set E := {α | α.1 ∈ weylImage w Ψ_C}
        have hΨ_E : IsClosedSubsystem P_E Ψ_E :=
          { neg_mem := fun hi h => (hΨ_C.weylImage w).neg_mem hi h
            add_mem := fun hi hj h => (hΨ_C.weylImage w).add_mem hi hj h }
        have hspan_eq : subsystemCorootSpan P_E Ψ_E = subsystemCorootSpan P_C (weylImage w Ψ_C) := by
          simp only [subsystemCorootSpan]; congr 1; ext z
          simp only [Set.mem_image, Ψ_E, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← corootSpan_restrictSubsystem P_C E hE] at hu_E
        exact ih (Nat.card E) hcard_E (extBase b_C C₀ i hci) rfl hntor_E hΨ_E hu_E hpu

/-! #### Herpel's Lemma (abstract `RootDatum` and reductive-group forms) -/

/-- **Herpel's Lemma** (abstract `RootDatum`, character lattice):
If `p` is a very good prime for a finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)` (with `X` finite
rank over `ℤ`), then for every closed subsystem `Ψ ⊆ Φ`, the quotient `X ⧸ ℤΨ` has no `p`-torsion. -/
theorem herpel_lemma_rootDatum {ι : Type*} [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    (q : X ⧸ subsystemRootSpan P Ψ) (hq : p • q = 0) : q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (subsystemRootSpan P Ψ) q
  rw [Submodule.Quotient.mk_eq_zero]
  have hpx : p • x ∈ subsystemRootSpan P Ψ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [Submodule.Quotient.mk_smul] using hq
  -- Step 1: `p • x ∈ ℤΨ ⊆ ℤΦ`, so by very-goodness on `X ⧸ ℤΦ`, `x ∈ ℤΦ`.
  have hx_rootSpan : x ∈ P.rootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero (p := P.rootSpan ℤ)]
    refine no_p_torsion_rootQuot_of_isVeryGood hp hvg (Submodule.Quotient.mk x) ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact subsystemRootSpan_le_rootSpan P Ψ hpx
  -- Step 2: since `p` is good, `ℤΦ ⧸ ℤΨ` has no `p`-torsion.
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  have hgood : ∀ C : Component b, ¬ (compDynkinType b C).IsBadPrime p := fun C hbad =>
    hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  exact no_p_torsion_rootSpan_quot_of_not_isBadPrime b hp hgood hΨ hx_rootSpan hpx

/-- **Herpel's Lemma (dual / cocharacter lattice)**:
If `p` is a very good prime for a finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)`, then for every
closed subsystem `Ψ ⊆ Φ`, the quotient `Y ⧸ ℤΨ^∨` has no `p`-torsion. -/
theorem herpel_lemma_coroot_rootDatum {ι : Type*} [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharRootDatum P p)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    (q : Y ⧸ subsystemCorootSpan P Ψ) (hq : p • q = 0) : q = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (subsystemCorootSpan P Ψ) q
  rw [Submodule.Quotient.mk_eq_zero]
  have hpy : p • y ∈ subsystemCorootSpan P Ψ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [Submodule.Quotient.mk_smul] using hq
  -- Step 1: `p • y ∈ ℤΨ^∨ ⊆ ℤΦ^∨`, so by very-goodness on `Y ⧸ ℤΦ^∨`, `y ∈ ℤΦ^∨`.
  have hy_corootSpan : y ∈ P.corootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero (p := P.corootSpan ℤ)]
    refine no_p_torsion_corootQuot_of_isVeryGood hp hvg (Submodule.Quotient.mk y) ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact subsystemCorootSpan_le_corootSpan P Ψ hpy
  -- Step 2: since `p` is very good (hence not a torsion prime of `Φ`), `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion.
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  have hntor : ∀ C : Component b, ¬ (compDynkinType b C).IsTorsionPrime p := fun C htor =>
    hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr
      (SimpleDynkinType.isTorsionPrime_imp_isBadPrime _ _ htor)⟩
  exact no_p_torsion_corootSpan_quot_of_not_isTorsionPrime b hp hntor hΨ hy_corootSpan hpy

/-! #### Combinatorial Steinberg Characterisation of Torsion Primes -/

/-- **Steinberg's combinatorial characterisation of torsion primes of a `RootDatum P`**
(Steinberg 1975, Theorem 2.28):
For any finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)` (with `X` finite rank over `ℤ`) and prime `p`,
`p` is not a torsion prime of `P` if and only if `Y ⧸ ℤΨ^∨` has no `p`-torsion for every closed
subsystem `Ψ ⊆ Φ`. -/
theorem not_isTorsionPrimeRootDatum_iff_no_closed_coroot_p_torsion
    {ι : Type*} [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] {p : ℕ} (hp : p.Prime) :
    ¬ IsTorsionPrimeRootDatum P p ↔
      ∀ (Ψ : Set ι), IsClosedSubsystem P Ψ →
        ∀ q : Y ⧸ subsystemCorootSpan P Ψ, p • q = 0 → q = 0 := by
  constructor
  · intro hntor Ψ hΨ q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (subsystemCorootSpan P Ψ) q
    rw [Submodule.Quotient.mk_eq_zero]
    have hpy : p • y ∈ subsystemCorootSpan P Ψ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa [Submodule.Quotient.mk_smul] using hq
    -- Step 1: `Y ⧸ ℤΦ^∨` has no `p`-torsion, so `y ∈ ℤΦ^∨`.
    have hy_corootSpan : y ∈ P.corootSpan ℤ := by
      rw [← Submodule.Quotient.mk_eq_zero (p := P.corootSpan ℤ)]
      by_contra hne
      apply hntor
      refine ⟨hp, Or.inr ⟨Submodule.Quotient.mk y, hne, ?_⟩⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact subsystemCorootSpan_le_corootSpan P Ψ hpy
    -- Step 2: `p` is not a torsion prime of `Φ`, so `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion.
    obtain ⟨b⟩ := nonempty_base_of_rootDatum P
    have hntor_comp : ∀ C : Component b, ¬ (compDynkinType b C).IsTorsionPrime p := fun C htor =>
      hntor ⟨hp, Or.inl ⟨hp, b, C, (comp_isTorsionPrime_iff b C hp).mpr htor⟩⟩
    exact no_p_torsion_corootSpan_quot_of_not_isTorsionPrime b hp hntor_comp hΨ hy_corootSpan hpy
  · intro hno htor
    rcases htor.2 with ⟨_, b, C, j, hj_dvd⟩ | ⟨q, hq0, hqp⟩
    · -- Construct the explicit closed subsystem `Ψ ⊆ ι`:
      -- `extSubsystem` on component `C` at vertex `j`, and all roots on other components.
      classical
      let P_C := restrictComponent b C
      have : P_C.IsReduced := isReduced_restrictSubsystem P (compRoots b C) (isClosedSubsystem_compRoots b C)
      let b_C := compBase b C
      have : Subsingleton (Component b_C) := subsingleton_component_compBase b C
      obtain ⟨eC, heC⟩ := compBase_support_equiv b C
      let C₀ : Component b_C := Quotient.mk (cartanSetoid b_C) (eC j)
      let θ := highestRootOfComp b C
      let Ψ : Set ι := {γ : ι | compOfRoot b γ ≠ C ∨ rootCoeff b θ j.1 ∣ rootCoeff b γ j.1}
      have hΨ : IsClosedSubsystem P Ψ :=
        { neg_mem := by
            intro u v hu hv
            have hv_eq : v = P.reflectionPerm u u := P.root.injective (by
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hv])
            change compOfRoot b v ≠ C ∨ rootCoeff b θ j.1 ∣ rootCoeff b v j.1
            rw [hv_eq, compOfRoot_neg, rootCoeff_neg]
            rcases hu with hne | hdvd
            · exact Or.inl hne
            · exact Or.inr (dvd_neg.mpr hdvd)
          add_mem := by
            intro u v w hu hv hw
            change compOfRoot b w ≠ C ∨ rootCoeff b θ j.1 ∣ rootCoeff b w j.1
            rw [rootCoeff_add b hw j.1]
            by_cases hwC : compOfRoot b w = C
            · -- Check `u` and `v`: if `u ∉ C`, then `rootCoeff b u j.1 = 0` (trivially divisible).
              have hd_u : rootCoeff b θ j.1 ∣ rootCoeff b u j.1 := by
                rcases hu with hne | hdvd
                · rw [rootCoeff_eq_zero_of_comp_ne b (i := u) (by rw [j.2]; exact Ne.symm hne)]
                  exact dvd_zero _
                · exact hdvd
              have hd_v : rootCoeff b θ j.1 ∣ rootCoeff b v j.1 := by
                rcases hv with hne | hdvd
                · rw [rootCoeff_eq_zero_of_comp_ne b (i := v) (by rw [j.2]; exact Ne.symm hne)]
                  exact dvd_zero _
                · exact hdvd
              exact Or.inr (dvd_add hd_u hd_v)
            · exact Or.inl hwC }
      -- Show `c' := corootCoeff b θ j.1` satisfies `p ∣ c'`, `0 < c'`, and `∀ γ ∈ Ψ, c' ∣ corootCoeff b γ j.1`.
      let c' := corootCoeff b θ j.1
      have hc'_pos : 0 < c' := by
        have hpos_r : 0 < rootCoeff b θ j.1 :=
          rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
            (pairing_highestRootOfComp_nonneg b C) j
        let : Fintype ι := Fintype.ofFinite ι
        have hrel := rootForm_mul_corootCoeff b θ j.1
        have hLθ : 0 < P.RootForm (P.root θ) (P.root θ) := by
          obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq θ
          have : P.RootForm (P.root θ) (P.root θ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
          omega
        have hLj : 0 < P.RootForm (P.root j.1.1) (P.root j.1.1) := by
          obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq j.1.1
          have : P.RootForm (P.root j.1.1) (P.root j.1.1) = r := by simpa [RootPairing.posRootForm] using hreq.symm
          omega
        nlinarith
      have hdiv_all : ∀ γ ∈ Ψ, c' ∣ corootCoeff b γ j.1 := by
        intro γ hγ
        let : Fintype ι := Fintype.ofFinite ι
        rcases hγ with hne | hdvd
        · have hrel := rootForm_mul_corootCoeff b γ j.1
          rw [rootCoeff_eq_zero_of_comp_ne b (by rw [j.2]; exact Ne.symm hne), zero_mul] at hrel
          have hLγ : P.RootForm (P.root γ) (P.root γ) ≠ 0 := by
            obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
            have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
            omega
          rw [(mul_eq_zero.mp hrel).resolve_left hLγ]; exact dvd_zero _
        · -- Same `L_θ = d_m * L_γ` argument on component `C`.
          by_cases hγC : compOfRoot b γ = C
          · let t := compDynkinType b C
            let e := compEquiv b C
            obtain ⟨j', hj'⟩ := exists_mem_compSupport_rootForm_eq b hγC
            let m : Fin t.rank := e.symm j'
            have hm_eq : P.RootForm (P.root γ) (P.root γ) = P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by
              simpa [m] using hj'
            have hcoeff_r := (highestRootOfComp_coeffs_eq b C).2 m
            have hcoeff_c := (highestRootOfComp_coeffs_eq b C).1 m
            have hrel_m := rootForm_mul_corootCoeff b θ (e m).1
            have hdm := SimpleDynkinType.dualSymmetriser_mul_highestCorootCoeff (compDynkinType_isCanonical b C) m
            have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
              have h1 : 0 < rootCoeff b θ (e m).1 :=
                rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
                  (pairing_highestRootOfComp_nonneg b C) (e m)
              have h3 : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
                exact_mod_cast hdm
              have hd : (0 : ℤ) < (t.dualSymmetriser m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetriser_pos t m)
              nlinarith
            have hLθ_eq : P.RootForm (P.root θ) (P.root θ) =
                (t.dualSymmetriser m : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
              rw [hm_eq]; rw [hcoeff_r, hcoeff_c] at hrel_m
              have hdmZ : (t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
                exact_mod_cast hdm
              have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
                  ((t.dualSymmetriser m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
                    (t.highestCorootCoeff m : ℤ) := by
                calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
                    = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel_m
                  _ = ((t.dualSymmetriser m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
                        P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by rw [← hdmZ]
                  _ = _ := by ring
              exact mul_right_cancel₀ (ne_of_gt hcm_pos) hmul
            obtain ⟨q, hq⟩ := hdvd
            have hrel_θj := rootForm_mul_corootCoeff b θ j.1
            have hrel_γj := rootForm_mul_corootCoeff b γ j.1
            have hLγ_pos : 0 < P.RootForm (P.root γ) (P.root γ) := by
              obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
              have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
              omega
            refine ⟨q * (t.dualSymmetriser m : ℤ), ?_⟩
            have hmul : P.RootForm (P.root γ) (P.root γ) * corootCoeff b γ j.1 =
                P.RootForm (P.root γ) (P.root γ) * (c' * (q * (t.dualSymmetriser m : ℤ))) := by
              dsimp only [c']
              rw [hLθ_eq] at hrel_θj
              rw [hrel_γj, hq]
              linear_combination -q * hrel_θj
            exact mul_left_cancel₀ (ne_of_gt hLγ_pos) hmul
          · have hrel := rootForm_mul_corootCoeff b γ j.1
            rw [rootCoeff_eq_zero_of_comp_ne b (by rw [j.2]; exact Ne.symm hγC), zero_mul] at hrel
            have hLγ : P.RootForm (P.root γ) (P.root γ) ≠ 0 := by
              obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
              have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
              omega
            rw [(mul_eq_zero.mp hrel).resolve_left hLγ]; exact dvd_zero _
      -- Every element of `subsystemCorootSpan P Ψ` has `j`-th coordinate in `b.flip.toWeightBasisInt` divisible by `c'`.
      let j' : b.flip.support := ⟨j.1.1, j.1.2⟩
      have hdiv_span : ∀ v ∈ subsystemCorootSpan P Ψ, ∀ hv : v ∈ P.flip.rootSpan ℤ,
          c' ∣ b.flip.toWeightBasisInt.repr ⟨v, hv⟩ j' := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨γ, hγ, rfl⟩ hv'; exact hdiv_all γ hγ
        · intro hv'
          have hz : b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) j' = 0 := by rw [map_zero]; rfl
          change c' ∣ b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) j'
          rw [hz]; exact dvd_zero _
        · intro v₁ v₂ h1 h2 ih1 ih2 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have hv2 : v₂ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h2
          have : (⟨v₁ + v₂, hv'⟩ : P.flip.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
          rw [this, map_add, add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
      -- Witness element `y₀ := (c' / p) • P.coroot j.1.1`: `p • y₀ = c' • P.coroot j.1.1 ∈ ℤΨ^∨`,
      -- while `y₀ ∉ ℤΨ^∨`.
      obtain ⟨k, hk⟩ := hj_dvd
      have hk_pos : 0 < k := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        nlinarith
      let y₀ : Y := k • P.coroot j.1.1
      have hpy₀_mem : p • y₀ ∈ subsystemCorootSpan P Ψ := by
        have heq_c' : p • y₀ = c' • P.coroot j.1.1 := by
          dsimp only [y₀]; rw [← natCast_zsmul, smul_smul, ← hk]
        rw [heq_c']
        -- Express `c' • P.coroot j.1.1 = P.coroot θ - ∑_{l ≠ j.1} corootCoeff b θ l • P.coroot l`.
        have hθ_mem : P.coroot θ ∈ subsystemCorootSpan P Ψ :=
          Submodule.subset_span ⟨θ, Or.inr dvd_rfl, rfl⟩
        have hrest_mem : ∑ l ∈ Finset.univ.erase j.1, corootCoeff b θ l • P.coroot l.1 ∈
            subsystemCorootSpan P Ψ := by
          refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l.1, ?_, rfl⟩)
          have hlj : l ≠ j.1 := (Finset.mem_erase.mp hl).1
          right
          rw [rootCoeff_of_mem_support]; simp [Ne.symm hlj]
        have hsum_eq : P.coroot θ = c' • P.coroot j.1.1 +
            ∑ l ∈ Finset.univ.erase j.1, corootCoeff b θ l • P.coroot l.1 := by
          rw [coroot_eq_sum_corootCoeff b θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j.1)]
        have hsub : c' • P.coroot j.1.1 = P.coroot θ -
            ∑ l ∈ Finset.univ.erase j.1, corootCoeff b θ l • P.coroot l.1 := eq_sub_of_add_eq hsum_eq.symm
        rw [hsub]
        exact Submodule.sub_mem _ hθ_mem hrest_mem
      have hy₀_mem : y₀ ∈ subsystemCorootSpan P Ψ := by
        rw [← Submodule.Quotient.mk_eq_zero]
        refine hno Ψ hΨ (Submodule.Quotient.mk y₀) ?_
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact hpy₀_mem
      have hy₀_span : y₀ ∈ P.flip.rootSpan ℤ :=
        Submodule.smul_mem _ k (Submodule.subset_span ⟨j.1.1, rfl⟩)
      have hdiv_k := hdiv_span y₀ hy₀_mem hy₀_span
      have hrepr_y₀ : b.flip.toWeightBasisInt.repr ⟨y₀, hy₀_span⟩ j' = k := by
        have h1 : (⟨y₀, hy₀_span⟩ : P.flip.rootSpan ℤ) = k • P.flip.rootSpanMem ℤ j.1.1 := rfl
        rw [h1, map_zsmul, smul_apply, smul_eq_mul]
        change k * rootCoeff b.flip j'.1 j' = k
        rw [rootCoeff_of_mem_support]
        simp
      rw [hrepr_y₀] at hdiv_k
      have hle := Int.le_of_dvd hk_pos hdiv_k
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      nlinarith
    · -- `q : Y ⧸ P.corootSpan ℤ` is nonzero `p`-torsion, contradicting `hno Set.univ`.
      have huniv_closed : IsClosedSubsystem P Set.univ :=
        { neg_mem := fun _ _ => trivial, add_mem := fun _ _ _ => trivial }
      have hspan_univ : subsystemCorootSpan P Set.univ = P.corootSpan ℤ := by
        simp [subsystemCorootSpan, RootPairing.corootSpan]
      apply hq0
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (P.corootSpan ℤ) q
      rw [Submodule.Quotient.mk_eq_zero, ← hspan_univ, ← Submodule.Quotient.mk_eq_zero]
      refine hno Set.univ huniv_closed (Submodule.Quotient.mk y) ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hspan_univ]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hqp
      exact hqp

end MainHerpelTheorems

end GroupScheme

end AlgebraicGeometry
