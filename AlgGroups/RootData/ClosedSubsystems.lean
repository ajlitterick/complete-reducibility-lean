/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DatumPrimes
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod

/-!
# Closed subsystems of a root datum

Closed subsystems, their stability under reflections, the action of the Weyl group on them, and their decomposition along the components.
-/

open Matrix Function Relation

namespace AlgebraicGeometry
namespace GroupScheme

universe u

/-! ### Closed Subsystems, Reflection Stability, Full-Lattice Criterion, and Component Splitting -/

section ClosedSubsystems

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

lemma subsystemRootSpan_le_rootSpan (P : RootDatum ι X Y) (Ψ : Set ι) :
    subsystemRootSpan P Ψ ≤ P.rootSpan ℤ :=
  Submodule.span_mono (Set.image_subset_range _ _)

lemma subsystemCorootSpan_le_corootSpan (P : RootDatum ι X Y) (Ψ : Set ι) :
    subsystemCorootSpan P Ψ ≤ P.corootSpan ℤ :=
  Submodule.span_mono (Set.image_subset_range _ _)

lemma coroot_reflectionPerm_self (P : RootDatum ι X Y) (α : ι) :
    P.coroot (P.reflectionPerm α α) = -P.coroot α := by
  change P.flip.root (P.flip.reflectionPerm α α) = -P.flip.root α
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

lemma exists_dual_ne_zero_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace K V
  by_contra hall
  push Not at hall
  apply hv
  apply b.repr.injective
  ext i
  simpa [Module.Basis.coord_apply] using hall (b.coord i)

/-- Reflection stability of any closed subsystem `Ψ ⊆ ι` of a finite reduced `RootDatum P`. -/
lemma IsClosedSubsystem.reflectionPerm_mem [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ) {α β : ι} (hα : α ∈ Ψ) (hβ : β ∈ Ψ) :
    P.reflectionPerm α β ∈ Ψ := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  -- Helper: when `P.pairingIn ℤ j i ≥ 0` and `i, j ∈ Ψ`, `P.reflectionPerm i j ∈ Ψ`.
  have hnonneg : ∀ {i j : ι}, i ∈ Ψ → j ∈ Ψ → 0 ≤ P.pairingIn ℤ j i →
      P.reflectionPerm i j ∈ Ψ := by
    intro i j hi hj hpair
    by_cases hli : LinearIndependent ℤ ![P.root i, P.root j]
    · have hbot_ge : (P.pairingIn ℤ j i).toNat ≤ P.chainBotCoeff i j := by
        have hsub := P.chainBotCoeff_sub_chainTopCoeff hli
        omega
      have hneg_i : P.reflectionPerm i i ∈ Ψ :=
        hΨ.neg_mem hi (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
      have hstep : ∀ n : ℕ, n ≤ (P.pairingIn ℤ j i).toNat →
          ∃ k ∈ Ψ, P.root k = P.root j - (n : ℤ) • P.root i := by
        intro n
        induction n with
        | zero =>
          intro _
          exact ⟨j, hj, by simp⟩
        | succ m ih =>
          intro hm
          obtain ⟨k, hkΨ, hk_eq⟩ := ih (Nat.le_of_succ_le hm)
          have hmem_range : P.root j - (m + 1) • P.root i ∈ Set.range P.root :=
            (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).mpr (le_trans hm hbot_ge)
          obtain ⟨k', hk'⟩ := hmem_range
          have hk'_eq : P.root k' = P.root k + P.root (P.reflectionPerm i i) := by
            rw [hk', hk_eq, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
              natCast_zsmul, add_smul, one_smul]
            abel
          refine ⟨k', hΨ.add_mem hkΨ hneg_i hk'_eq, ?_⟩
          rw [hk', natCast_zsmul]
      obtain ⟨k, hkΨ, hk_eq⟩ := hstep (P.pairingIn ℤ j i).toNat le_rfl
      have hroot_eq : P.root (P.reflectionPerm i j) = P.root k := by
        rw [hk_eq, RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
          RootPairing.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]
        have hnat : ((P.pairingIn ℤ j i).toNat : ℤ) = P.pairingIn ℤ j i := Int.toNat_of_nonneg hpair
        rw [hnat]
        rfl
      rwa [P.root.injective hroot_eq]
    · rcases RootPairing.IsReduced.eq_or_eq_neg i j hli with heq | heq
      · have hij : i = j := P.root.injective heq
        subst hij
        exact hΨ.neg_mem hi (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
      · have hroot : P.root (P.reflectionPerm i j) = -P.root j := by
          have hj_eq : j = P.reflectionPerm i i := P.root.injective (by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, heq, neg_neg])
          rw [hj_eq, RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, map_neg, RootPairing.reflection_apply_self]
        exact hΨ.neg_mem hj hroot
  by_cases hp : 0 ≤ P.pairingIn ℤ β α
  · exact hnonneg hα hβ hp
  · have hneg_α : P.reflectionPerm α α ∈ Ψ :=
      hΨ.neg_mem hα (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
    have hp' : 0 ≤ P.pairingIn ℤ β (P.reflectionPerm α α) := by
      rw [RootPairing.pairingIn_reflectionPerm_self_right]; omega
    have hmem := hnonneg hneg_α hβ hp'
    have hsame : P.reflectionPerm (P.reflectionPerm α α) β = P.reflectionPerm α β := by
      apply P.root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply, RootPairing.reflection_apply,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      change P.root β - P.toLinearMap (P.root β) (P.coroot (P.reflectionPerm α α)) • (-P.root α) =
        P.root β - P.toLinearMap (P.root β) (P.coroot α) • P.root α
      rw [coroot_reflectionPerm_self P α, map_neg, neg_smul, smul_neg, neg_neg]
    rwa [hsame] at hmem

/-- Restrict a finite reduced `RootDatum P` to a closed subsystem `Ψ ⊆ ι`. -/
noncomputable def restrictSubsystem [Finite ι] (P : RootDatum ι X Y) [P.IsReduced]
    (Ψ : Set ι) (hΨ : IsClosedSubsystem P Ψ) : RootDatum Ψ X Y where
  toLinearMap := P.toLinearMap
  isPerfPair_toLinearMap := P.isPerfPair_toLinearMap
  root := ⟨fun α => P.root α.1, fun α β h => Subtype.ext (P.root.injective h)⟩
  coroot := ⟨fun α => P.coroot α.1, fun α β h => Subtype.ext (P.coroot.injective h)⟩
  root_coroot_two α := P.root_coroot_two α.1
  reflectionPerm α :=
    { toFun := fun β => ⟨P.reflectionPerm α.1 β.1, hΨ.reflectionPerm_mem α.2 β.2⟩
      invFun := fun β => ⟨P.reflectionPerm α.1 β.1, hΨ.reflectionPerm_mem α.2 β.2⟩
      left_inv := fun β => Subtype.ext (by
        have h := P.reflectionPerm_inv α.1
        change P.reflectionPerm α.1 (P.reflectionPerm α.1 β.1) = β.1
        have h2 := congrArg (fun e : Equiv.Perm ι => e β.1) (mul_inv_cancel (P.reflectionPerm α.1))
        simpa [h] using h2)
      right_inv := fun β => Subtype.ext (by
        have h := P.reflectionPerm_inv α.1
        change P.reflectionPerm α.1 (P.reflectionPerm α.1 β.1) = β.1
        have h2 := congrArg (fun e : Equiv.Perm ι => e β.1) (mul_inv_cancel (P.reflectionPerm α.1))
        simpa [h] using h2) }
  reflectionPerm_root α β := P.reflectionPerm_root α.1 β.1
  reflectionPerm_coroot α β := P.reflectionPerm_coroot α.1 β.1

lemma isReduced_restrictSubsystem [Finite ι] (P : RootDatum ι X Y) [P.IsReduced]
    (Ψ : Set ι) (hΨ : IsClosedSubsystem P Ψ) : (restrictSubsystem P Ψ hΨ).IsReduced := by
  constructor
  intro α β hdep
  exact RootPairing.IsReduced.eq_or_eq_neg α.1 β.1 hdep

lemma rootSpan_restrictSubsystem [Finite ι] (P : RootDatum ι X Y) [P.IsReduced]
    (Ψ : Set ι) (hΨ : IsClosedSubsystem P Ψ) :
    (restrictSubsystem P Ψ hΨ).rootSpan ℤ = subsystemRootSpan P Ψ := by
  simp only [RootPairing.rootSpan, subsystemRootSpan]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

lemma corootSpan_restrictSubsystem [Finite ι] (P : RootDatum ι X Y) [P.IsReduced]
    (Ψ : Set ι) (hΨ : IsClosedSubsystem P Ψ) :
    (restrictSubsystem P Ψ hΨ).corootSpan ℤ = subsystemCorootSpan P Ψ := by
  simp only [RootPairing.corootSpan, subsystemCorootSpan]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

/-- **Full-lattice criterion for closed subsystems**: if `Ψ ⊆ ι` is a closed subsystem of a finite
reduced `RootDatum P` with `ℤΨ = ℤΦ`, then `Ψ = Set.univ`. -/
theorem eq_univ_of_closed_of_rootSpan_eq [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ) (hspan : subsystemRootSpan P Ψ = P.rootSpan ℤ) :
    Ψ = Set.univ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  -- First, since `Ψ` is closed under negation, `subsystemRootSpan P Ψ = AddSubmonoid.closure (P.root '' Ψ)`.
  have hmem_list : ∀ x ∈ subsystemRootSpan P Ψ, ∃ l : List Ψ, (l.map fun β => P.root β.1).sum = x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨β, hβ, rfl⟩
      exact ⟨[⟨β, hβ⟩], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro u v _ _ ⟨lu, hlu⟩ ⟨lv, hlv⟩
      exact ⟨lu ++ lv, by rw [List.map_append, List.sum_append, hlu, hlv]⟩
    · rintro r u _ ⟨lu, hlu⟩
      have hneg_list : ∀ l : List Ψ, ∃ l' : List Ψ,
          (l'.map fun β => P.root β.1).sum = -(l.map fun β => P.root β.1).sum := by
        intro l
        induction l with
        | nil => exact ⟨[], by simp⟩
        | cons a t ih =>
          obtain ⟨t', ht'⟩ := ih
          have hna : P.reflectionPerm a.1 a.1 ∈ Ψ :=
            hΨ.neg_mem a.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
          refine ⟨⟨P.reflectionPerm a.1 a.1, hna⟩ :: t', ?_⟩
          simp only [List.map_cons, List.sum_cons, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, ht']
          abel
      have hnat_list : ∀ (n : ℕ) (l : List Ψ), ∃ l' : List Ψ,
          (l'.map fun β => P.root β.1).sum = (n : ℤ) • (l.map fun β => P.root β.1).sum := by
        intro n l
        induction n with
        | zero => exact ⟨[], by simp⟩
        | succ k ih =>
          obtain ⟨lk, hlk⟩ := ih
          refine ⟨l ++ lk, ?_⟩
          simp only [List.map_append, List.sum_append, hlk, Nat.cast_succ, add_smul, one_smul, add_comm]
      rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
      · obtain ⟨l', hl'⟩ := hnat_list n lu
        exact ⟨l', by rw [hl', hlu]⟩
      · obtain ⟨l₁, hl₁⟩ := hnat_list n lu
        obtain ⟨l₂, hl₂⟩ := hneg_list l₁
        exact ⟨l₂, by rw [hl₂, hl₁, hlu, neg_smul]⟩
  -- Strong induction on list length to show every root `α : ι` belongs to `Ψ`.
  have hrec : ∀ n : ℕ, ∀ (α : ι) (l : List Ψ), l.length = n →
      (l.map fun β => P.root β.1).sum = P.root α → α ∈ Ψ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro α l hlen hsum
      cases l with
      | nil =>
        simp only [List.map_nil, List.sum_nil] at hsum
        exact absurd hsum.symm (P.ne_zero α)
      | cons b t =>
        cases t with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
          rw [← P.root.injective hsum]
          exact b.2
        | cons b₂ t' =>
          -- `P.RootForm (P.root α) (P.root α) > 0`, so some `β ∈ b :: b₂ :: t'` has positive inner product with `α`.
          have hpos_self : 0 < P.RootForm (P.root α) (P.root α) := by
            obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq α
            have : P.RootForm (P.root α) (P.root α) = s := by
              simpa [RootPairing.posRootForm] using hseq.symm
            omega
          have hform_sum : ((b :: b₂ :: t').map fun β => P.RootForm (P.root α) (P.root β.1)).sum =
              P.RootForm (P.root α) (P.root α) := by
            have hlin : ∀ L : List Ψ,
                (L.map fun β => P.RootForm (P.root α) (P.root β.1)).sum =
                  P.RootForm (P.root α) (L.map fun β => P.root β.1).sum := fun L => by
              induction L with
              | nil => simp
              | cons x xs ihL =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ihL]
            rw [hlin, hsum]
          have hex_pos : ∃ β ∈ (b :: b₂ :: t'), 0 < P.RootForm (P.root α) (P.root β.1) := by
            by_contra hall
            push Not at hall
            have hle : ((b :: b₂ :: t').map fun β => P.RootForm (P.root α) (P.root β.1)).sum ≤ 0 := by
              generalize (b :: b₂ :: t') = L at hall ⊢
              induction L with
              | nil => simp
              | cons x xs ihL =>
                simp only [List.map_cons, List.sum_cons]
                have hx : P.RootForm (P.root α) (P.root x.1) ≤ 0 := hall x (List.mem_cons_self ..)
                have hxs : (xs.map fun β => P.RootForm (P.root α) (P.root β.1)).sum ≤ 0 :=
                  ihL fun y hy => hall y (List.mem_cons_of_mem _ hy)
                omega
            linarith
          obtain ⟨β, hβ_mem, hβ_pos⟩ := hex_pos
          by_cases hαβ : α = β.1
          · rw [hαβ]; exact β.2
          · have hpair_pos : 0 < P.pairingIn ℤ α β.1 := by
              have h2 := (P.posRootForm ℤ).toInvariantForm.two_mul_apply_root_root α β.1
              change 2 * P.RootForm (P.root α) (P.root β.1) =
                P.pairing α β.1 * P.RootForm (P.root β.1) (P.root β.1) at h2
              have hLβ : 0 < P.RootForm (P.root β.1) (P.root β.1) := by
                obtain ⟨s, hs, hseq⟩ := (P.posRootForm ℤ).exists_pos_eq β.1
                have : P.RootForm (P.root β.1) (P.root β.1) = s := by
                  simpa [RootPairing.posRootForm] using hseq.symm
                omega
              have hp : P.pairingIn ℤ α β.1 = P.pairing α β.1 := P.algebraMap_pairingIn ℤ _ _
              nlinarith
            obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos hαβ
            -- Erase one copy of `β` from `b :: b₂ :: t'`.
            let l' := (b :: b₂ :: t').erase β
            have hl'_len : l'.length < n := by
              rw [← hlen, List.length_erase_of_mem hβ_mem]
              simp
            have hl'_sum : (l'.map fun x => P.root x.1).sum = P.root γ := by
              have hadd_sum : P.root β.1 + (l'.map fun x => P.root x.1).sum =
                  ((b :: b₂ :: t').map fun x => P.root x.1).sum := by
                have hperm := List.perm_cons_erase hβ_mem
                have hmap_perm := hperm.map (fun x : Ψ => P.root x.1)
                simpa only [List.map_cons, List.sum_cons, l'] using hmap_perm.sum_eq.symm
              rw [hsum] at hadd_sum
              rw [hγ]
              exact eq_sub_of_add_eq' hadd_sum
            have hγΨ : γ ∈ Ψ := ih l'.length hl'_len γ l' rfl hl'_sum
            have hα_eq : P.root α = P.root γ + P.root β.1 := by rw [hγ]; abel
            exact hΨ.add_mem hγΨ β.2 hα_eq
  ext α
  simp only [Set.mem_univ, iff_true]
  have hα_mem : P.root α ∈ subsystemRootSpan P Ψ := by
    rw [hspan]; exact Submodule.subset_span ⟨α, rfl⟩
  obtain ⟨l, hl⟩ := hmem_list (P.root α) hα_mem
  exact hrec l.length α l rfl hl

/-! #### Weyl group action on closed subsystems -/

/-- The image of a root subset `Ψ ⊆ ι` under `w : P.weylGroup`. -/
def weylImage {P : RootDatum ι X Y} (w : P.weylGroup) (Ψ : Set ι) : Set ι :=
  w.1.indexEquiv '' Ψ

lemma IsClosedSubsystem.weylImage {P : RootDatum ι X Y} {Ψ : Set ι}
    (hΨ : IsClosedSubsystem P Ψ) (w : P.weylGroup) :
    IsClosedSubsystem P (GroupScheme.weylImage w Ψ) where
  neg_mem := by
    rintro _ j ⟨i, hi, rfl⟩ hroot
    refine ⟨w.1.indexEquiv.symm j, hΨ.neg_mem hi ?_, w.1.indexEquiv.apply_symm_apply j⟩
    have h1 : w.1.weightMap (P.root (w.1.indexEquiv.symm j)) = w.1.weightMap (-P.root i) := by
      rw [RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply, hroot, map_neg,
        RootPairing.Hom.root_weightMap_apply]
    exact w.1.bijective_weightMap.1 h1
  add_mem := by
    rintro _ _ k ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hroot
    refine ⟨w.1.indexEquiv.symm k, hΨ.add_mem hi hj ?_, w.1.indexEquiv.apply_symm_apply k⟩
    have h1 : w.1.weightMap (P.root (w.1.indexEquiv.symm k)) = w.1.weightMap (P.root i + P.root j) := by
      rw [RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply, hroot, map_add,
        RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply]
    exact w.1.bijective_weightMap.1 h1

lemma weylImage_mul {P : RootDatum ι X Y} (w₁ w₂ : P.weylGroup) (Ψ : Set ι) :
    weylImage (w₁ * w₂) Ψ = weylImage w₁ (weylImage w₂ Ψ) := by
  ext α
  simp only [weylImage, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨w₂.1.indexEquiv β, ⟨β, hβ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, rfl⟩

lemma subsystemRootSpan_weylImage {P : RootDatum ι X Y} (w : P.weylGroup) (Ψ : Set ι) :
    subsystemRootSpan P (weylImage w Ψ) = (subsystemRootSpan P Ψ).map w.1.weightMap := by
  simp only [subsystemRootSpan, Submodule.map_span]
  congr 1
  ext x
  simp only [weylImage, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨P.root α, ⟨α, hα, rfl⟩, RootPairing.Hom.root_weightMap_apply P P α w.1.toHom⟩
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨w.1.indexEquiv α, ⟨α, hα, rfl⟩, (RootPairing.Hom.root_weightMap_apply P P α w.1.toHom).symm⟩

lemma subsystemCorootSpan_weylImage {P : RootDatum ι X Y} (w : P.weylGroup) (Ψ : Set ι) :
    subsystemCorootSpan P (weylImage w Ψ) = (subsystemCorootSpan P Ψ).comap w.1.coweightMap := by
  have heq : P.coroot '' weylImage w Ψ = w.1.coweightMap ⁻¹' (P.coroot '' Ψ) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, weylImage]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨α, hα, (by
        have h := RootPairing.Hom.coroot_coweightMap_apply P P (w.1.indexEquiv α) w.1.toHom
        simpa using h.symm)⟩
    · rintro ⟨α, hα, hy⟩
      refine ⟨w.1.indexEquiv α, ⟨α, hα, rfl⟩, ?_⟩
      apply w.1.bijective_coweightMap.1
      rw [← hy]
      have h := RootPairing.Hom.coroot_coweightMap_apply P P (w.1.indexEquiv α) w.1.toHom
      simpa using h
  -- Since `w.1.coweightMap` is bijective, `span (f⁻¹' S) = (span S).comap f`.
  let e : Y ≃ₗ[ℤ] Y := LinearEquiv.ofBijective w.1.coweightMap w.1.bijective_coweightMap
  have h1 : subsystemCorootSpan P (weylImage w Ψ) =
      Submodule.span ℤ (e.symm.toLinearMap '' (P.coroot '' Ψ)) := by
    simp only [subsystemCorootSpan]
    congr 1
    rw [heq]
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hy; exact ⟨e y, hy, e.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      change e (e.symm z) ∈ P.coroot '' Ψ
      simpa [e.apply_symm_apply] using hz
  rw [h1, ← Submodule.map_span]
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, subsystemCorootSpan]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change e (e.symm z) ∈ Submodule.span ℤ (P.coroot '' Ψ)
    simpa [e.apply_symm_apply] using hz
  · intro hy; exact ⟨e y, hy, e.symm_apply_apply y⟩

lemma rootSpan_map_weyl {P : RootDatum ι X Y} (w : P.weylGroup) :
    (P.rootSpan ℤ).map w.1.weightMap = P.rootSpan ℤ := by
  have h := subsystemRootSpan_weylImage w Set.univ
  have huniv : weylImage w Set.univ = Set.univ := Set.image_univ_of_surjective w.1.indexEquiv.surjective
  simpa [subsystemRootSpan, RootPairing.rootSpan, huniv] using h.symm

lemma corootSpan_comap_weyl {P : RootDatum ι X Y} (w : P.weylGroup) :
    (P.corootSpan ℤ).comap w.1.coweightMap = P.corootSpan ℤ := by
  have h := subsystemCorootSpan_weylImage w Set.univ
  have huniv : weylImage w Set.univ = Set.univ := Set.image_univ_of_surjective w.1.indexEquiv.surjective
  simpa [subsystemCorootSpan, RootPairing.corootSpan, RootPairing.rootSpan, huniv] using h.symm

/-- `ℤΦ ⧸ ℤΨ` has no `p`-torsion iff `ℤΦ ⧸ ℤ(wΨ)` has no `p`-torsion. -/
lemma no_p_torsion_rootSpan_quot_weylImage_iff {P : RootDatum ι X Y} (w : P.weylGroup)
    (Ψ : Set ι) {p : ℕ} :
    (∀ x ∈ P.rootSpan ℤ, p • x ∈ subsystemRootSpan P Ψ → x ∈ subsystemRootSpan P Ψ) ↔
    (∀ x ∈ P.rootSpan ℤ, p • x ∈ subsystemRootSpan P (weylImage w Ψ) →
      x ∈ subsystemRootSpan P (weylImage w Ψ)) := by
  let e : X ≃ₗ[ℤ] X := LinearEquiv.ofBijective w.1.weightMap w.1.bijective_weightMap
  have he_span : ∀ x, e x ∈ P.rootSpan ℤ ↔ x ∈ P.rootSpan ℤ := fun x => by
    constructor
    · intro hx
      rw [← rootSpan_map_weyl w] at hx
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
      rwa [← e.injective hyx]
    · intro hx
      rw [← rootSpan_map_weyl w]
      exact Submodule.mem_map_of_mem hx
  have he_sub : ∀ x, e x ∈ subsystemRootSpan P (weylImage w Ψ) ↔ x ∈ subsystemRootSpan P Ψ := fun x => by
    rw [subsystemRootSpan_weylImage]
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
      rwa [← e.injective hyx]
    · intro hx; exact Submodule.mem_map_of_mem hx
  constructor
  · intro h x hx hpx
    have hx' : e.symm x ∈ P.rootSpan ℤ := (he_span (e.symm x)).mp (by simpa using hx)
    have hpx' : p • e.symm x ∈ subsystemRootSpan P Ψ :=
      (he_sub _).mp (by simpa [map_nsmul] using hpx)
    exact (he_sub (e.symm x)).mpr (h _ hx' hpx') |> fun h' => by simpa using h'
  · intro h x hx hpx
    exact (he_sub x).mp (h (e x) ((he_span x).mpr hx) (by rw [← map_nsmul]; exact (he_sub _).mpr hpx))

/-- `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion iff `ℤΦ^∨ ⧸ ℤ(wΨ)^∨` has no `p`-torsion. -/
lemma no_p_torsion_corootSpan_quot_weylImage_iff {P : RootDatum ι X Y} (w : P.weylGroup)
    (Ψ : Set ι) {p : ℕ} :
    (∀ y ∈ P.corootSpan ℤ, p • y ∈ subsystemCorootSpan P Ψ → y ∈ subsystemCorootSpan P Ψ) ↔
    (∀ y ∈ P.corootSpan ℤ, p • y ∈ subsystemCorootSpan P (weylImage w Ψ) →
      y ∈ subsystemCorootSpan P (weylImage w Ψ)) := by
  let e : Y ≃ₗ[ℤ] Y := LinearEquiv.ofBijective w.1.coweightMap w.1.bijective_coweightMap
  have he_span : ∀ y, e y ∈ P.corootSpan ℤ ↔ y ∈ P.corootSpan ℤ := fun y => by
    have h := corootSpan_comap_weyl w
    simpa [Submodule.mem_comap, e] using (SetLike.ext_iff.mp h y)
  have he_sub : ∀ y, y ∈ subsystemCorootSpan P (weylImage w Ψ) ↔ e y ∈ subsystemCorootSpan P Ψ := fun y => by
    rw [subsystemCorootSpan_weylImage]; rfl
  constructor
  · intro h y hy hpy
    exact (he_sub y).mpr (h (e y) ((he_span y).mpr hy) (by rw [← map_nsmul]; exact (he_sub _).mp hpy))
  · intro h y hy hpy
    have hy' : e.symm y ∈ P.corootSpan ℤ := (he_span (e.symm y)).mp (by simpa using hy)
    have hpy' : p • e.symm y ∈ subsystemCorootSpan P (weylImage w Ψ) :=
      (he_sub _).mpr (by simpa [map_nsmul] using hpy)
    have hres := (he_sub (e.symm y)).mp (h _ hy' hpy')
    simpa using hres

/-! #### Component splitting of closed subsystems -/

lemma isClosedSubsystem_compRoots [Finite ι] {P : RootDatum ι X Y} (b : P.Base) (C : Component b) :
    IsClosedSubsystem P (compRoots b C) where
  neg_mem := by
    intro i j hi hroot
    have hj : j = P.reflectionPerm i i := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hroot])
    rw [hj, compRoots, Set.mem_ofPred_eq, compOfRoot_neg]
    exact hi
  add_mem := by
    intro i j k hi hj hroot
    have hne : ∃ l : b.support, rootCoeff b k l ≠ 0 := by
      by_contra hall; push Not at hall
      exact P.ne_zero k (by rw [root_eq_sum_rootCoeff b k]; exact Finset.sum_eq_zero fun l _ => by rw [hall l, zero_smul])
    obtain ⟨l, hl⟩ := hne
    rw [rootCoeff_add b hroot l] at hl
    have hlC : Quotient.mk (cartanSetoid b) l = C := by
      by_contra hneC
      have hi0 : rootCoeff b i l = 0 := rootCoeff_eq_zero_of_comp_ne b (by rw [hi]; exact hneC)
      have hj0 : rootCoeff b j l = 0 := rootCoeff_eq_zero_of_comp_ne b (by rw [hj]; exact hneC)
      rw [hi0, hj0, add_zero] at hl
      exact hl rfl
    exact (compOfRoot_eq_of_rootCoeff_ne_zero b (by rwa [rootCoeff_add b hroot l])).symm.trans hlC

lemma IsClosedSubsystem.inter {P : RootDatum ι X Y} {Ψ₁ Ψ₂ : Set ι}
    (h₁ : IsClosedSubsystem P Ψ₁) (h₂ : IsClosedSubsystem P Ψ₂) :
    IsClosedSubsystem P (Ψ₁ ∩ Ψ₂) where
  neg_mem hi h := ⟨h₁.neg_mem hi.1 h, h₂.neg_mem hi.2 h⟩
  add_mem hi hj h := ⟨h₁.add_mem hi.1 hj.1 h, h₂.add_mem hi.2 hj.2 h⟩

/-- The restriction of a `RootDatum P` to a single irreducible component `C` of a base `b`. -/
noncomputable def restrictComponent [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) (C : Component b) : RootDatum (compRoots b C) X Y :=
  restrictSubsystem P (compRoots b C) (isClosedSubsystem_compRoots b C)

/-- The canonical base of `restrictComponent b C`, supported on `compSupport b C`. -/
noncomputable def compBase [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) (C : Component b) : (restrictComponent b C).Base := by
  classical
  let s : Finset (compRoots b C) :=
    Finset.univ.image fun j : compSupport b C =>
      ⟨j.1.1, (compOfRoot_of_mem_support b j.1).trans j.2⟩
  have hs_mem : ∀ u : compRoots b C, u ∈ s ↔ u.1 ∈ b.support := fun u => by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      have : j.1.1 = u.1 := congrArg Subtype.val hj
      rw [← this]; exact j.1.2
    · intro hu
      have hC : Quotient.mk (cartanSetoid b) ⟨u.1, hu⟩ = C :=
        (compOfRoot_of_mem_support b ⟨u.1, hu⟩).symm.trans u.2
      exact ⟨⟨⟨u.1, hu⟩, hC⟩, Subtype.ext rfl⟩
  letI := (restrictComponent b C).indexNeg
  exact {
    support := s
    linearIndepOn_root := by
      have hinj : Function.Injective (fun x : s => (⟨x.1.1, (hs_mem x.1).mp x.2⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : b.support => z.1) h))
      exact b.linearIndepOn_root.comp _ hinj
    linearIndepOn_coroot := by
      have hinj : Function.Injective (fun x : s => (⟨x.1.1, (hs_mem x.1).mp x.2⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : b.support => z.1) h))
      exact b.linearIndepOn_coroot.comp _ hinj
    root_mem_or_neg_mem := fun α => by
      have hpos_closure : ∀ u : compRoots b C, b.IsPos u.1 →
          (restrictComponent b C).root u ∈ AddSubmonoid.closure ((restrictComponent b C).root '' s) := by
        intro u hu
        change P.root u.1 ∈ _
        rw [root_eq_sum_rootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hjC : Quotient.mk (cartanSetoid b) j = C
        · have hnn : 0 ≤ rootCoeff b u.1 j := rootCoeff_nonneg_of_isPos b hu j
          have hmem : P.root j.1 ∈ (restrictComponent b C).root '' s := by
            refine ⟨⟨j.1, (compOfRoot_of_mem_support b j).trans hjC⟩, ?_, rfl⟩
            exact (hs_mem _).mpr j.2
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · rw [rootCoeff_eq_zero_of_comp_ne b (by rw [u.2]; exact hjC), zero_smul]
          exact zero_mem _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_closure α hpos)
      · refine Or.inr ?_
        have hmem := hpos_closure ⟨P.reflectionPerm α.1 α.1, by
          change compOfRoot b (P.reflectionPerm α.1 α.1) = C
          rw [compOfRoot_neg]; exact α.2⟩ hneg
        have hneg_eq : (restrictComponent b C).root ⟨P.reflectionPerm α.1 α.1, by
            change compOfRoot b (P.reflectionPerm α.1 α.1) = C
            rw [compOfRoot_neg]; exact α.2⟩ = -(restrictComponent b C).root α := by
          change P.root (P.reflectionPerm α.1 α.1) = -P.root α.1
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rwa [hneg_eq] at hmem
    coroot_mem_or_neg_mem := fun α => by
      have hpos_closure : ∀ u : compRoots b C, b.IsPos u.1 →
          (restrictComponent b C).coroot u ∈ AddSubmonoid.closure ((restrictComponent b C).coroot '' s) := by
        intro u hu
        change P.coroot u.1 ∈ _
        rw [coroot_eq_sum_corootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hjC : Quotient.mk (cartanSetoid b) j = C
        · have hnn : 0 ≤ corootCoeff b u.1 j := corootCoeff_nonneg_of_isPos b hu j
          have hmem : P.coroot j.1 ∈ (restrictComponent b C).coroot '' s := by
            refine ⟨⟨j.1, (compOfRoot_of_mem_support b j).trans hjC⟩, ?_, rfl⟩
            exact (hs_mem _).mpr j.2
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · have h0 : corootCoeff b u.1 j = 0 := by
            let : Fintype ι := Fintype.ofFinite ι
            have hrel := rootForm_mul_corootCoeff b u.1 j
            rw [rootCoeff_eq_zero_of_comp_ne b (by rw [u.2]; exact hjC), zero_mul] at hrel
            have hLpos : P.RootForm (P.root u.1) (P.root u.1) ≠ 0 := by
              obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
              have : P.RootForm (P.root u.1) (P.root u.1) = t := by
                simpa [RootPairing.posRootForm] using hteq.symm
              omega
            exact (mul_eq_zero.mp hrel).resolve_left hLpos
          rw [h0, zero_smul]
          exact zero_mem _
      let := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_closure α hpos)
      · refine Or.inr ?_
        have hmem := hpos_closure ⟨P.reflectionPerm α.1 α.1, by
          change compOfRoot b (P.reflectionPerm α.1 α.1) = C
          rw [compOfRoot_neg]; exact α.2⟩ hneg
        have hneg_eq : (restrictComponent b C).coroot ⟨P.reflectionPerm α.1 α.1, by
            change compOfRoot b (P.reflectionPerm α.1 α.1) = C
            rw [compOfRoot_neg]; exact α.2⟩ = -(restrictComponent b C).coroot α :=
          coroot_reflectionPerm_self P α.1
        rwa [hneg_eq] at hmem }

/-- `compBase b C` is irreducible: it has a single component and its Cartan matrix is equivalent
to `compCartan b C`. -/
lemma compBase_support_equiv [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) (C : Component b) :
    ∃ e : compSupport b C ≃ (compBase b C).support,
      ∀ j : compSupport b C, (e j).1.1 = j.1.1 := by
  classical
  have hu_supp : ∀ u : (compBase b C).support, u.1.1 ∈ b.support := fun u => by
    have hu := u.2
    simp only [compBase, Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨j, hj⟩ := hu
    have : j.1.1 = u.1.1 := congrArg Subtype.val hj
    rw [← this]; exact j.1.2
  refine ⟨{
    toFun := fun j => ⟨⟨j.1.1, (compOfRoot_of_mem_support b j.1).trans j.2⟩, by
      simp only [compBase, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨j, rfl⟩⟩
    invFun := fun u => ⟨⟨u.1.1, hu_supp u⟩, by
      have hu := u.2
      simp only [compBase, Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨j, hj⟩ := hu
      have h1 : j.1.1 = u.1.1 := congrArg Subtype.val hj
      have h2 : (⟨u.1.1, hu_supp u⟩ : b.support) = j.1 := Subtype.ext h1.symm
      rw [h2]; exact j.2⟩
    left_inv := fun j => Subtype.ext (Subtype.ext rfl)
    right_inv := fun u => Subtype.ext (Subtype.ext rfl) }, fun _ => rfl⟩

lemma subsingleton_component_compBase [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) (C : Component b) : Subsingleton (Component (compBase b C)) := by
  obtain ⟨e, he⟩ := compBase_support_equiv b C
  constructor
  intro C₁ C₂
  obtain ⟨u₁, rfl⟩ := Quotient.exists_rep C₁
  obtain ⟨u₂, rfl⟩ := Quotient.exists_rep C₂
  apply Quotient.sound
  have hreach := (isIndecomposable_iff_reflTransGen (compCartan b C)).mp
    (isIndecomposable_compCartan b C) (e.symm u₁) (e.symm u₂)
  have hstep : ∀ x y : compSupport b C,
      Relation.ReflTransGen (fun a c : compSupport b C => compCartan b C a c ≠ 0) x y →
      cartanRel (compBase b C) (e x) (e y) := by
    intro x y h
    induction h with
    | refl => exact .refl
    | @tail a c _ hac ih =>
      refine ih.tail ?_
      have hval : (compBase b C).cartanMatrix (e a) (e c) = compCartan b C a c := by
        have h1 : (restrictComponent b C).pairingIn ℤ (e a).1 (e c).1 =
            (restrictComponent b C).pairing (e a).1 (e c).1 :=
          (restrictComponent b C).algebraMap_pairingIn ℤ _ _
        have h2 : P.pairingIn ℤ a.1.1 c.1.1 = P.pairing a.1.1 c.1.1 := P.algebraMap_pairingIn ℤ _ _
        change (restrictComponent b C).pairingIn ℤ (e a).1 (e c).1 = P.pairingIn ℤ a.1.1 c.1.1
        rw [h1, h2]
        change P.pairing (e a).1.1 (e c).1.1 = P.pairing a.1.1 c.1.1
        rw [he a, he c]
      rwa [hval]
  change cartanRel (compBase b C) u₁ u₂
  simpa only [e.apply_symm_apply] using hstep (e.symm u₁) (e.symm u₂) hreach

lemma compDynkinType_compBase_eq [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) (C : Component b) (C' : Component (compBase b C)) :
    compDynkinType (compBase b C) C' = compDynkinType b C := by
  classical
  have : Subsingleton (Component (compBase b C)) := subsingleton_component_compBase b C
  obtain ⟨e, he⟩ := compBase_support_equiv b C
  let eC : compSupport b C ≃ compSupport (compBase b C) C' :=
    { toFun := fun j => ⟨e j, Subsingleton.elim _ _⟩
      invFun := fun u => e.symm u.1
      left_inv := fun j => e.symm_apply_apply j
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
  have hmat : (compCartan (compBase b C) C').submatrix eC eC = compCartan b C := by
    ext j₁ j₂
    have h1 : (restrictComponent b C).pairingIn ℤ (e j₁).1 (e j₂).1 =
        (restrictComponent b C).pairing (e j₁).1 (e j₂).1 :=
      (restrictComponent b C).algebraMap_pairingIn ℤ _ _
    have h2 : P.pairingIn ℤ j₁.1.1 j₂.1.1 = P.pairing j₁.1.1 j₂.1.1 := P.algebraMap_pairingIn ℤ _ _
    change (restrictComponent b C).pairingIn ℤ (e j₁).1 (e j₂).1 = P.pairingIn ℤ j₁.1.1 j₂.1.1
    rw [h1, h2]
    change P.pairing (e j₁).1.1 (e j₂).1.1 = P.pairing j₁.1.1 j₂.1.1
    rw [he j₁, he j₂]
  have huniq := (isFiniteCartan_compCartan b C).existsUnique_canonical_type
    (isIndecomposable_compCartan b C)
  have hspec1 : (compDynkinType b C).IsCanonical ∧
      ∃ σ : Fin (compDynkinType b C).rank ≃ compSupport b C,
        (compCartan b C).submatrix σ σ = (compDynkinType b C).cartanMatrix :=
    compDynkinType_spec b C
  have hspec2 : (compDynkinType (compBase b C) C').IsCanonical ∧
      ∃ σ : Fin (compDynkinType (compBase b C) C').rank ≃ compSupport b C,
        (compCartan b C).submatrix σ σ = (compDynkinType (compBase b C) C').cartanMatrix := by
    refine ⟨compDynkinType_isCanonical (compBase b C) C',
      (compEquiv (compBase b C) C').trans eC.symm, ?_⟩
    rw [← hmat]
    ext i j
    have := congrFun (congrFun (compCartan_submatrix_compEquiv (compBase b C) C') i) j
    simpa [Matrix.submatrix_apply, Equiv.trans_apply] using this
  exact huniq.unique hspec2 hspec1

/-- Component splitting for `ℤΦ ⧸ ℤΨ`: no `p`-torsion holds globally iff it holds on every
irreducible component `C` of `b`. -/
lemma no_p_torsion_rootSpan_quot_of_components [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {Ψ : Set ι} {p : ℕ}
    (hcomp : ∀ C : Component b,
      ∀ x ∈ (restrictComponent b C).rootSpan ℤ,
        p • x ∈ subsystemRootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} →
        x ∈ subsystemRootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ}) :
    ∀ x ∈ P.rootSpan ℤ, p • x ∈ subsystemRootSpan P Ψ → x ∈ subsystemRootSpan P Ψ := by
  classical
  -- Decompose any `x ∈ P.rootSpan ℤ` into component projections `x_C`.
  let proj : Component b → P.rootSpan ℤ →ₗ[ℤ] X := fun C =>
    { toFun := fun x => ∑ j : compSupport b C, b.toWeightBasisInt.repr x j.1 • P.root j.1.1
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul, Finset.smul_sum] }
  have hproj_mem : ∀ C x, proj C x ∈ (restrictComponent b C).rootSpan ℤ := fun C x => by
    change proj C x ∈ (restrictSubsystem P (compRoots b C) (isClosedSubsystem_compRoots b C)).rootSpan ℤ
    rw [rootSpan_restrictSubsystem]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j.1.1, (compOfRoot_of_mem_support b j.1).trans j.2, rfl⟩
  have hproj_sum : ∀ x : P.rootSpan ℤ,
      letI : Fintype (Component b) := Fintype.ofFinite _
      ∑ C : Component b, proj C x = x.1 := by
    intro x
    let : Fintype (Component b) := Fintype.ofFinite _
    have hx := congrArg Subtype.val (b.toWeightBasisInt.sum_repr x)
    simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply] at hx
    rw [← hx]
    have hsplit : ∑ C : Component b, ∑ j : compSupport b C,
        b.toWeightBasisInt.repr x j.1 • P.root j.1.1 =
        ∑ j : b.support, b.toWeightBasisInt.repr x j • P.root j.1 := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset b.support)
        (fun j => Quotient.mk (cartanSetoid b) j)
        (fun j => b.toWeightBasisInt.repr x j • P.root j.1)
      rw [← hfib]
      refine Finset.sum_congr rfl fun C _ => ?_
      exact Finset.sum_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    exact hsplit
  have hproj_root : ∀ (C : Component b) (α : ι),
      proj C (P.rootSpanMem ℤ α) = if compOfRoot b α = C then P.root α else 0 := by
    intro C α
    by_cases hαC : compOfRoot b α = C
    · simp only [hαC, ↓reduceIte, proj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [root_eq_sum_rootCoeff b α]
      have hfib : ∑ j : compSupport b C, rootCoeff b α j.1 • P.root j.1.1 =
          ∑ j : b.support, rootCoeff b α j • P.root j.1 := by
        let S : Finset b.support := Finset.univ.filter fun j => Quotient.mk (cartanSetoid b) j = C
        rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [rootCoeff_eq_zero_of_comp_ne b (by rw [hαC]; exact hj), zero_smul]]
        exact Finset.sum_bij (fun j _ => j.1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      exact hfib
    · simp only [hαC, ↓reduceIte, proj, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_eq_zero fun j _ => by
        have hne : Quotient.mk (cartanSetoid b) j.1 ≠ compOfRoot b α := by
          rw [j.2]; exact Ne.symm hαC
        change rootCoeff b α j.1 • P.root j.1.1 = 0
        rw [rootCoeff_eq_zero_of_comp_ne b hne, zero_smul]
  have hproj_sub : ∀ (C : Component b) (x : P.rootSpan ℤ),
      x.1 ∈ subsystemRootSpan P Ψ →
      proj C x ∈ subsystemRootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
    intro C ⟨x, hx⟩ hxΨ
    have hmem : ∀ u ∈ subsystemRootSpan P Ψ, ∀ hu : u ∈ P.rootSpan ℤ,
        proj C ⟨u, hu⟩ ∈ subsystemRootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
      intro u huΨ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ huΨ
      · rintro _ ⟨α, hαΨ, rfl⟩ hu
        have heq : (⟨P.root α, hu⟩ : P.rootSpan ℤ) = P.rootSpanMem ℤ α := rfl
        rw [heq, hproj_root C α]
        by_cases hαC : compOfRoot b α = C
        · simp only [hαC, ↓reduceIte]
          exact Submodule.subset_span ⟨⟨α, hαC⟩, hαΨ, rfl⟩
        · simp only [hαC, ↓reduceIte]; exact zero_mem _
      · intro hu; have : (⟨0, hu⟩ : P.rootSpan ℤ) = 0 := rfl; rw [this, map_zero]; exact zero_mem _
      · intro u v huΨ hvΨ ihu ihv huv
        have hu : u ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P Ψ huΨ
        have hv : v ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P Ψ hvΨ
        have heq : (⟨u + v, huv⟩ : P.rootSpan ℤ) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
        rw [heq, map_add]; exact Submodule.add_mem _ (ihu hu) (ihv hv)
      · intro r u huΨ ihu hru
        have hu : u ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P Ψ huΨ
        have heq : (⟨r • u, hru⟩ : P.rootSpan ℤ) = r • ⟨u, hu⟩ := rfl
        rw [heq, map_smul]; exact Submodule.smul_mem _ r (ihu hu)
    exact hmem x hxΨ hx
  intro x hx hpx
  let : Fintype (Component b) := Fintype.ofFinite _
  have hxeq : x = ∑ C : Component b, proj C ⟨x, hx⟩ := (hproj_sum ⟨x, hx⟩).symm
  rw [hxeq]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hp_proj : p • proj C ⟨x, hx⟩ ∈
      subsystemRootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
    have hpx_span : p • x ∈ P.rootSpan ℤ := (P.rootSpan ℤ).nsmul_mem hx p
    have heq : p • proj C ⟨x, hx⟩ = proj C ⟨p • x, hpx_span⟩ := by
      rw [← map_nsmul]; rfl
    rw [heq]
    exact hproj_sub C ⟨p • x, hpx_span⟩ hpx
  have hmemC := hcomp C (proj C ⟨x, hx⟩) (hproj_mem C ⟨x, hx⟩) hp_proj
  refine Submodule.span_mono ?_ hmemC
  rintro _ ⟨α, hαΨ, rfl⟩
  exact ⟨α.1, hαΨ, rfl⟩

/-- Component splitting for `ℤΦ^∨ ⧸ ℤΨ^∨`: no `p`-torsion holds globally iff it holds on every
irreducible component `C` of `b`. -/
lemma no_p_torsion_corootSpan_quot_of_components [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {Ψ : Set ι} {p : ℕ}
    (hcomp : ∀ C : Component b,
      ∀ y ∈ (restrictComponent b C).corootSpan ℤ,
        p • y ∈ subsystemCorootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} →
        y ∈ subsystemCorootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ}) :
    ∀ y ∈ P.corootSpan ℤ, p • y ∈ subsystemCorootSpan P Ψ → y ∈ subsystemCorootSpan P Ψ := by
  classical
  let proj : Component b → P.flip.rootSpan ℤ →ₗ[ℤ] Y := fun C =>
    { toFun := fun y => ∑ j : compSupport b C, b.flip.toWeightBasisInt.repr y ⟨j.1.1, j.1.2⟩ • P.coroot j.1.1
      map_add' := fun y₁ y₂ => by
        change ∑ j : compSupport b C, b.flip.toWeightBasisInt.repr (y₁ + y₂) ⟨j.1.1, j.1.2⟩ • P.coroot j.1.1 = _
        rw [map_add]
        simp only [add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        change ∑ j : compSupport b C, b.flip.toWeightBasisInt.repr (r • y) ⟨j.1.1, j.1.2⟩ • P.coroot j.1.1 = _
        rw [map_smul]
        simp only [smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hcor_zero : ∀ (C : Component b) (α : ι) (j : b.support),
      Quotient.mk (cartanSetoid b) j ≠ compOfRoot b α → corootCoeff b α j = 0 := by
    intro _ α j hj
    let : Fintype ι := Fintype.ofFinite ι
    have hrel := rootForm_mul_corootCoeff b α j
    rw [rootCoeff_eq_zero_of_comp_ne b hj, zero_mul] at hrel
    have hLpos : P.RootForm (P.root α) (P.root α) ≠ 0 := by
      obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq α
      have : P.RootForm (P.root α) (P.root α) = t := by
        simpa [RootPairing.posRootForm] using hteq.symm
      omega
    exact (mul_eq_zero.mp hrel).resolve_left hLpos
  have hproj_mem : ∀ C y, proj C y ∈ (restrictComponent b C).corootSpan ℤ := fun C y => by
    change proj C y ∈ (restrictSubsystem P (compRoots b C) (isClosedSubsystem_compRoots b C)).corootSpan ℤ
    rw [corootSpan_restrictSubsystem]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j.1.1, (compOfRoot_of_mem_support b j.1).trans j.2, rfl⟩
  have hproj_sum : ∀ y : P.flip.rootSpan ℤ,
      letI : Fintype (Component b) := Fintype.ofFinite _
      ∑ C : Component b, proj C y = y.1 := by
    intro y
    let : Fintype (Component b) := Fintype.ofFinite _
    have hy := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr y)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hy
    have hcoe : ∀ j : b.support, (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := fun j => by
      erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
    have hy' : ∑ j : b.support, b.flip.toWeightBasisInt.repr y j • P.coroot j.1 = y.1 := by
      convert hy using 1
      refine Finset.sum_congr rfl fun j _ => by rw [hcoe j]
    rw [← hy']
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset b.support)
      (fun j => Quotient.mk (cartanSetoid b) j)
      (fun j => b.flip.toWeightBasisInt.repr y j • P.coroot j.1)
    rw [← hfib]
    refine Finset.sum_congr rfl fun C _ => ?_
    exact Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hproj_coroot : ∀ (C : Component b) (α : ι),
      proj C (P.flip.rootSpanMem ℤ α) = if compOfRoot b α = C then P.coroot α else 0 := by
    intro C α
    by_cases hαC : compOfRoot b α = C
    · simp only [hαC, ↓reduceIte, proj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [coroot_eq_sum_corootCoeff b α]
      let S : Finset b.support := Finset.univ.filter fun j => Quotient.mk (cartanSetoid b) j = C
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hcor_zero C α j (by rw [hαC]; exact hj), zero_smul]]
      exact Finset.sum_bij (fun j _ => j.1)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · simp only [hαC, ↓reduceIte, proj, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_eq_zero fun j _ => by
        change corootCoeff b α j.1 • P.coroot j.1.1 = 0
        rw [hcor_zero C α j.1 (by rw [j.2]; exact Ne.symm hαC), zero_smul]
  have hproj_sub : ∀ (C : Component b) (y : P.flip.rootSpan ℤ),
      y.1 ∈ subsystemCorootSpan P Ψ →
      proj C y ∈ subsystemCorootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
    intro C ⟨y, hy⟩ hyΨ
    have hmem : ∀ u ∈ subsystemCorootSpan P Ψ, ∀ hu : u ∈ P.flip.rootSpan ℤ,
        proj C ⟨u, hu⟩ ∈ subsystemCorootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
      intro u huΨ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ huΨ
      · rintro _ ⟨α, hαΨ, rfl⟩ hu
        have heq : (⟨P.coroot α, hu⟩ : P.flip.rootSpan ℤ) = P.flip.rootSpanMem ℤ α := rfl
        rw [heq, hproj_coroot C α]
        by_cases hαC : compOfRoot b α = C
        · simp only [hαC, ↓reduceIte]
          exact Submodule.subset_span ⟨⟨α, hαC⟩, hαΨ, rfl⟩
        · simp only [hαC, ↓reduceIte]; exact zero_mem _
      · intro hu; have : (⟨0, hu⟩ : P.flip.rootSpan ℤ) = 0 := rfl; rw [this, map_zero]; exact zero_mem _
      · intro u v huΨ hvΨ ihu ihv huv
        have hu : u ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P Ψ huΨ
        have hv : v ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P Ψ hvΨ
        have heq : (⟨u + v, huv⟩ : P.flip.rootSpan ℤ) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
        rw [heq, map_add]; exact Submodule.add_mem _ (ihu hu) (ihv hv)
      · intro r u huΨ ihu hru
        have hu : u ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P Ψ huΨ
        have heq : (⟨r • u, hru⟩ : P.flip.rootSpan ℤ) = r • ⟨u, hu⟩ := rfl
        rw [heq, map_smul]; exact Submodule.smul_mem _ r (ihu hu)
    exact hmem y hyΨ hy
  intro y hy hpy
  let : Fintype (Component b) := Fintype.ofFinite _
  have hyeq : y = ∑ C : Component b, proj C ⟨y, hy⟩ := (hproj_sum ⟨y, hy⟩).symm
  rw [hyeq]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hp_proj : p • proj C ⟨y, hy⟩ ∈
      subsystemCorootSpan (restrictComponent b C) {α : compRoots b C | α.1 ∈ Ψ} := by
    have hpy_span : p • y ∈ P.corootSpan ℤ := (P.corootSpan ℤ).nsmul_mem hy p
    have heq : p • proj C ⟨y, hy⟩ = proj C ⟨p • y, hpy_span⟩ := by
      rw [← map_nsmul]; rfl
    rw [heq]
    exact hproj_sub C ⟨p • y, hpy_span⟩ hpy
  have hmemC := hcomp C (proj C ⟨y, hy⟩) (hproj_mem C ⟨y, hy⟩) hp_proj
  refine Submodule.span_mono ?_ hmemC
  rintro _ ⟨α, hαΨ, rfl⟩
  exact ⟨α.1, hαΨ, rfl⟩

end ClosedSubsystems

end GroupScheme

end AlgebraicGeometry
