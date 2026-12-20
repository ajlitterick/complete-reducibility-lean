import AlgGroups.Structure.RootDatumBridge
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod

/-!
# Borel–de Siebenthal Theory, Herpel's Lemma, and Combinatorial Torsion Primes

This module develops closed subsystems of finite reduced root data over `ℤ`, proves the
Borel–de Siebenthal maximal-closed-subsystem containment theorem via discrete alcove minimization
over `ℚ`, establishes heredity of bad primes and torsion primes under extended Dynkin diagrams
(using the Dynkin classification from `DynkinClassification.lean`), and deduces:

1. **Good-prime characterization**: `p` is a good prime of `Φ` iff `ℤΦ ⧸ ℤΨ` has no `p`-torsion
   for every closed subsystem `Ψ ⊆ Φ`.
2. **Steinberg's combinatorial torsion-prime characterization**:
   - `p` is not a torsion prime of `Φ` iff `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion for every closed `Ψ`.
   - `p` is not a torsion prime of a root datum `P = (X, Φ, Y, Φ^∨)` iff `Y ⧸ ℤΨ^∨` has no
     `p`-torsion for every closed subsystem `Ψ ⊆ Φ`.
3. **Herpel's Lemma** (Herpel 2013, Lemma 2.5): if `p` is a very good prime for `P` (or for a
   connected reductive group `(G, T)`), then for every closed subsystem `Ψ ⊆ Φ`, both
   `X ⧸ ℤΨ` and `Y ⧸ ℤΨ^∨` have no `p`-torsion.
-/

open Matrix Function Relation

namespace AlgebraicGeometry
namespace GroupScheme

universe u

/-! ### Part 1: Closed Subsystems, Reflection Stability, Full-Lattice Criterion, and Component Splitting -/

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

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_dual_ne_zero_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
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
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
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
  simp only [RootPairing.corootSpan, RootPairing.rootSpan, subsystemCorootSpan]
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
  letI : Fintype ι := Fintype.ofFinite ι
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
    rw [hj, compRoots, Set.mem_setOf_eq, compOfRoot_neg]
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
      letI := P.indexNeg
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
            letI : Fintype ι := Fintype.ofFinite ι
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
      letI := P.indexNeg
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
  haveI : Subsingleton (Component (compBase b C)) := subsingleton_component_compBase b C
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
    letI : Fintype (Component b) := Fintype.ofFinite _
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
  letI : Fintype (Component b) := Fintype.ofFinite _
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
        simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        change ∑ j : compSupport b C, b.flip.toWeightBasisInt.repr (r • y) ⟨j.1.1, j.1.2⟩ • P.coroot j.1.1 = _
        rw [map_smul]
        simp only [Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hcor_zero : ∀ (C : Component b) (α : ι) (j : b.support),
      Quotient.mk (cartanSetoid b) j ≠ compOfRoot b α → corootCoeff b α j = 0 := by
    intro _ α j hj
    letI : Fintype ι := Fintype.ofFinite ι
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
    letI : Fintype (Component b) := Fintype.ofFinite _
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
  letI : Fintype (Component b) := Fintype.ofFinite _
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

/-! ### Part 2: Rational Dual Space, Dominant Chamber, Alcove Minimization, and Borel–de Siebenthal -/

section BorelDeSiebenthal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} [P.IsReduced]

/-- The rational dual of the root lattice, `E = Hom_ℤ(ℤΦ, ℚ)`. -/
abbrev RootDualQ (P : RootDatum ι X Y) := P.rootSpan ℤ →ₗ[ℤ] ℚ

/-- Contragredient action of `w : P.weylGroup` on `f : RootDualQ P`: `(w • f)(x) = f(w⁻¹ x)`. -/
noncomputable def weylActDualQ (w : P.weylGroup) (f : RootDualQ P) : RootDualQ P where
  toFun x := f ⟨w⁻¹.1.weightMap x.1,
    (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem x.2)⟩
  map_add' x y := by
    have hmem : ∀ u : P.rootSpan ℤ, w⁻¹.1.weightMap u.1 ∈ P.rootSpan ℤ := fun u =>
      (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem u.2)
    have heq : (⟨w⁻¹.1.weightMap (x + y).1, hmem (x + y)⟩ : P.rootSpan ℤ) =
        ⟨w⁻¹.1.weightMap x.1, hmem x⟩ + ⟨w⁻¹.1.weightMap y.1, hmem y⟩ := Subtype.ext (map_add _ _ _)
    exact (congrArg f heq).trans (map_add f _ _)
  map_smul' r x := by
    have hmem : ∀ u : P.rootSpan ℤ, w⁻¹.1.weightMap u.1 ∈ P.rootSpan ℤ := fun u =>
      (SetLike.ext_iff.mp (rootSpan_map_weyl w⁻¹) _).mp (Submodule.mem_map_of_mem u.2)
    have heq : (⟨w⁻¹.1.weightMap (r • x).1, hmem (r • x)⟩ : P.rootSpan ℤ) =
        r • ⟨w⁻¹.1.weightMap x.1, hmem x⟩ := Subtype.ext (map_smul _ _ _)
    exact (congrArg f heq).trans (map_smul f _ _)

lemma weylActDualQ_apply_root (w : P.weylGroup) (f : RootDualQ P) (α : ι) :
    weylActDualQ w f (P.rootSpanMem ℤ α) = f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) := by
  change f ⟨w⁻¹.1.weightMap (P.root α), _⟩ = f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))
  congr 1
  exact Subtype.ext (RootPairing.Hom.root_weightMap_apply P P α w⁻¹.1.toHom)

lemma weylActDualQ_mul (w₁ w₂ : P.weylGroup) (f : RootDualQ P) :
    weylActDualQ (w₁ * w₂) f = weylActDualQ w₁ (weylActDualQ w₂ f) := by
  ext ⟨x, hx⟩
  change f ⟨(w₁ * w₂)⁻¹.1.weightMap x, _⟩ = f ⟨w₂⁻¹.1.weightMap (w₁⁻¹.1.weightMap x), _⟩
  congr 1
  apply Subtype.ext
  change (w₁ * w₂)⁻¹.1.weightMap x = w₂⁻¹.1.weightMap (w₁⁻¹.1.weightMap x)
  rw [_root_.mul_inv_rev]
  rfl

/-- Evaluation of a coroot-lattice element `t ∈ ℤΦ^∨` as a `ℤ`-valued functional in `RootDualQ P`. -/
def evalCorootQ (t : P.corootSpan ℤ) : RootDualQ P where
  toFun x := (P.toLinearMap x.1 t.1 : ℚ)
  map_add' x y := by simp
  map_smul' r x := by simp

lemma evalCorootQ_coroot (α : ι) (x : P.rootSpan ℤ) :
    evalCorootQ (P.flip.rootSpanMem ℤ α) x = (P.toLinearMap x.1 (P.coroot α) : ℚ) := rfl

lemma evalCorootQ_coroot_root (α β : ι) :
    evalCorootQ (P.flip.rootSpanMem ℤ α) (P.rootSpanMem ℤ β) = (P.pairing β α : ℚ) := by
  change (P.toLinearMap (P.root β) (P.coroot α) : ℚ) = _
  rw [RootPairing.root_coroot_eq_pairing]

/-- The reflection element `s_α` in `P.weylGroup`. -/
def weylRefl (P : RootDatum ι X Y) (α : ι) : P.weylGroup :=
  ⟨RootPairing.Equiv.reflection P α, Subgroup.subset_closure ⟨α, rfl⟩⟩

lemma weylRefl_inv (α : ι) : (weylRefl P α)⁻¹ = weylRefl P α :=
  Subtype.ext (RootPairing.Equiv.reflection_inv P α)

lemma weylActDualQ_refl (α : ι) (f : RootDualQ P) :
    weylActDualQ (weylRefl P α) f =
      f - f (P.rootSpanMem ℤ α) • evalCorootQ (P.flip.rootSpanMem ℤ α) := by
  ext ⟨x, hx⟩
  change f ⟨(weylRefl P α)⁻¹.1.weightMap x, _⟩ =
    f ⟨x, hx⟩ - f (P.rootSpanMem ℤ α) * (P.toLinearMap x (P.coroot α) : ℚ)
  have hmem : P.reflection α x ∈ P.rootSpan ℤ := by
    rw [RootPairing.reflection_apply]
    exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
  have hsub : (⟨(weylRefl P α)⁻¹.1.weightMap x, by
      have h1 := rootSpan_map_weyl (weylRefl P α)⁻¹; rw [← h1]; exact Submodule.mem_map_of_mem hx⟩ : P.rootSpan ℤ) =
      ⟨P.reflection α x, hmem⟩ := by
    apply Subtype.ext; rw [weylRefl_inv]; rfl
  have h1 : (⟨P.reflection α x, hmem⟩ : P.rootSpan ℤ) =
      ⟨x, hx⟩ - (P.toLinearMap x (P.coroot α)) • P.rootSpanMem ℤ α := by
    apply Subtype.ext
    change P.reflection α x = x - P.toLinearMap x (P.coroot α) • P.root α
    rw [RootPairing.reflection_apply]; rfl
  rw [hsub, h1, map_sub, map_zsmul, zsmul_eq_mul, mul_comm]

lemma weylActDualQ_evalCorootQ (w : P.weylGroup) (t : P.corootSpan ℤ) :
    weylActDualQ w (evalCorootQ t) =
      evalCorootQ ⟨w⁻¹.1.coweightMap t.1, by
        have := corootSpan_comap_weyl w⁻¹
        exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩ := by
  ext ⟨x, hx⟩
  change (P.toLinearMap (w⁻¹.1.weightMap x) t.1 : ℚ) =
    (P.toLinearMap x (w⁻¹.1.coweightMap t.1) : ℚ)
  congr 1
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 w⁻¹.1.toHom
  exact congrArg (fun φ => φ x) h

lemma weylActDualQ_refl_evalCorootQ_self (α : ι) :
    weylActDualQ (weylRefl P α) (evalCorootQ (P.flip.rootSpanMem ℤ α)) =
      -evalCorootQ (P.flip.rootSpanMem ℤ α) := by
  rw [weylActDualQ_refl, evalCorootQ_coroot_root, P.pairing_same]
  ext x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    Int.cast_ofNat]
  ring

/-- Canonical `W`-invariant positive-definite `ℚ`-bilinear form on `RootDualQ P`:
`dualFormQ f g = ∑ α : ι, f(α) * g(α)`. -/
noncomputable def dualFormQ (f g : RootDualQ P) : ℚ :=
  letI : Fintype ι := Fintype.ofFinite ι
  ∑ α : ι, f (P.rootSpanMem ℤ α) * g (P.rootSpanMem ℤ α)

lemma dualFormQ_symm (f g : RootDualQ P) : dualFormQ f g = dualFormQ g f := by
  simp only [dualFormQ]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dualFormQ_add_left (f₁ f₂ g : RootDualQ P) :
    dualFormQ (f₁ + f₂) g = dualFormQ f₁ g + dualFormQ f₂ g := by
  simp only [dualFormQ, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

lemma dualFormQ_add_right (f g₁ g₂ : RootDualQ P) :
    dualFormQ f (g₁ + g₂) = dualFormQ f g₁ + dualFormQ f g₂ := by
  rw [dualFormQ_symm, dualFormQ_add_left, dualFormQ_symm, dualFormQ_symm g₂]

lemma dualFormQ_sub_left (f₁ f₂ g : RootDualQ P) :
    dualFormQ (f₁ - f₂) g = dualFormQ f₁ g - dualFormQ f₂ g := by
  simp only [dualFormQ, LinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dualFormQ_neg_right (f g : RootDualQ P) : dualFormQ f (-g) = -dualFormQ f g := by
  simp only [dualFormQ, LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dualFormQ_smul_left (c : ℚ) (f g : RootDualQ P) :
    dualFormQ (c • f) g = c * dualFormQ f g := by
  simp only [dualFormQ, LinearMap.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dualFormQ_smul_right (c : ℚ) (f g : RootDualQ P) :
    dualFormQ f (c • g) = c * dualFormQ f g := by
  rw [dualFormQ_symm, dualFormQ_smul_left, dualFormQ_symm]

lemma dualFormQ_weyl (w : P.weylGroup) (f g : RootDualQ P) :
    dualFormQ (weylActDualQ w f) (weylActDualQ w g) = dualFormQ f g := by
  letI : Fintype ι := Fintype.ofFinite ι
  simp only [dualFormQ, weylActDualQ_apply_root]
  exact Equiv.sum_comp w⁻¹.1.indexEquiv fun α => f (P.rootSpanMem ℤ α) * g (P.rootSpanMem ℤ α)

lemma dualFormQ_self_pos_of_ne_zero {f : RootDualQ P} (hf : f ≠ 0) : 0 < dualFormQ f f := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ α : ι, f (P.rootSpanMem ℤ α) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hf; ext ⟨x, hx⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, rfl⟩; exact hall α
    · exact map_zero f
    · intro u v hu hv ihu ihv
      have : (⟨u + v, Submodule.add_mem _ hu hv⟩ : P.rootSpan ℤ) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [this, map_add, ihu, ihv]; simp
    · intro r u hu ihu
      have : (⟨r • u, Submodule.smul_mem _ r hu⟩ : P.rootSpan ℤ) = r • ⟨u, hu⟩ := rfl
      rw [this, map_smul, ihu]; simp
  obtain ⟨α, hα⟩ := hex
  simp only [dualFormQ]
  exact Finset.sum_pos' (fun β _ => mul_self_nonneg _) ⟨α, Finset.mem_univ _, mul_self_pos.mpr hα⟩

lemma dualFormQ_evalCorootQ_pos (α : ι) :
    0 < dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ α)) (evalCorootQ (P.flip.rootSpanMem ℤ α)) := by
  refine dualFormQ_self_pos_of_ne_zero fun h0 => ?_
  have h := congrArg (fun f : RootDualQ P => f (P.rootSpanMem ℤ α)) h0
  rw [evalCorootQ_coroot_root, P.pairing_same] at h
  norm_num at h

/-- Key reflection-orthogonality identity (3 lines!):
`2 * dualFormQ f (evalCorootQ α^∨) = f(α) * dualFormQ (evalCorootQ α^∨) (evalCorootQ α^∨)`. -/
lemma two_mul_dualFormQ_evalCorootQ (f : RootDualQ P) (α : ι) :
    2 * dualFormQ f (evalCorootQ (P.flip.rootSpanMem ℤ α)) =
      f (P.rootSpanMem ℤ α) *
        dualFormQ (evalCorootQ (P.flip.rootSpanMem ℤ α)) (evalCorootQ (P.flip.rootSpanMem ℤ α)) := by
  let u := evalCorootQ (P.flip.rootSpanMem ℤ α)
  have h1 : dualFormQ f u = dualFormQ (weylActDualQ (weylRefl P α) f) (weylActDualQ (weylRefl P α) u) :=
    (dualFormQ_weyl (weylRefl P α) f u).symm
  rw [weylActDualQ_refl α f, weylActDualQ_refl_evalCorootQ_self α,
    dualFormQ_neg_right, dualFormQ_sub_left, dualFormQ_smul_left] at h1
  linarith

/-- **Dominant-chamber conjugation** (20 lines via `ρ = ∑_{α > 0} α`):
for any base `b` and any `f : RootDualQ P`, there exists `w : P.weylGroup` such that
`0 ≤ (weylActDualQ w f) (α_j)` for every simple root `j : b.support`. -/
theorem exists_weyl_dominant_dualQ (b : P.Base) (f : RootDualQ P) :
    ∃ w : P.weylGroup, ∀ j : b.support, 0 ≤ weylActDualQ w f (P.rootSpanMem ℤ j.1) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let posSet : Finset ι := Finset.univ.filter fun α => b.IsPos α
  let ρ : P.rootSpan ℤ := ∑ α ∈ posSet, P.rootSpanMem ℤ α
  -- `s_j (ρ) = ρ - 2 α_j` for every `j : b.support`!
  have hs_ρ : ∀ j : b.support,
      (⟨(weylRefl P j.1).1.weightMap ρ.1,
        (SetLike.ext_iff.mp (rootSpan_map_weyl (weylRefl P j.1)) _).mp
          (Submodule.mem_map_of_mem ρ.2)⟩ : P.rootSpan ℤ) =
        ρ - (2 : ℤ) • P.rootSpanMem ℤ j.1 := by
    intro j
    apply Subtype.ext
    simp only [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, ρ]
    change P.reflection j.1 (∑ α ∈ posSet, P.root α) = (∑ α ∈ posSet, P.root α) - (2 : ℤ) • P.root j.1
    rw [map_sum]
    have hj_mem : j.1 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isPos_of_mem_support j.2⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ α ∈ posSet.erase j.1, P.reflection j.1 (P.root α) =
        ∑ α ∈ posSet.erase j.1, P.root α := by
      refine Finset.sum_bij (fun α _ => P.reflectionPerm j.1 α) ?_ ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_erase, Finset.mem_filter] at hα ⊢
        refine ⟨fun h => ?_, Finset.mem_univ _, hα.2.2.reflectionPerm j.2 hα.1⟩
        have h1 : α = P.reflectionPerm j.1 j.1 := by
          have := congrArg (P.reflectionPerm j.1) h
          simpa using this
        have hpos_j := b.isPos_of_mem_support j.2
        have hpos_α := hα.2.2
        have hneg_ht : b.height (P.reflectionPerm j.1 j.1) = -b.height j.1 := b.height_reflectionPerm_self j.1
        rw [h1, RootPairing.Base.isPos_iff, hneg_ht] at hpos_α
        rw [RootPairing.Base.isPos_iff] at hpos_j
        omega
      · intro α₁ _ α₂ _ h; exact (P.reflectionPerm j.1).injective h
      · intro α hα
        rw [Finset.mem_erase, Finset.mem_filter] at hα
        refine ⟨P.reflectionPerm j.1 α, ?_, by simp⟩
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun h => ?_, Finset.mem_univ _, hα.2.2.reflectionPerm j.2 hα.1⟩
        have h1 : α = P.reflectionPerm j.1 j.1 := by
          have := congrArg (P.reflectionPerm j.1) h
          simpa using this
        have hpos_j := b.isPos_of_mem_support j.2
        have hpos_α := hα.2.2
        have hneg_ht : b.height (P.reflectionPerm j.1 j.1) = -b.height j.1 := b.height_reflectionPerm_self j.1
        rw [h1, RootPairing.Base.isPos_iff, hneg_ht] at hpos_α
        rw [RootPairing.Base.isPos_iff] at hpos_j
        omega
      · intro α _; exact (RootPairing.root_reflectionPerm P j.1 α).symm
    rw [hrest, RootPairing.reflection_apply_self]
    module
  -- Maximize `w ↦ weylActDualQ w f ρ` by factoring through the finite set `Equiv.Perm ι`!
  let valOfPerm : Equiv.Perm ι → ℚ := fun σ => ∑ α ∈ posSet, f (P.rootSpanMem ℤ (σ α))
  have hval_eq : ∀ w : P.weylGroup, weylActDualQ w f ρ = valOfPerm w⁻¹.1.indexEquiv := fun w => by
    simp only [ρ, map_sum, weylActDualQ_apply_root, valOfPerm]
  let imgs : Finset (Equiv.Perm ι) :=
    Finset.univ.filter fun σ : Equiv.Perm ι => ∃ w : P.weylGroup, w⁻¹.1.indexEquiv = σ
  have himgs_ne : imgs.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by rw [inv_one]; rfl⟩⟩⟩
  obtain ⟨σmax, hσ_mem, hσ_max⟩ := Finset.exists_max_image imgs valOfPerm himgs_ne
  obtain ⟨w, hwσ⟩ := (Finset.mem_filter.mp hσ_mem).2
  refine ⟨w, fun j => ?_⟩
  have hle : weylActDualQ (weylRefl P j.1 * w) f ρ ≤ weylActDualQ w f ρ := by
    rw [hval_eq, hval_eq, hwσ]
    exact hσ_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨weylRefl P j.1 * w, rfl⟩⟩)
  rw [weylActDualQ_mul] at hle
  have hval : weylActDualQ (weylRefl P j.1) (weylActDualQ w f) ρ =
      weylActDualQ w f ρ - 2 * weylActDualQ w f (P.rootSpanMem ℤ j.1) := by
    have hmem_ρ : (weylRefl P j.1)⁻¹.1.weightMap ρ.1 ∈ P.rootSpan ℤ :=
      (SetLike.ext_iff.mp (rootSpan_map_weyl (weylRefl P j.1)⁻¹) _).mp (Submodule.mem_map_of_mem ρ.2)
    change weylActDualQ w f ⟨(weylRefl P j.1)⁻¹.1.weightMap ρ.1, hmem_ρ⟩ = _
    have h1 : (⟨(weylRefl P j.1)⁻¹.1.weightMap ρ.1, hmem_ρ⟩ : P.rootSpan ℤ) =
        ρ - (2 : ℤ) • P.rootSpanMem ℤ j.1 := by
      convert hs_ρ j using 1
      apply Subtype.ext
      change (weylRefl P j.1)⁻¹.1.weightMap ρ.1 = (weylRefl P j.1).1.weightMap ρ.1
      rw [weylRefl_inv]
    rw [h1, map_sub, map_zsmul, zsmul_eq_mul]
    norm_num
  linarith

/-- If a nonzero `f : RootDualQ P` vanishes on a closed subsystem `Ψ`, then for some `w : P.weylGroup`
and `i : b.support`, `weylImage w Ψ ⊆ {γ | rootCoeff b γ i = 0}`. -/
lemma exists_levi_of_ortho_dualQ (b : P.Base) {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    (f : RootDualQ P) (hf_ne : f ≠ 0) (hf_zero : ∀ β ∈ Ψ, f (P.rootSpanMem ℤ β) = 0) :
    ∃ (w : P.weylGroup) (i : b.support), ∀ γ ∈ weylImage w Ψ, rootCoeff b γ i = 0 := by
  obtain ⟨w, hw_dom⟩ := exists_weyl_dominant_dualQ b f
  have hwf_ne : weylActDualQ w f ≠ 0 := by
    intro h0
    apply hf_ne
    have h := congrArg (weylActDualQ w⁻¹) h0
    rw [← weylActDualQ_mul, inv_mul_cancel] at h
    have h1 : weylActDualQ (1 : P.weylGroup) f = f := by
      ext ⟨x, hx⟩
      change f ⟨(1 : P.weylGroup)⁻¹.1.weightMap x, _⟩ = f ⟨x, hx⟩
      congr 1; apply Subtype.ext
      change (1 : P.weylGroup)⁻¹.1.weightMap x = x
      rw [inv_one]; rfl
    have h0' : weylActDualQ w⁻¹ 0 = 0 := by ext x; rfl
    rw [h1, h0'] at h
    exact h
  have hex_pos : ∃ i : b.support, 0 < weylActDualQ w f (P.rootSpanMem ℤ i.1) := by
    by_contra hall; push Not at hall
    have hall0 : ∀ i : b.support, weylActDualQ w f (P.rootSpanMem ℤ i.1) = 0 := fun i =>
      le_antisymm (hall i) (hw_dom i)
    apply hwf_ne
    ext x
    have hsum := b.toWeightBasisInt.sum_repr x
    rw [← hsum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_zsmul]
      have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
        Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
      rw [hj, hall0 j, smul_zero]
  obtain ⟨i, hi_pos⟩ := hex_pos
  refine ⟨w, i, fun γ hγ => ?_⟩
  have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → rootCoeff b u i = 0 := by
    rintro u ⟨β, hβ, rfl⟩ hu_pos
    have hzero : weylActDualQ w f (P.rootSpanMem ℤ (w.1.indexEquiv β)) = 0 := by
      rw [weylActDualQ_apply_root]
      have h1 : w⁻¹.1.indexEquiv (w.1.indexEquiv β) = β := by
        have hinv : (w⁻¹ * w : P.weylGroup) = 1 := inv_mul_cancel w
        exact congrArg (fun g : P.weylGroup => g.1.indexEquiv β) hinv
      rw [h1]
      exact hf_zero β hβ
    have hsum_zero : ∑ j : b.support,
        (rootCoeff b (w.1.indexEquiv β) j : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ j.1) = 0 := by
      have hx : P.rootSpanMem ℤ (w.1.indexEquiv β) =
          ∑ j : b.support, rootCoeff b (w.1.indexEquiv β) j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by
          simp only [Submodule.coe_sum, SetLike.val_smul]
          exact root_eq_sum_rootCoeff b (w.1.indexEquiv β))
      rw [hx, map_sum] at hzero
      simpa only [map_zsmul, zsmul_eq_mul] using hzero
    have hterm_nn : ∀ j : b.support,
        0 ≤ (rootCoeff b (w.1.indexEquiv β) j : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ j.1) := fun j =>
      mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos j) (hw_dom j)
    have hi_term : (rootCoeff b (w.1.indexEquiv β) i : ℚ) * weylActDualQ w f (P.rootSpanMem ℤ i.1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum_zero i (Finset.mem_univ i)
    have hcast0 : (rootCoeff b (w.1.indexEquiv β) i : ℚ) = 0 :=
      (mul_eq_zero.mp hi_term).resolve_right (ne_of_gt hi_pos)
    exact Int.cast_eq_zero.mp hcast0
  letI := P.indexNeg
  rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
  · exact hpos_case γ hγ hpos
  · have hneg_mem : P.reflectionPerm γ γ ∈ weylImage w Ψ :=
      (hΨ.weylImage w).neg_mem hγ (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
    have h0 := hpos_case (P.reflectionPerm γ γ) hneg_mem hneg
    rw [rootCoeff_neg] at h0
    omega

/-- **Discrete Alcove Minimization Theorem** (pure `ℚ` + `Nat.find`, zero topology!):
For any irreducible `P` (with unique component `C₀` of base `b` and highest root `θ`) and any
`f : RootDualQ P`, there exist `w : P.weylGroup` and `t : P.corootSpan ℤ` such that
`g = weylActDualQ w f + evalCorootQ t` lies in the closed fundamental alcove:
`∀ j : b.support, 0 ≤ g(α_j)` and `g(θ) ≤ 1`. -/
theorem exists_mem_closedAlcove (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (f : RootDualQ P) :
    ∃ (w : P.weylGroup) (t : P.corootSpan ℤ),
      let g := weylActDualQ w f + evalCorootQ t
      (∀ j : b.support, 0 ≤ g (P.rootSpanMem ℤ j.1)) ∧
      g (P.rootSpanMem ℤ (highestRootOfComp b C₀)) ≤ 1 := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  have hθ_pos : 0 < b.height θ := isPos_highestRootOfComp b C₀
  -- Define interior alcove point `x₀ : RootDualQ P` with `x₀(α_j) = 1 / (b.height θ + 1)`.
  let H : ℕ := (b.height θ).toNat + 1
  have hH_pos : (0 : ℚ) < (H : ℚ) := Nat.cast_pos.mpr (by omega)
  have hH_eq : (H : ℚ) = (b.height θ : ℚ) + 1 := by
    have : ((b.height θ).toNat : ℤ) = b.height θ := Int.toNat_of_nonneg (le_of_lt hθ_pos)
    dsimp only [H]; push_cast; exact_mod_cast congrArg (· + 1) this
  let x₀ : RootDualQ P :=
    (b.toWeightBasisInt.constr ℤ fun _ : b.support => (1 / (H : ℚ)))
  have hx₀_simple : ∀ j : b.support, x₀ (P.rootSpanMem ℤ j.1) = 1 / (H : ℚ) := fun j => by
    have hj : P.rootSpanMem ℤ j.1 = b.toWeightBasisInt j :=
      Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j).symm
    rw [hj]
    exact b.toWeightBasisInt.constr_basis ℤ _ j
  have hx₀_θ : x₀ (P.rootSpanMem ℤ θ) = (b.height θ : ℚ) / (H : ℚ) := by
    have hθ_sum : P.rootSpanMem ℤ θ = ∑ j : b.support, rootCoeff b θ j • P.rootSpanMem ℤ j.1 :=
      Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b θ)
    rw [hθ_sum, map_sum]
    simp only [map_zsmul, zsmul_eq_mul, hx₀_simple, mul_one_div, ← Finset.sum_div]
    congr 1
    rw [height_eq_sum_rootCoeff b θ, Int.cast_sum]
  have hx₀_θ_lt : x₀ (P.rootSpanMem ℤ θ) < 1 := by
    rw [hx₀_θ, div_lt_one hH_pos, hH_eq]; linarith
  -- Common denominator `q` for `f` on `b.support`!
  let q : ℕ := ∏ j : b.support, (f (P.rootSpanMem ℤ j.1)).den
  have hq_pos : 0 < q := Finset.prod_pos fun j _ => (f (P.rootSpanMem ℤ j.1)).pos
  have hf_int : ∀ x : P.rootSpan ℤ, ∃ z : ℤ, (q : ℚ) * f x = (z : ℚ) := by
    intro x
    have hx := b.toWeightBasisInt.sum_repr x
    rw [← hx, map_sum, Finset.mul_sum]
    have hterm : ∀ j : b.support, ∃ z : ℤ,
        (q : ℚ) * f (b.toWeightBasisInt.repr x j • b.toWeightBasisInt j) = (z : ℚ) := by
      intro j
      rw [map_zsmul]
      have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
        Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
      rw [hj, zsmul_eq_mul]
      have hdvd : (f (P.rootSpanMem ℤ j.1)).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      generalize f (P.rootSpanMem ℤ j.1) = r at hdvd ⊢
      refine ⟨b.toWeightBasisInt.repr x j * r.num * (q / r.den : ℕ), ?_⟩
      have hmul : (q / r.den : ℕ) * r.den = q := Nat.div_mul_cancel hdvd
      have hmulQ : ((q / r.den : ℕ) : ℚ) * (r.den : ℚ) = (q : ℚ) := by exact_mod_cast hmul
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hden_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
        conv_lhs => rhs; rw [← Rat.num_div_den r]
        exact mul_div_cancel₀ _ hden_ne
      have hqr : (q : ℚ) * r = (r.num : ℚ) * ((q / r.den : ℕ) : ℚ) := by
        calc (q : ℚ) * r = ((q / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by rw [← hmulQ]; ring
          _ = ((q / r.den : ℕ) : ℚ) * (r.num : ℚ) := by rw [hden_mul]
          _ = (r.num : ℚ) * ((q / r.den : ℕ) : ℚ) := by ring
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
      calc (q : ℚ) * ((b.toWeightBasisInt.repr x j : ℚ) * r)
          = (b.toWeightBasisInt.repr x j : ℚ) * ((q : ℚ) * r) := by ring
        _ = (b.toWeightBasisInt.repr x j : ℚ) * ((r.num : ℚ) * ((q / r.den : ℕ) : ℚ)) := by rw [hqr]
        _ = _ := by ring
    choose zs hzs using hterm
    refine ⟨∑ j : b.support, zs j, ?_⟩
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => hzs j
  -- So for EVERY `g = w • f + evalCorootQ t`, `D * (g - x₀)` is `ℤ`-valued on `P.rootSpan ℤ`,
  -- where `D := q * H > 0`, hence `D^2 * dualFormQ (g - x₀) (g - x₀)` is a natural number!
  let D : ℕ := q * H
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hq_pos (by omega))
  have hD_int : ∀ (w : P.weylGroup) (t : P.corootSpan ℤ) (α : ι),
      ∃ z : ℤ, (D : ℚ) * ((weylActDualQ w f + evalCorootQ t - x₀) (P.rootSpanMem ℤ α)) = (z : ℚ) := by
    intro w t α
    obtain ⟨zf, hzf⟩ := hf_int (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))
    have hx₀_α : (H : ℚ) * x₀ (P.rootSpanMem ℤ α) = (b.height α : ℚ) := by
      have hα_sum : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
      rw [hα_sum, map_sum, Finset.mul_sum]
      simp only [map_zsmul, zsmul_eq_mul, hx₀_simple]
      have hH_ne : (H : ℚ) ≠ 0 := ne_of_gt hH_pos
      have hcongr : ∑ j : b.support, (H : ℚ) * ((rootCoeff b α j : ℚ) * (1 / (H : ℚ))) =
          ∑ j : b.support, (rootCoeff b α j : ℚ) := by
        refine Finset.sum_congr rfl fun j _ => by field_simp [hH_ne]
      rw [hcongr, height_eq_sum_rootCoeff b α, Int.cast_sum]
    refine ⟨(H : ℤ) * zf + (D : ℤ) * P.toLinearMap (P.root α) t.1 - (q : ℤ) * b.height α, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, weylActDualQ_apply_root]
    change (D : ℚ) * (f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) +
      (P.toLinearMap (P.root α) t.1 : ℚ) - x₀ (P.rootSpanMem ℤ α)) = _
    have hD_cast : (D : ℚ) = (q : ℚ) * (H : ℚ) := by simp [D]
    push_cast
    calc (D : ℚ) * (f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α)) +
          (P.toLinearMap (P.root α) t.1 : ℚ) - x₀ (P.rootSpanMem ℤ α))
        = (H : ℚ) * ((q : ℚ) * f (P.rootSpanMem ℤ (w⁻¹.1.indexEquiv α))) +
          (D : ℚ) * (P.toLinearMap (P.root α) t.1 : ℚ) -
          (q : ℚ) * ((H : ℚ) * x₀ (P.rootSpanMem ℤ α)) := by rw [hD_cast]; ring
      _ = (H : ℚ) * (zf : ℚ) + (D : ℚ) * (P.toLinearMap (P.root α) t.1 : ℚ) -
          (q : ℚ) * (b.height α : ℚ) := by rw [hzf, hx₀_α]
  have hnorm_nat : ∀ (w : P.weylGroup) (t : P.corootSpan ℤ),
      ∃ N : ℕ, (D : ℚ) ^ 2 * dualFormQ (weylActDualQ w f + evalCorootQ t - x₀)
        (weylActDualQ w f + evalCorootQ t - x₀) = (N : ℚ) := by
    intro w t
    choose zs hzs using fun α : ι => hD_int w t α
    refine ⟨∑ α : ι, (zs α).natAbs ^ 2, ?_⟩
    simp only [dualFormQ, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsq : ((zs α).natAbs : ℚ) ^ 2 = (zs α : ℚ) ^ 2 := by
      have hsqZ : ((zs α).natAbs : ℤ) ^ 2 = zs α ^ 2 := Int.natAbs_sq (zs α)
      calc ((zs α).natAbs : ℚ) ^ 2
          = ((((zs α).natAbs : ℤ) ^ 2 : ℤ) : ℚ) := by rw [Int.cast_pow, Int.cast_natCast]
        _ = ((zs α ^ 2 : ℤ) : ℚ) := by rw [hsqZ]
        _ = (zs α : ℚ) ^ 2 := by rw [Int.cast_pow]
    rw [hsq, ← hzs α]; ring
  -- Minimize `N : ℕ` via `Nat.find`!
  let Pred : ℕ → Prop := fun N =>
    ∃ (w : P.weylGroup) (t : P.corootSpan ℤ),
      (D : ℚ) ^ 2 * dualFormQ (weylActDualQ w f + evalCorootQ t - x₀)
        (weylActDualQ w f + evalCorootQ t - x₀) = (N : ℚ)
  have hex_Pred : ∃ N, Pred N := by
    obtain ⟨N, hN⟩ := hnorm_nat 1 0
    exact ⟨N, 1, 0, hN⟩
  let Nmin := Nat.find hex_Pred
  obtain ⟨w, t, hwt_min⟩ := Nat.find_spec hex_Pred
  let g := weylActDualQ w f + evalCorootQ t
  have hmin : ∀ (w' : P.weylGroup) (t' : P.corootSpan ℤ),
      dualFormQ (g - x₀) (g - x₀) ≤
        dualFormQ (weylActDualQ w' f + evalCorootQ t' - x₀)
          (weylActDualQ w' f + evalCorootQ t' - x₀) := by
    intro w' t'
    obtain ⟨N', hN'⟩ := hnorm_nat w' t'
    have hleN : Nmin ≤ N' := Nat.find_min' hex_Pred ⟨w', t', hN'⟩
    have hleQ : (Nmin : ℚ) ≤ (N' : ℚ) := Nat.cast_le.mpr hleN
    rw [← hwt_min, ← hN'] at hleQ
    exact le_of_mul_le_mul_left hleQ (pow_pos hD_pos 2)
  refine ⟨w, t, fun j => ?_, ?_⟩
  · -- Simple wall `0 ≤ g(α_j)`: compare `g` with `s_j • g`!
    let w' := weylRefl P j.1 * w
    let t' : P.corootSpan ℤ := ⟨(weylRefl P j.1)⁻¹.1.coweightMap t.1, by
      have := corootSpan_comap_weyl (weylRefl P j.1)⁻¹
      exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩
    have hg' : weylActDualQ w' f + evalCorootQ t' = weylActDualQ (weylRefl P j.1) g := by
      simp only [w', t', g, weylActDualQ_mul]
      ext x
      simp only [LinearMap.add_apply, weylActDualQ, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk]
      have htr := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 (weylRefl P j.1)⁻¹.1.toHom
      have htx : P.toLinearMap ((weylRefl P j.1)⁻¹.1.weightMap x.1) t.1 =
          P.toLinearMap x.1 ((weylRefl P j.1)⁻¹.1.coweightMap t.1) :=
        congrArg (fun φ => φ x.1) htr
      rw [htx]
    have hle := hmin w' t'
    rw [hg'] at hle
    let u := evalCorootQ (P.flip.rootSpanMem ℤ j.1)
    have hdiff : dualFormQ (weylActDualQ (weylRefl P j.1) g - x₀)
          (weylActDualQ (weylRefl P j.1) g - x₀) -
        dualFormQ (g - x₀) (g - x₀) =
        g (P.rootSpanMem ℤ j.1) * x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := by
      have hself : dualFormQ (weylActDualQ (weylRefl P j.1) g) (weylActDualQ (weylRefl P j.1) g) =
          dualFormQ g g := dualFormQ_weyl (weylRefl P j.1) g g
      have hexp1 : ∀ a b : RootDualQ P,
          dualFormQ (a - b) (a - b) = dualFormQ a a - 2 * dualFormQ a b + dualFormQ b b := fun a b => by
        rw [sub_eq_add_neg, dualFormQ_add_left, dualFormQ_add_right, dualFormQ_add_right,
          dualFormQ_neg_right, dualFormQ_symm (-b) a, dualFormQ_neg_right,
          dualFormQ_neg_right, dualFormQ_symm (-b) b, dualFormQ_neg_right]
        ring
      rw [hexp1, hexp1, hself, weylActDualQ_refl j.1 g, dualFormQ_sub_left, dualFormQ_smul_left]
      have h2 : 2 * dualFormQ x₀ u = x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u :=
        two_mul_dualFormQ_evalCorootQ x₀ j.1
      change dualFormQ g g - 2 * (dualFormQ g x₀ - g (P.rootSpanMem ℤ j.1) * dualFormQ u x₀) +
        dualFormQ x₀ x₀ - (dualFormQ g g - 2 * dualFormQ g x₀ + dualFormQ x₀ x₀) = _
      rw [dualFormQ_symm u x₀]
      calc dualFormQ g g - 2 * (dualFormQ g x₀ - g (P.rootSpanMem ℤ j.1) * dualFormQ x₀ u) +
            dualFormQ x₀ x₀ - (dualFormQ g g - 2 * dualFormQ g x₀ + dualFormQ x₀ x₀)
          = g (P.rootSpanMem ℤ j.1) * (2 * dualFormQ x₀ u) := by ring
        _ = g (P.rootSpanMem ℤ j.1) * (x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u) := by rw [h2]
        _ = _ := by ring
    have hnn : 0 ≤ g (P.rootSpanMem ℤ j.1) * x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := by linarith
    have hx₀_pos : 0 < x₀ (P.rootSpanMem ℤ j.1) := by rw [hx₀_simple j]; exact one_div_pos.mpr hH_pos
    have hu_pos : 0 < dualFormQ u u := dualFormQ_evalCorootQ_pos j.1
    have hmul_pos : 0 < x₀ (P.rootSpanMem ℤ j.1) * dualFormQ u u := mul_pos hx₀_pos hu_pos
    change 0 ≤ g (P.rootSpanMem ℤ j.1)
    nlinarith
  · -- Affine wall `g(θ) ≤ 1`: compare `g` with `s_θ • g + evalCorootQ θ^∨`!
    let w' := weylRefl P θ * w
    let t' : P.corootSpan ℤ :=
      ⟨(weylRefl P θ)⁻¹.1.coweightMap t.1, by
        have := corootSpan_comap_weyl (weylRefl P θ)⁻¹
        exact (SetLike.ext_iff.mp this t.1).mpr t.2⟩ + ⟨P.coroot θ, Submodule.subset_span ⟨θ, rfl⟩⟩
    let u := evalCorootQ (P.flip.rootSpanMem ℤ θ)
    have hg' : weylActDualQ w' f + evalCorootQ t' = g + (1 - g (P.rootSpanMem ℤ θ)) • u := by
      have hstep : weylActDualQ w' f + evalCorootQ t' = weylActDualQ (weylRefl P θ) g + u := by
        simp only [w', t', g, u, weylActDualQ_mul]
        ext x
        simp only [LinearMap.add_apply, weylActDualQ, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.coe_add, map_add, Int.cast_add]
        have htr := RootPairing.Hom.weight_coweight_transpose_apply P P t.1 (weylRefl P θ)⁻¹.1.toHom
        have htx : P.toLinearMap ((weylRefl P θ)⁻¹.1.weightMap x.1) t.1 =
            P.toLinearMap x.1 ((weylRefl P θ)⁻¹.1.coweightMap t.1) :=
          congrArg (fun φ => φ x.1) htr
        rw [htx]
        change _ + (_ + (P.toLinearMap x.1 (P.coroot θ) : ℚ)) = _ + _ + (P.toLinearMap x.1 (P.coroot θ) : ℚ)
        ring
      rw [hstep, weylActDualQ_refl θ g]
      ext x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, u]
      ring
    have hle := hmin w' t'
    rw [hg'] at hle
    let y := g - x₀
    let c := 1 - g (P.rootSpanMem ℤ θ)
    have hdiff : dualFormQ (g + c • u - x₀) (g + c • u - x₀) - dualFormQ y y =
        c * (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := by
      have hre : g + c • u - x₀ = y + c • u := by dsimp [y]; abel
      rw [hre]
      simp only [dualFormQ_add_left, dualFormQ_add_right, dualFormQ_smul_left, dualFormQ_smul_right,
        dualFormQ_symm u y]
      have h2 : 2 * dualFormQ y u = y (P.rootSpanMem ℤ θ) * dualFormQ u u :=
        two_mul_dualFormQ_evalCorootQ y θ
      have hyθ : y (P.rootSpanMem ℤ θ) = g (P.rootSpanMem ℤ θ) - x₀ (P.rootSpanMem ℤ θ) := rfl
      rw [hyθ] at h2
      calc dualFormQ y y + c * dualFormQ y u + c * (dualFormQ y u + c * dualFormQ u u) - dualFormQ y y
          = c * (2 * dualFormQ y u + c * dualFormQ u u) := by ring
        _ = c * ((g (P.rootSpanMem ℤ θ) - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u +
              (1 - g (P.rootSpanMem ℤ θ)) * dualFormQ u u) := by rw [h2]
        _ = _ := by ring
    have hnn : 0 ≤ c * (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := by linarith
    have hu_pos : 0 < dualFormQ u u := dualFormQ_evalCorootQ_pos θ
    have h1x_pos : 0 < 1 - x₀ (P.rootSpanMem ℤ θ) := by linarith
    have hmul_pos : 0 < (1 - x₀ (P.rootSpanMem ℤ θ)) * dualFormQ u u := mul_pos h1x_pos hu_pos
    have hc_nn : 0 ≤ c := by nlinarith
    dsimp only [c] at hc_nn
    change g (P.rootSpanMem ℤ θ) ≤ 1
    linarith

/-- **Borel–de Siebenthal Containment Theorem** for an irreducible finite reduced `RootDatum P`:
Every proper closed subsystem `Ψ ⊊ ι` is `W`-conjugate into EITHER:
- a standard Levi subsystem `{γ | rootCoeff b γ i = 0}` for some `i : b.support`, OR
- a maximal-rank Borel–de Siebenthal subsystem `{γ | c_i ∣ rootCoeff b γ i}` for some
  `i : b.support` with `2 ≤ c_i := rootCoeff b (highestRootOfComp b C₀) i`. -/
theorem borel_de_siebenthal_containment (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ) (hproper : Ψ ≠ Set.univ) :
    ∃ (w : P.weylGroup) (i : b.support),
      (∀ γ ∈ weylImage w Ψ, rootCoeff b γ i = 0) ∨
      (2 ≤ rootCoeff b (highestRootOfComp b C₀) i ∧
        ∀ γ ∈ weylImage w Ψ, rootCoeff b (highestRootOfComp b C₀) i ∣ rootCoeff b γ i) := by
  classical
  let θ := highestRootOfComp b C₀
  let N : Submodule ℤ (P.rootSpan ℤ) := (subsystemRootSpan P Ψ).comap (P.rootSpan ℤ).subtype
  have hN_lt : N < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hproper
    apply eq_univ_of_closed_of_rootSpan_eq hΨ
    refine le_antisymm (subsystemRootSpan_le_rootSpan P Ψ) fun x hx => ?_
    have : (⟨x, hx⟩ : P.rootSpan ℤ) ∈ N := by rw [htop]; trivial
    exact this
  let Q := P.rootSpan ℤ ⧸ N
  have hQ_nontriv : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hN_lt)
  -- Dichotomy: either `Q` has a non-torsion element (rank drop → nonzero `f ⊥ Ψ`),
  -- or `Q` is finite nontrivial (prime quotient `ℤΦ →+ ZMod q` vanishing on `Ψ`).
  by_cases htor : ∀ x : P.rootSpan ℤ, ∃ n : ℕ, 0 < n ∧ n • x ∈ N
  · -- Case 2: `Q` is finite nontrivial!
    choose ns hns_pos hns_mem using fun j : b.support => htor (b.toWeightBasisInt j)
    let D : ℕ := ∏ j : b.support, ns j
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => hns_pos j
    have hD_ann : ∀ x : P.rootSpan ℤ, D • x ∈ N := by
      intro x
      rw [← b.toWeightBasisInt.sum_repr x, Finset.smul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_comm]
      have hdvd : ns j ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, mul_nsmul, ← natCast_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ (m : ℤ) (hns_mem j))
    -- So `Q` is a quotient of `(b.support → ZMod D)`, hence finite!
    have hQ_fin : Finite Q := by
      haveI : NeZero D := ⟨ne_of_gt hD_pos⟩
      let π : (b.support → ZMod D) → Q := fun v =>
        Submodule.Quotient.mk (∑ j : b.support, ((v j).val : ℤ) • b.toWeightBasisInt j)
      refine Finite.of_surjective π fun q => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      refine ⟨fun j => (b.toWeightBasisInt.repr x j : ZMod D), ?_⟩
      dsimp only [π]
      apply (Submodule.Quotient.eq N).mpr
      have hsub : (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
            b.toWeightBasisInt j)) - x =
          ∑ j : b.support, ((((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) -
            b.toWeightBasisInt.repr x j) • b.toWeightBasisInt j) := by
        calc (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
              b.toWeightBasisInt j)) - x
            = (∑ j : b.support, (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) •
                b.toWeightBasisInt j)) -
              ∑ j : b.support, b.toWeightBasisInt.repr x j • b.toWeightBasisInt j := by
                rw [b.toWeightBasisInt.sum_repr x]
          _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by rw [sub_smul]
      rw [hsub]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hdvd : (D : ℤ) ∣ (((b.toWeightBasisInt.repr x j : ZMod D).val : ℤ) -
          b.toWeightBasisInt.repr x j) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, mul_comm, mul_smul, natCast_zsmul]
      exact Submodule.smul_mem _ m (hD_ann _)
    -- Pick a prime `p` dividing `Nat.card Q` (since `Nontrivial Q`, `1 < Nat.card Q`).
    have hcard_gt1 : 1 < Nat.card Q := Finite.one_lt_card
    let p := (Nat.card Q).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ Nat.card Q := Nat.minFac_dvd _
    -- `Q ⧸ p•Q` is nontrivial (otherwise `x ↦ p • x` on finite `Q` is bijective, contradicting Cauchy)!
    let pQ : Submodule ℤ Q := LinearMap.range (LinearMap.lsmul ℤ Q (p : ℤ))
    have hpQ_lt : pQ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hsurj : Function.Surjective (fun q : Q => p • q) := by
        intro q
        have hmem : q ∈ pQ := by rw [htop]; trivial
        obtain ⟨q', hq'⟩ := hmem
        exact ⟨q', by simpa [natCast_zsmul] using hq'⟩
      have hinj : Function.Injective (fun q : Q => p • q) := Finite.injective_iff_surjective.mpr hsurj
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card' (G := Q) p hp_dvd
      have hpq : p • q = 0 := by rw [← hq_ord]; exact addOrderOf_nsmul_eq_zero q
      have hq0 : q = 0 := hinj (by dsimp only; rw [hpq, smul_zero])
      rw [hq0, addOrderOf_zero] at hq_ord
      exact hp.ne_one hq_ord.symm
    let V := Q ⧸ pQ
    have hV_nontriv : Nontrivial V := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hpQ_lt)
    -- Give `V` a `ZMod p`-module structure (since `p • v = 0` for all `v : V`)!
    have hpV : ∀ v : V, p • v = 0 := fun v => by
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective pQ v
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← natCast_zsmul]
      exact ⟨q, rfl⟩
    have hmodV : ∀ (v : V) (a b : ℕ), a % p = b % p → a • v = b • v := fun v a b hab => by
      have ha : a • v = (a % p) • v := by
        conv_lhs => rw [← Nat.div_add_mod a p]
        rw [add_nsmul, mul_comm p, mul_nsmul, hpV, zero_add]
      have hb : b • v = (b % p) • v := by
        conv_lhs => rw [← Nat.div_add_mod b p]
        rw [add_nsmul, mul_comm p, mul_nsmul, hpV, zero_add]
      rw [ha, hb, hab]
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Module (ZMod p) V :=
      { smul := fun r v => r.val • v
        one_smul := fun v => by change (1 : ZMod p).val • v = v; simp [ZMod.val_one]
        mul_smul := fun r s v => by
          change (r * s).val • v = r.val • (s.val • v)
          rw [← mul_nsmul, mul_comm s.val r.val]
          exact hmodV v (r * s).val (r.val * s.val) (by rw [ZMod.val_mul, Nat.mod_mod])
        smul_zero := fun r => smul_zero r.val
        smul_add := fun r v₁ v₂ => smul_add r.val v₁ v₂
        add_smul := fun r s v => by
          change (r + s).val • v = r.val • v + s.val • v
          rw [← add_nsmul]
          exact hmodV v (r + s).val (r.val + s.val) (by rw [ZMod.val_add, Nat.mod_mod])
        zero_smul := fun v => by change (0 : ZMod p).val • v = 0; simp }
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨φV, hφV⟩ := exists_dual_ne_zero_of_ne_zero (K := ZMod p) hv₀
    -- Compose `P.rootSpan ℤ → Q → V → ZMod p`!
    let ψ : P.rootSpan ℤ →+ ZMod p :=
      φV.toAddMonoidHom.comp
        ((Submodule.mkQ pQ).toAddMonoidHom.comp (Submodule.mkQ N).toAddMonoidHom)
    have hψ_zero : ∀ x ∈ N, ψ x = 0 := fun x hx => by
      simp [ψ, (Submodule.Quotient.mk_eq_zero N).mpr hx]
    have hψ_ne : ∃ j : b.support, ψ (b.toWeightBasisInt j) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ x : P.rootSpan ℤ, ψ x = 0 := fun x => by
        rw [← b.toWeightBasisInt.sum_repr x, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hall j, smul_zero]
      obtain ⟨q₀, hq₀⟩ := Submodule.Quotient.mk_surjective pQ v₀
      obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective N q₀
      apply hφV
      rw [← hq₀, ← hx₀]
      exact h0 x₀
    -- Build `f : RootDualQ P` by `f(α_j) = (ψ(α_j).val : ℚ) / p`!
    let f : RootDualQ P :=
      b.toWeightBasisInt.constr ℤ fun j : b.support => ((ψ (b.toWeightBasisInt j)).val : ℚ) / (p : ℚ)
    have hf_mod : ∀ x : P.rootSpan ℤ,
        ((∑ j : b.support, b.toWeightBasisInt.repr x j * (ψ (b.toWeightBasisInt j)).val : ℤ) : ZMod p) =
          ψ x := fun x => by
      conv_rhs => rw [← b.toWeightBasisInt.sum_repr x, map_sum]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, map_zsmul,
        zsmul_eq_mul]
    have hf_val : ∀ x : P.rootSpan ℤ,
        f x = ((∑ j : b.support, b.toWeightBasisInt.repr x j * (ψ (b.toWeightBasisInt j)).val : ℤ) : ℚ) /
          (p : ℚ) := fun x => by
      conv_lhs => rw [← b.toWeightBasisInt.sum_repr x, map_sum]
      simp only [map_zsmul, zsmul_eq_mul, f, Module.Basis.constr_basis, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Finset.sum_div, mul_div_assoc]
    have hf_int_iff : ∀ x : P.rootSpan ℤ, (∃ z : ℤ, f x = (z : ℚ)) ↔ ψ x = 0 := fun x => by
      rw [hf_val x, ← hf_mod x, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply Int.cast_injective (α := ℚ)
        push_cast
        have := (div_eq_iff hp_ne).mp hz
        push_cast at this
        linarith
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [hz, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hp_ne]
    -- Move `f` into the closed fundamental alcove!
    obtain ⟨w, t, hg_nn, hg_θ⟩ := exists_mem_closedAlcove b C₀ f
    let g := weylActDualQ w f + evalCorootQ t
    have hg_int_Ψ : ∀ γ ∈ weylImage w Ψ, ∃ z : ℤ, g (P.rootSpanMem ℤ γ) = (z : ℚ) := by
      rintro _ ⟨β, hβ, rfl⟩
      have hβ_int : ∃ z : ℤ, f (P.rootSpanMem ℤ β) = (z : ℚ) :=
        (hf_int_iff _).mpr (hψ_zero _ (Submodule.subset_span ⟨β, hβ, rfl⟩))
      obtain ⟨z, hz⟩ := hβ_int
      refine ⟨z + P.toLinearMap (P.root (w.1.indexEquiv β)) t.1, ?_⟩
      simp only [g, LinearMap.add_apply, weylActDualQ_apply_root]
      have h1 : w⁻¹.1.indexEquiv (w.1.indexEquiv β) = β :=
        congrArg (fun u : P.weylGroup => u.1.indexEquiv β) (inv_mul_cancel w)
      rw [h1, hz]; push_cast; rfl
    have hg_not_all_int : ¬ ∀ j : b.support, ∃ z : ℤ, g (P.rootSpanMem ℤ j.1) = (z : ℚ) := by
      intro hall
      have hwf_all_int : ∀ x : P.rootSpan ℤ, ∃ z : ℤ, weylActDualQ w f x = (z : ℚ) := by
        intro x
        rw [← b.toWeightBasisInt.sum_repr x, map_sum]
        choose zj hzj using fun j : b.support => hall j
        refine ⟨∑ j : b.support, b.toWeightBasisInt.repr x j *
          (zj j - P.toLinearMap (P.root j.1) t.1), ?_⟩
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : b.toWeightBasisInt j = P.rootSpanMem ℤ j.1 :=
          Subtype.ext (RootPairing.Base.coe_toWeightBasisInt_apply b j)
        rw [hj, map_zsmul, zsmul_eq_mul]
        have hgj := hzj j
        simp only [g, LinearMap.add_apply, evalCorootQ, LinearMap.coe_mk, AddHom.coe_mk] at hgj
        have hsub : weylActDualQ w f (P.rootSpanMem ℤ j.1) =
            (zj j : ℚ) - (P.toLinearMap (P.root j.1) t.1 : ℚ) := by linarith
        rw [hsub]; push_cast; ring
      obtain ⟨j₀, hj₀⟩ := hψ_ne
      apply hj₀
      rw [← hf_int_iff]
      have hx_mem : w.1.weightMap (b.toWeightBasisInt j₀).1 ∈ P.rootSpan ℤ :=
        (SetLike.ext_iff.mp (rootSpan_map_weyl w) _).mp (Submodule.mem_map_of_mem (b.toWeightBasisInt j₀).2)
      obtain ⟨z, hz⟩ := hwf_all_int ⟨w.1.weightMap (b.toWeightBasisInt j₀).1, hx_mem⟩
      refine ⟨z, ?_⟩
      rw [← hz]
      change f (b.toWeightBasisInt j₀) = f ⟨w⁻¹.1.weightMap (w.1.weightMap (b.toWeightBasisInt j₀).1), _⟩
      congr 1; apply Subtype.ext
      have h1 : (w⁻¹ * w : P.weylGroup) = 1 := inv_mul_cancel w
      exact (congrArg (fun u : P.weylGroup => u.1.weightMap (b.toWeightBasisInt j₀).1) h1).symm
    -- Now analyze the support `S = {j : b.support | 0 < g(α_j)}`!
    let S : Finset b.support := Finset.univ.filter fun j => 0 < g (P.rootSpanMem ℤ j.1)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hg_not_all_int
      intro j
      refine ⟨0, ?_⟩
      have hnot : j ∉ S := by rw [hempty]; exact Finset.notMem_empty _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact_mod_cast le_antisymm hnot (hg_nn j)
    -- Every positive root `γ` has `0 ≤ g(γ) ≤ g(θ)`.
    have hg_expand : ∀ α : ι, g (P.rootSpanMem ℤ α) =
        ∑ j : b.support, (rootCoeff b α j : ℚ) * g (P.rootSpanMem ℤ j.1) := fun α => by
      have hα : P.rootSpanMem ℤ α = ∑ j : b.support, rootCoeff b α j • P.rootSpanMem ℤ j.1 :=
        Subtype.ext (by simp only [Submodule.coe_sum, SetLike.val_smul]; exact root_eq_sum_rootCoeff b α)
      rw [hα, map_sum]
      simp only [map_zsmul, zsmul_eq_mul]
    have hg_le_θ : ∀ α : ι, g (P.rootSpanMem ℤ α) ≤ g (P.rootSpanMem ℤ θ) := fun α => by
      rw [hg_expand α, hg_expand θ]
      refine Finset.sum_le_sum fun j _ => ?_
      have hαC : α ∈ compRoots b C₀ := Subsingleton.elim _ _
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (rootCoeff_le_highestRootOfComp b hαC j)) (hg_nn j)
    have hg_nn_pos : ∀ α : ι, b.IsPos α → 0 ≤ g (P.rootSpanMem ℤ α) := fun α hα => by
      rw [hg_expand α]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hα j) (hg_nn j)
    by_cases hlt1 : g (P.rootSpanMem ℤ θ) < 1
    · -- Subcase (a): `g(θ) < 1` → every `γ ∈ w(Ψ)` has `g(γ) = 0`, so `rootCoeff b γ i = 0` for any `i ∈ S`!
      obtain ⟨i, hiS⟩ := hSne
      have hi_pos : 0 < g (P.rootSpanMem ℤ i.1) := (Finset.mem_filter.mp hiS).2
      refine ⟨w, i, Or.inl fun γ hγ => ?_⟩
      have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → rootCoeff b u i = 0 := fun u hu hu_pos => by
        obtain ⟨z, hz⟩ := hg_int_Ψ u hu
        have h0 : (0 : ℚ) ≤ (z : ℚ) := hz ▸ hg_nn_pos u hu_pos
        have h1 : (z : ℚ) < 1 := lt_of_le_of_lt (hz ▸ hg_le_θ u) hlt1
        have hz0 : z = 0 := by
          have h0' : (0 : ℤ) ≤ z := by exact_mod_cast h0
          have h1' : z < 1 := Int.cast_lt.mp (by exact_mod_cast h1)
          omega
        rw [hz0, Int.cast_zero, hg_expand u] at hz
        have hterm0 : (rootCoeff b u i : ℚ) * g (P.rootSpanMem ℤ i.1) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos j) (hg_nn j)).mp
            hz i (Finset.mem_univ i)
        exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hi_pos))
      letI := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
      · exact hpos_case γ hγ hpos
      · have h0 := hpos_case (P.reflectionPerm γ γ) ((hΨ.weylImage w).neg_mem hγ (by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])) hneg
        rw [rootCoeff_neg] at h0; omega
    · -- `g(θ) = 1`!
      have hgθ_eq1 : g (P.rootSpanMem ℤ θ) = 1 := le_antisymm hg_θ (not_lt.mp hlt1)
      by_cases hcardS : 1 < S.card
      · -- Subcase (b): `|S| ≥ 2` → construct nonzero `h : RootDualQ P` orthogonal to `weylImage w Ψ`!
        obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp hcardS
        have hi₁_pos : 0 < g (P.rootSpanMem ℤ i₁.1) := (Finset.mem_filter.mp hi₁).2
        have hi₂_pos : 0 < g (P.rootSpanMem ℤ i₂.1) := (Finset.mem_filter.mp hi₂).2
        let h : RootDualQ P := b.toWeightBasisInt.constr ℤ fun j : b.support =>
          if j = i₁ then (rootCoeff b θ i₂ : ℚ)
          else if j = i₂ then -(rootCoeff b θ i₁ : ℚ)
          else 0
        have hh_ne : h ≠ 0 := by
          intro h0
          have h1 := congrArg (fun φ : RootDualQ P => φ (b.toWeightBasisInt i₁)) h0
          simp only [h, Module.Basis.constr_basis, ↓reduceIte, LinearMap.zero_apply] at h1
          have hpos2 : 0 < rootCoeff b θ i₂ :=
            rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
              (pairing_highestRootOfComp_nonneg b C₀) ⟨i₂, Subsingleton.elim _ _⟩
          have h0' : rootCoeff b θ i₂ = 0 := Int.cast_eq_zero.mp h1
          omega
        have hh_zero : ∀ γ ∈ weylImage w Ψ, h (P.rootSpanMem ℤ γ) = 0 := by
          have hpos_case : ∀ u ∈ weylImage w Ψ, b.IsPos u → h (P.rootSpanMem ℤ u) = 0 := by
            intro u hu hu_pos
            have hu_exp : h (P.rootSpanMem ℤ u) =
                (rootCoeff b u i₁ : ℚ) * (rootCoeff b θ i₂ : ℚ) -
                (rootCoeff b u i₂ : ℚ) * (rootCoeff b θ i₁ : ℚ) := by
              have hsum : P.rootSpanMem ℤ u = ∑ j : b.support, rootCoeff b u j • b.toWeightBasisInt j :=
                Subtype.ext (by
                  simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
                  exact root_eq_sum_rootCoeff b u)
              rw [hsum, map_sum]
              simp only [map_zsmul, zsmul_eq_mul, h, Module.Basis.constr_basis]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
              have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hi₂_mem]
              have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
                  (rootCoeff b u j : ℚ) *
                    (if j = i₁ then (rootCoeff b θ i₂ : ℚ) else if j = i₂ then -(rootCoeff b θ i₁ : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
                  have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                  simp [hj1, hj2]
              rw [hrest, add_zero]
              simp [hne12.symm]; ring
            rw [hu_exp]
            obtain ⟨z, hz⟩ := hg_int_Ψ u hu
            have h0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hg_nn_pos u hu_pos)
            have h1 : z ≤ 1 := Int.cast_le.mp (by exact_mod_cast (hz ▸ hgθ_eq1 ▸ hg_le_θ u))
            have hcases : z = 0 ∨ z = 1 := by omega
            rcases hcases with rfl | rfl
            · rw [Int.cast_zero, hg_expand u] at hz
              have hterm : ∀ j : b.support,
                  (rootCoeff b u j : ℚ) * g (P.rootSpanMem ℤ j.1) = 0 := fun j =>
                (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
                  mul_nonneg (by exact_mod_cast rootCoeff_nonneg_of_isPos b hu_pos l) (hg_nn l)).mp
                  hz j (Finset.mem_univ j)
              have hc1 : (rootCoeff b u i₁ : ℚ) = 0 :=
                (mul_eq_zero.mp (hterm i₁)).resolve_right (ne_of_gt hi₁_pos)
              have hc2 : (rootCoeff b u i₂ : ℚ) = 0 :=
                (mul_eq_zero.mp (hterm i₂)).resolve_right (ne_of_gt hi₂_pos)
              rw [hc1, hc2]; ring
            · have hdiff : ∑ j : b.support,
                  ((rootCoeff b θ j - rootCoeff b u j : ℤ) : ℚ) * g (P.rootSpanMem ℤ j.1) = 0 := by
                have hsub : g (P.rootSpanMem ℤ θ) - g (P.rootSpanMem ℤ u) = 0 := by
                  rw [hgθ_eq1, hz, Int.cast_one, sub_self]
                rw [hg_expand θ, hg_expand u, ← Finset.sum_sub_distrib] at hsub
                simpa only [← sub_mul, Int.cast_sub] using hsub
              have hnn_d : ∀ j : b.support,
                  0 ≤ ((rootCoeff b θ j - rootCoeff b u j : ℤ) : ℚ) * g (P.rootSpanMem ℤ j.1) := fun j => by
                have hle : rootCoeff b u j ≤ rootCoeff b θ j :=
                  rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u ∈ compRoots b C₀) j
                exact mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ rootCoeff b θ j - rootCoeff b u j)) (hg_nn j)
              have hd1 : ((rootCoeff b θ i₁ - rootCoeff b u i₁ : ℤ) : ℚ) = 0 :=
                (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn_d l).mp
                  hdiff i₁ (Finset.mem_univ _))).resolve_right (ne_of_gt hi₁_pos)
              have hd2 : ((rootCoeff b θ i₂ - rootCoeff b u i₂ : ℤ) : ℚ) = 0 :=
                (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn_d l).mp
                  hdiff i₂ (Finset.mem_univ _))).resolve_right (ne_of_gt hi₂_pos)
              have heq1 : (rootCoeff b u i₁ : ℚ) = (rootCoeff b θ i₁ : ℚ) := by
                push_cast at hd1; linarith
              have heq2 : (rootCoeff b u i₂ : ℚ) = (rootCoeff b θ i₂ : ℚ) := by
                push_cast at hd2; linarith
              rw [heq1, heq2]; ring
          intro γ hγ
          letI := P.indexNeg
          rcases RootPairing.Base.IsPos.or_neg b γ with hpos | hneg
          · exact hpos_case γ hγ hpos
          · have h0 := hpos_case (P.reflectionPerm γ γ) ((hΨ.weylImage w).neg_mem hγ (by
              rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])) hneg
            have hneg_mem : P.rootSpanMem ℤ (P.reflectionPerm γ γ) = -P.rootSpanMem ℤ γ :=
              Subtype.ext (by
                change P.root (P.reflectionPerm γ γ) = -P.root γ
                rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
            rw [hneg_mem, map_neg, neg_eq_zero] at h0
            exact h0
        obtain ⟨w', i, hlevi⟩ := exists_levi_of_ortho_dualQ b (hΨ.weylImage w) h hh_ne hh_zero
        refine ⟨w' * w, i, Or.inl fun γ hγ => ?_⟩
        rw [weylImage_mul] at hγ
        exact hlevi γ hγ
      · -- Subcase (c): `|S| = 1`, `S = {i}`!
        have hcard1 : S.card = 1 := le_antisymm (not_lt.mp hcardS) (Finset.card_pos.mpr hSne)
        obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp hcard1
        have hgj0 : ∀ j : b.support, j ≠ i → g (P.rootSpanMem ℤ j.1) = 0 := fun j hji => by
          have hnot : j ∉ S := by rw [hiS]; simp [hji]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hg_nn j)
        have hg_only_i : ∀ α : ι,
            g (P.rootSpanMem ℤ α) = (rootCoeff b α i : ℚ) * g (P.rootSpanMem ℤ i.1) := fun α => by
          rw [hg_expand α, Finset.sum_eq_single i]
          · intro j _ hji; rw [hgj0 j hji, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hci_pos : 0 < rootCoeff b θ i :=
          rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
            (pairing_highestRootOfComp_nonneg b C₀) ⟨i, Subsingleton.elim _ _⟩
        have hgi_eq : g (P.rootSpanMem ℤ i.1) = 1 / (rootCoeff b θ i : ℚ) := by
          have h1 := hg_only_i θ
          rw [hgθ_eq1] at h1
          have hne : (rootCoeff b θ i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hci_pos)
          field_simp [hne]; linarith
        have hci_ge2 : 2 ≤ rootCoeff b θ i := by
          by_contra hlt
          have hci1 : rootCoeff b θ i = 1 := by omega
          apply hg_not_all_int
          intro j
          by_cases hji : j = i
          · subst hji; refine ⟨1, ?_⟩; rw [hgi_eq, hci1]; norm_num
          · exact ⟨0, by rw [hgj0 j hji]; norm_num⟩
        refine ⟨w, i, Or.inr ⟨hci_ge2, fun γ hγ => ?_⟩⟩
        obtain ⟨z, hz⟩ := hg_int_Ψ γ hγ
        rw [hg_only_i γ, hgi_eq, mul_one_div] at hz
        have hne : (rootCoeff b θ i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hci_pos)
        have hmul : (rootCoeff b γ i : ℚ) = (z : ℚ) * (rootCoeff b θ i : ℚ) :=
          (div_eq_iff hne).mp hz
        refine ⟨z, ?_⟩
        apply Int.cast_injective (α := ℚ)
        push_cast; linarith
  · -- Case 1: `Q` has a non-torsion element → nonzero `f : RootDualQ P` vanishing on `Ψ`!
    push Not at htor
    obtain ⟨x₀, hx₀⟩ := htor
    -- Map `P.rootSpan ℤ` into `b.support → ℚ` via `b.toWeightBasisInt.repr`!
    let ιQ : P.rootSpan ℤ →ₗ[ℤ] (b.support → ℚ) :=
      { toFun := fun x j => (b.toWeightBasisInt.repr x j : ℚ)
        map_add' := fun x y => by ext j; simp
        map_smul' := fun r x => by ext j; simp }
    let U : Submodule ℚ (b.support → ℚ) := Submodule.span ℚ (ιQ '' (N : Set (P.rootSpan ℤ)))
    have hx₀_not_mem : ιQ x₀ ∉ U := by
      intro hmem
      rw [Submodule.mem_span_image_iff_exists_fun] at hmem
      obtain ⟨s, hs, c, hc⟩ := hmem
      -- Clear denominators of `c : s → ℚ`!
      let D : ℕ := ∏ u : s, (c u).den
      have hD_pos : 0 < D := Finset.prod_pos fun u _ => (c u).pos
      have hmul : ∀ u : s, ∃ z : ℤ, (D : ℚ) * c u = (z : ℚ) := fun u => by
        have hdvd : (c u).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
        generalize c u = r at hdvd ⊢
        refine ⟨r.num * (D / r.den : ℕ), ?_⟩
        have hm : (D / r.den : ℕ) * r.den = D := Nat.div_mul_cancel hdvd
        have hmQ : ((D / r.den : ℕ) : ℚ) * (r.den : ℚ) = (D : ℚ) := by exact_mod_cast hm
        have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hden_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
          conv_lhs => rhs; rw [← Rat.num_div_den r]
          exact mul_div_cancel₀ _ hden_ne
        rw [Int.cast_mul, Int.cast_natCast]
        calc (D : ℚ) * r = ((D / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by rw [← hmQ]; ring
          _ = ((D / r.den : ℕ) : ℚ) * (r.num : ℚ) := by rw [hden_mul]
          _ = (r.num : ℚ) * ((D / r.den : ℕ) : ℚ) := by ring
      choose zs hzs using hmul
      have heq_D : D • x₀ = ∑ u : s, zs u • u.1 := by
        apply b.toWeightBasisInt.repr.injective
        ext j
        apply Int.cast_injective (α := ℚ)
        have hcj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ιQ, LinearMap.coe_mk,
          AddHom.coe_mk] at hcj
        simp only [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, map_sum, map_zsmul, finsupp_sum_apply, Finsupp.smul_apply,
          smul_eq_mul, Int.cast_sum]
        rw [← hcj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc, hzs u]
      have hmem_N : D • x₀ ∈ N := by
        rw [heq_D]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hs u.2)
      exact hx₀ D hD_pos hmem_N
    -- Since `ιQ x₀ ∉ U`, `U < ⊤` in `(b.support → ℚ)`, so there is a nonzero `ℚ`-linear functional
    -- vanishing on `U`!
    let v₀ : (b.support → ℚ) ⧸ U := Submodule.Quotient.mk (ιQ x₀)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      exact hx₀_not_mem ((Submodule.Quotient.mk_eq_zero U).mp h0)
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero_of_ne_zero (K := ℚ) hv₀_ne
    let f : RootDualQ P :=
      (φ.comp (Submodule.mkQ U)).restrictScalars ℤ ∘ₗ ιQ
    have hf_ne : f ≠ 0 := fun h0 => hφ (by
      have := congrArg (fun g : RootDualQ P => g x₀) h0
      exact this)
    have hf_zero : ∀ β ∈ Ψ, f (P.rootSpanMem ℤ β) = 0 := fun β hβ => by
      have hmemN : P.rootSpanMem ℤ β ∈ N := Submodule.subset_span ⟨β, hβ, rfl⟩
      have hmemU : ιQ (P.rootSpanMem ℤ β) ∈ U := Submodule.subset_span ⟨P.rootSpanMem ℤ β, hmemN, rfl⟩
      change φ (Submodule.Quotient.mk (ιQ (P.rootSpanMem ℤ β))) = 0
      rw [(Submodule.Quotient.mk_eq_zero U).mpr hmemU, map_zero]
    obtain ⟨w, i, hlevi⟩ := exists_levi_of_ortho_dualQ b hΨ f hf_ne hf_zero
    exact ⟨w, i, Or.inl hlevi⟩

/-! ### Part 3: Explicit Bases and Quotients of Maximal Closed Subsystems `L_i` and `Ψ_i` -/

/-- The standard Levi closed subsystem `L_i = {γ | rootCoeff b γ i = 0}`. -/
def leviSubsystem (b : P.Base) (i : b.support) : Set ι :=
  {γ : ι | rootCoeff b γ i = 0}

lemma isClosedSubsystem_leviSubsystem (b : P.Base) (i : b.support) :
    IsClosedSubsystem P (leviSubsystem b i) where
  neg_mem := by
    intro u v hu hv
    have hv_eq : v = P.reflectionPerm u u := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hv])
    rw [hv_eq, leviSubsystem, Set.mem_setOf_eq, rootCoeff_neg]
    have hu0 : rootCoeff b u i = 0 := hu
    omega
  add_mem := by
    intro u v w hu hv hw
    rw [leviSubsystem, Set.mem_setOf_eq, rootCoeff_add b hw i]
    have hu0 : rootCoeff b u i = 0 := hu
    have hv0 : rootCoeff b v i = 0 := hv
    omega

lemma leviSubsystem_ne_univ (b : P.Base) (i : b.support) : leviSubsystem b i ≠ Set.univ := by
  classical
  intro h
  have hi : i.1 ∈ leviSubsystem b i := by rw [h]; trivial
  rw [leviSubsystem, Set.mem_setOf_eq, rootCoeff_of_mem_support] at hi
  simp at hi

/-- The canonical base of `restrictSubsystem P (leviSubsystem b i)` supported on `b.support \ {i}`. -/
noncomputable def leviBase (b : P.Base) (i : b.support) :
    (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).Base := by
  classical
  let L := leviSubsystem b i
  let hL := isClosedSubsystem_leviSubsystem b i
  let P_L := restrictSubsystem P L hL
  let s' : Finset L :=
    (Finset.univ.filter fun j : b.support => j ≠ i).attach.image fun j =>
      ⟨j.1.1, by
        have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
        change rootCoeff b j.1.1 i = 0
        rw [rootCoeff_of_mem_support]
        simp [Ne.symm hne]⟩
  have hs'_mem : ∀ u : L, u ∈ s' ↔ u.1 ∈ b.support ∧ u.1 ≠ i.1 := fun u => by
    simp only [s', Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter,
      Finset.mem_univ]
    constructor
    · rintro ⟨⟨j, hj_filt⟩, hj⟩
      have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
      have h1 : j.1 = u.1 := congrArg Subtype.val hj
      rw [← h1]
      exact ⟨j.2, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨hu, hne⟩
      exact ⟨⟨⟨u.1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h)⟩⟩,
        Subtype.ext rfl⟩
  letI := P_L.indexNeg
  exact {
    support := s'
    linearIndepOn_root := by
      have hinj : Function.Injective (fun x : s' => (⟨x.1.1, ((hs'_mem x.1).mp x.2).1⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) h))
      exact b.linearIndepOn_root.comp _ hinj
    linearIndepOn_coroot := by
      have hinj : Function.Injective (fun x : s' => (⟨x.1.1, ((hs'_mem x.1).mp x.2).1⟩ : b.support)) :=
        fun x y h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) h))
      exact b.linearIndepOn_coroot.comp _ hinj
    root_mem_or_neg_mem := fun α => by
      have hpos_cl : ∀ u : L, b.IsPos u.1 →
          P_L.root u ∈ AddSubmonoid.closure (P_L.root '' s') := by
        intro u hu
        change P.root u.1 ∈ _
        rw [root_eq_sum_rootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have h0 : rootCoeff b u.1 j = 0 := u.2
          rw [h0, zero_smul]; exact zero_mem _
        · have hnn : 0 ≤ rootCoeff b u.1 j := rootCoeff_nonneg_of_isPos b hu j
          have hjL : j.1 ∈ L := by
            change rootCoeff b j.1 i = 0
            rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
          have hmem : P.root j.1 ∈ P_L.root '' s' :=
            ⟨⟨j.1, hjL⟩, (hs'_mem _).mpr ⟨j.2, fun h => hji (Subtype.ext h)⟩, rfl⟩
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      letI := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_cl α hpos)
      · refine Or.inr ?_
        have hnegL : P.reflectionPerm α.1 α.1 ∈ L :=
          hL.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hmem := hpos_cl ⟨P.reflectionPerm α.1 α.1, hnegL⟩ hneg
        have hneg_eq : P_L.root ⟨P.reflectionPerm α.1 α.1, hnegL⟩ = -P_L.root α := by
          change P.root (P.reflectionPerm α.1 α.1) = -P.root α
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rwa [hneg_eq] at hmem
    coroot_mem_or_neg_mem := fun α => by
      have hpos_cl : ∀ u : L, b.IsPos u.1 →
          P_L.coroot u ∈ AddSubmonoid.closure (P_L.coroot '' s') := by
        intro u hu
        change P.coroot u.1 ∈ _
        rw [coroot_eq_sum_corootCoeff b u.1]
        refine AddSubmonoid.sum_mem _ fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have h0 : corootCoeff b u.1 j = 0 := by
            letI : Fintype ι := Fintype.ofFinite ι
            have hrel := rootForm_mul_corootCoeff b u.1 j
            have hu0 : rootCoeff b u.1 j = 0 := u.2
            rw [hu0, zero_mul] at hrel
            have hLpos : P.RootForm (P.root u.1) (P.root u.1) ≠ 0 := by
              obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
              have : P.RootForm (P.root u.1) (P.root u.1) = t := by
                simpa [RootPairing.posRootForm] using hteq.symm
              omega
            exact (mul_eq_zero.mp hrel).resolve_left hLpos
          rw [h0, zero_smul]; exact zero_mem _
        · have hnn : 0 ≤ corootCoeff b u.1 j := corootCoeff_nonneg_of_isPos b hu j
          have hjL : j.1 ∈ L := by
            change rootCoeff b j.1 i = 0
            rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
          have hmem : P.coroot j.1 ∈ P_L.coroot '' s' :=
            ⟨⟨j.1, hjL⟩, (hs'_mem _).mpr ⟨j.2, fun h => hji (Subtype.ext h)⟩, rfl⟩
          rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
          exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      letI := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact Or.inl (hpos_cl α hpos)
      · refine Or.inr ?_
        have hnegL : P.reflectionPerm α.1 α.1 ∈ L :=
          hL.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hmem := hpos_cl ⟨P.reflectionPerm α.1 α.1, hnegL⟩ hneg
        have hneg_eq : P_L.coroot ⟨P.reflectionPerm α.1 α.1, hnegL⟩ = -P_L.coroot α := by
          change P.coroot (P.reflectionPerm α.1 α.1) = -P.coroot α
          exact coroot_reflectionPerm_self P α.1
        rwa [hneg_eq] at hmem }

/-- `ℤΦ ⧸ ℤL_i` is torsion-free! -/
lemma no_torsion_levi_rootSpan (b : P.Base) (i : b.support) {p : ℕ} (hp : 0 < p)
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P (leviSubsystem b i)) :
    x ∈ subsystemRootSpan P (leviSubsystem b i) := by
  classical
  have hmem_iff : ∀ u : P.rootSpan ℤ,
      u.1 ∈ subsystemRootSpan P (leviSubsystem b i) ↔ b.toWeightBasisInt.repr u i = 0 := by
    intro u
    constructor
    · intro hu
      have h0 : ∀ v ∈ subsystemRootSpan P (leviSubsystem b i),
          ∀ hv : v ∈ P.rootSpan ℤ, b.toWeightBasisInt.repr ⟨v, hv⟩ i = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨γ, hγ, rfl⟩ hv'
          exact hγ
        · intro hv'; change b.toWeightBasisInt.repr 0 i = 0; simp
        · intro v₁ v₂ h1 h2 ih1 ih2 hv'
          have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
          have hv2 : v₂ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h2
          have : (⟨v₁ + v₂, hv'⟩ : P.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
          rw [this, map_add, Finsupp.add_apply, ih1 hv1, ih2 hv2, add_zero]
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, Finsupp.smul_apply, ih1 hv1, smul_zero]
      exact h0 u.1 hu u.2
    · intro h0
      have hsum := congrArg Subtype.val (b.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply] at hsum
      rw [← hsum]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j = i
      · subst hji; rw [h0, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [leviSubsystem, Set.mem_setOf_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
  have hp0 := (hmem_iff ⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩).mp hpx
  have h1 : (p : ℤ) * b.toWeightBasisInt.repr ⟨x, hx⟩ i = 0 := by
    have : (⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩ : P.rootSpan ℤ) = p • ⟨x, hx⟩ := rfl
    rw [this, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hp0
    exact hp0
  have hx0 : b.toWeightBasisInt.repr ⟨x, hx⟩ i = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hp))
  exact (hmem_iff ⟨x, hx⟩).mpr hx0

/-- `ℤΦ^∨ ⧸ ℤL_i^∨` is torsion-free! -/
lemma no_torsion_levi_corootSpan (b : P.Base) (i : b.support) {p : ℕ} (hp : 0 < p)
    {y : Y} (hy : y ∈ P.corootSpan ℤ) (hpy : p • y ∈ subsystemCorootSpan P (leviSubsystem b i)) :
    y ∈ subsystemCorootSpan P (leviSubsystem b i) := by
  classical
  have hcor0 : ∀ γ ∈ leviSubsystem b i, corootCoeff b γ i = 0 := fun γ hγ => by
    letI : Fintype ι := Fintype.ofFinite ι
    have hrel := rootForm_mul_corootCoeff b γ i
    have h0 : rootCoeff b γ i = 0 := hγ
    rw [h0, zero_mul] at hrel
    have hLpos : P.RootForm (P.root γ) (P.root γ) ≠ 0 := by
      obtain ⟨t, ht, hteq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
      have : P.RootForm (P.root γ) (P.root γ) = t := by
        simpa [RootPairing.posRootForm] using hteq.symm
      omega
    exact (mul_eq_zero.mp hrel).resolve_left hLpos
  let i' : b.flip.support := ⟨i.1, i.2⟩
  have hmem_iff : ∀ u : P.flip.rootSpan ℤ,
      u.1 ∈ subsystemCorootSpan P (leviSubsystem b i) ↔ b.flip.toWeightBasisInt.repr u i' = 0 := by
    intro u
    constructor
    · intro hu
      have h0 : ∀ v ∈ subsystemCorootSpan P (leviSubsystem b i),
          ∀ hv : v ∈ P.flip.rootSpan ℤ, b.flip.toWeightBasisInt.repr ⟨v, hv⟩ i' = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨γ, hγ, rfl⟩ hv'
          exact hcor0 γ hγ
        · intro hv'; change b.flip.toWeightBasisInt.repr 0 i' = 0; rw [map_zero]; rfl
        · intro v₁ v₂ h1 h2 ih1 ih2 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have hv2 : v₂ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h2
          have : (⟨v₁ + v₂, hv'⟩ : P.flip.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
          rw [this, map_add, Finsupp.add_apply, ih1 hv1, ih2 hv2, add_zero]
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, Finsupp.smul_apply, ih1 hv1, smul_zero]
      exact h0 u.1 hu u.2
    · intro h0
      have hsum := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      rw [← hsum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hj_coe : (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := by
        erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
      rw [hj_coe]
      by_cases hji : j = i'
      · subst hji; rw [h0, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        change rootCoeff b (⟨j.1, j.2⟩ : b.support).1 i = 0
        rw [rootCoeff_of_mem_support]
        have hne : (⟨j.1, j.2⟩ : b.support) ≠ i := fun h => hji (Subtype.ext (congrArg Subtype.val h))
        simp [Ne.symm hne]
  have hy' : y ∈ P.flip.rootSpan ℤ := hy
  have hp0 := (hmem_iff ⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩).mp hpy
  have h1 : (p : ℤ) * b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' = 0 := by
    have : (⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ : P.flip.rootSpan ℤ) = p • ⟨y, hy'⟩ := rfl
    rw [this, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hp0
    exact hp0
  have hy0 : b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (ne_of_gt hp))
  exact (hmem_iff ⟨y, hy'⟩).mpr hy0

/-- The maximal-rank Borel–de Siebenthal closed subsystem
`Ψ_i = {γ | rootCoeff b θ i ∣ rootCoeff b γ i}` (for irreducible `P`, `θ = highestRootOfComp b C₀`). -/
def extSubsystem (b : P.Base) (C₀ : Component b) (i : b.support) : Set ι :=
  {γ : ι | rootCoeff b (highestRootOfComp b C₀) i ∣ rootCoeff b γ i}

lemma isClosedSubsystem_extSubsystem (b : P.Base) (C₀ : Component b) (i : b.support) :
    IsClosedSubsystem P (extSubsystem b C₀ i) where
  neg_mem := by
    intro u v hu hv
    have hv_eq : v = P.reflectionPerm u u := P.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hv])
    rw [hv_eq, extSubsystem, Set.mem_setOf_eq, rootCoeff_neg]
    exact dvd_neg.mpr hu
  add_mem := by
    intro u v w hu hv hw
    rw [extSubsystem, Set.mem_setOf_eq, rootCoeff_add b hw i]
    exact dvd_add hu hv

lemma extSubsystem_ne_univ (b : P.Base) (C₀ : Component b) (i : b.support)
    (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i) :
    extSubsystem b C₀ i ≠ Set.univ := by
  classical
  intro h
  have hi : i.1 ∈ extSubsystem b C₀ i := by rw [h]; trivial
  rw [extSubsystem, Set.mem_setOf_eq, rootCoeff_of_mem_support] at hi
  simp only [↓reduceIte] at hi
  have h1 := Int.le_of_dvd zero_lt_one hi
  omega

/-- The canonical Borel–de Siebenthal base of `restrictSubsystem P (extSubsystem b C₀ i)` supported
on `(b.support \ {i}) ∪ {-θ}`. -/
noncomputable def extBase (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i) :
    (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).Base := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  let negθ := P.reflectionPerm θ θ
  let Ψ := extSubsystem b C₀ i
  let hΨ := isClosedSubsystem_extSubsystem b C₀ i
  let P_Ψ := restrictSubsystem P Ψ hΨ
  have hnegθ_mem : negθ ∈ Ψ := by
    change rootCoeff b θ i ∣ rootCoeff b (P.reflectionPerm θ θ) i
    rw [rootCoeff_neg]; exact dvd_neg.mpr dvd_rfl
  have hnegθ_not_supp : negθ ∉ b.support := fun hmem => by
    have hpos : 0 < b.height negθ := b.isPos_of_mem_support hmem
    have hneg_ht : b.height negθ = -b.height θ := b.height_reflectionPerm_self θ
    have hθ_pos : 0 < b.height θ := isPos_highestRootOfComp b C₀
    omega
  let s_simple : Finset Ψ :=
    (Finset.univ.filter fun j : b.support => j ≠ i).attach.image fun j =>
      ⟨j.1.1, by
        have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
        change rootCoeff b θ i ∣ rootCoeff b j.1.1 i
        rw [rootCoeff_of_mem_support]
        simp [Ne.symm hne]⟩
  let s : Finset Ψ := insert ⟨negθ, hnegθ_mem⟩ s_simple
  have hnegθ_not_simple : (⟨negθ, hnegθ_mem⟩ : Ψ) ∉ s_simple := by
    simp only [s_simple, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_filter, Finset.mem_univ]
    rintro ⟨⟨j, _⟩, hj⟩
    have : j.1 = negθ := congrArg Subtype.val hj
    exact hnegθ_not_supp (this ▸ j.2)
  have hs_mem : ∀ u : Ψ, u ∈ s ↔ u.1 = negθ ∨ (u.1 ∈ b.support ∧ u.1 ≠ i.1) := fun u => by
    simp only [s, s_simple, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_filter, Finset.mem_univ, Subtype.ext_iff]
    constructor
    · rintro (h | ⟨⟨j, hj_filt⟩, hj⟩)
      · exact Or.inl h
      · have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
        rw [← hj]; exact Or.inr ⟨j.2, fun h => hne (Subtype.ext h)⟩
    · rintro (h | ⟨hu, hne⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨⟨u.1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h)⟩⟩, rfl⟩
  have hci_pos : 0 < rootCoeff b θ i := by change 2 ≤ rootCoeff b θ i at hci; omega
  have hc_coroot_pos : 0 < corootCoeff b θ i := by
    have hrel := rootForm_mul_corootCoeff b θ i
    have hLθ : 0 < P.RootForm (P.root θ) (P.root θ) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq θ
      have : P.RootForm (P.root θ) (P.root θ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    have hLi : 0 < P.RootForm (P.root i.1) (P.root i.1) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq i.1
      have : P.RootForm (P.root i.1) (P.root i.1) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    nlinarith
  -- Key length divisibility: for any root `γ : ι`, `∃ k : ℕ, 0 < k ∧ L θ = k * L γ`!
  have hL_dvd : ∀ γ : ι, ∃ k : ℕ, 0 < k ∧
      P.RootForm (P.root θ) (P.root θ) = (k : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
    intro γ
    let t := compDynkinType b C₀
    let e := compEquiv b C₀
    have hγC : γ ∈ compRoots b C₀ := Subsingleton.elim _ _
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b hγC
    let m : Fin t.rank := e.symm j
    have hm_eq : P.RootForm (P.root γ) (P.root γ) = P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by
      simpa [m] using hj
    have hcoeff_r := (highestRootOfComp_coeffs_eq b C₀).2 m
    have hcoeff_c := (highestRootOfComp_coeffs_eq b C₀).1 m
    have hrel := rootForm_mul_corootCoeff b θ (e m).1
    have hdm := SimpleDynkinType.dualSymmetrizer_mul_highestCorootCoeff (compDynkinType_isCanonical b C₀) m
    have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
      have h1 : 0 < rootCoeff b θ (e m).1 :=
        rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
          (pairing_highestRootOfComp_nonneg b C₀) (e m)
      have h2 : (t.highestRootCoeff m : ℤ) = rootCoeff b θ (e m).1 := hcoeff_r.symm
      have h3 : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hd : (0 : ℤ) < (t.dualSymmetrizer m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetrizer_pos t m)
      nlinarith
    refine ⟨t.dualSymmetrizer m, SimpleDynkinType.dualSymmetrizer_pos t m, ?_⟩
    rw [hm_eq]
    rw [hcoeff_r, hcoeff_c] at hrel
    have hdmZ : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
      exact_mod_cast hdm
    have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
        ((t.dualSymmetrizer m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
          (t.highestCorootCoeff m : ℤ) := by
      calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
          = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel
        _ = ((t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
              P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by rw [← hdmZ]
        _ = _ := by ring
    exact mul_right_cancel₀ (ne_of_gt hcm_pos) hmul
  letI := P_Ψ.indexNeg
  exact {
    support := s
    linearIndepOn_root := by
      change LinearIndependent ℤ (fun u : s => P.root u.1.1)
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_eq : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.root negθ +
          ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.root u.1.1 = 0 := by
        rw [← hg]
        let u0 : s := ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        simp only [u0, ↓reduceIte, zero_smul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u.1.1 ≠ negθ := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Subtype.ext h))
        simp [hne]
      -- Take `i`-th coordinate in `b.toWeightBasisInt`:
      have hcoord_i : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ * (-rootCoeff b θ i) = 0 := by
        have hmem_span : (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.root negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.root u.1.1) = 0 := hsum_eq
        have hrepr : b.toWeightBasisInt.repr (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.rootSpanMem ℤ negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1) i = 0 := by
          have h0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.rootSpanMem ℤ negθ +
              ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1 = 0 :=
            Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]; exact hmem_span)
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [map_add, map_zsmul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          finsupp_sum_apply] at hrepr
        have hrest0 : ∑ u : s,
            b.toWeightBasisInt.repr ((if u.1.1 = negθ then (0 : ℤ) else g u) • P.rootSpanMem ℤ u.1.1) i = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hu : u.1.1 = negθ
          · simp [hu]
          · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
            change (if u.1.1 = negθ then 0 else g u) * rootCoeff b u.1.1 i = 0
            have hu_eq : rootCoeff b u.1.1 i = rootCoeff b (⟨u.1.1, hmem'.1⟩ : b.support).1 i := rfl
            rw [hu_eq, rootCoeff_of_mem_support]
            have hne' : i ≠ ⟨u.1.1, hmem'.1⟩ := fun h => hmem'.2 (congrArg Subtype.val h.symm)
            simp [hne']
        rw [hrest0, add_zero] at hrepr
        change g _ * rootCoeff b (P.reflectionPerm θ θ) i = 0 at hrepr
        rwa [rootCoeff_neg] at hrepr
      have hg0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ = 0 :=
        (mul_eq_zero.mp hcoord_i).resolve_right (by omega)
      rw [hg0, zero_smul, zero_add] at hsum_eq
      -- Now all remaining `u ∈ s` are distinct elements of `b.support`, so `g u = 0` by `b.linearIndepOn_root`!
      intro u
      by_cases hu : u.1.1 = negθ
      · have : u = ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ := Subtype.ext (Subtype.ext hu)
        rw [this]; exact hg0
      · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
        let f : b.support → ℤ := fun j =>
          if hj : ∃ v : s, v.1.1 = j.1 then
            (if j.1 = negθ then 0 else g hj.choose)
          else 0
        have hf_sum : ∑ j : b.support, f j • P.root j.1 = 0 := by
          rw [← hsum_eq]
          symm
          refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.1.1, ?_⟩) ?_ ?_ ?_ ?_
          · -- Only nonzero terms have `v.1.1 ≠ negθ`, hence `v.1.1 ∈ b.support`!
            by_contra hnot
            -- wait: we are in the function definition, let's use `Finset.sum_subset` instead!
            exact False.elim (by
              rename_i hv_ne
              have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
              exact hnot (((hs_mem v.1).mp v.2).resolve_left hv_neq).1)
          · intro _ _ _; exact Finset.mem_univ _
          · intro v₁ _ _ v₂ _ _ heq
            exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) heq))
          · intro j _ hjf
            have hex : ∃ v : s, v.1.1 = j.1 := by
              by_contra h; exact hjf (by simp only [f, dif_neg h, zero_smul])
            refine ⟨hex.choose, Finset.mem_univ _, ?_, Subtype.ext hex.choose_spec⟩
            intro h0
            apply hjf
            simp only [f, hex, ↓reduceDIte]
            have hspec := hex.choose_spec
            rwa [hspec] at h0
          · intro v _ hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            have hex : ∃ w : s, w.1.1 = v.1.1 := ⟨v, rfl⟩
            have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
            simp [f, hex, hch, hv_neq]
        have hf0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root f hf_sum ⟨u.1.1, hmem'.1⟩
        have hex : ∃ v : s, v.1.1 = u.1.1 := ⟨u, rfl⟩
        have hch : hex.choose = u := Subtype.ext (Subtype.ext hex.choose_spec)
        simpa [f, hex, hch, hu] using hf0
    linearIndepOn_coroot := by
      change LinearIndependent ℤ (fun u : s => P.coroot u.1.1)
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_eq : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.coroot negθ +
          ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.coroot u.1.1 = 0 := by
        rw [← hg]
        let u0 : s := ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
        simp only [u0, ↓reduceIte, zero_smul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u.1.1 ≠ negθ := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Subtype.ext h))
        simp [hne]
      have hcoord_i : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ * (-corootCoeff b θ i) = 0 := by
        let i' : b.flip.support := ⟨i.1, i.2⟩
        have hrepr : b.flip.toWeightBasisInt.repr (g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.flip.rootSpanMem ℤ negθ +
            ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1) i' = 0 := by
          have h0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ • P.flip.rootSpanMem ℤ negθ +
              ∑ u : s, (if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1 = 0 :=
            Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]; exact hsum_eq)
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [map_add, map_zsmul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          finsupp_sum_apply] at hrepr
        have hrest0 : ∑ u : s,
            b.flip.toWeightBasisInt.repr ((if u.1.1 = negθ then (0 : ℤ) else g u) • P.flip.rootSpanMem ℤ u.1.1) i' = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hu : u.1.1 = negθ
          · simp [hu]
          · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
            change (if u.1.1 = negθ then 0 else g u) * corootCoeff b u.1.1 i = 0
            have hu_eq : corootCoeff b u.1.1 i = rootCoeff b.flip (⟨u.1.1, hmem'.1⟩ : b.flip.support).1 i' := rfl
            rw [hu_eq, rootCoeff_of_mem_support]
            have hne' : i' ≠ ⟨u.1.1, hmem'.1⟩ := fun h => hmem'.2 (congrArg Subtype.val h.symm)
            simp [hne']
        rw [hrest0, add_zero] at hrepr
        change g _ * rootCoeff b.flip (P.flip.reflectionPerm θ θ) i' = 0 at hrepr
        rwa [rootCoeff_neg] at hrepr
      have hg0 : g ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ = 0 :=
        (mul_eq_zero.mp hcoord_i).resolve_right (by omega)
      rw [hg0, zero_smul, zero_add] at hsum_eq
      intro u
      by_cases hu : u.1.1 = negθ
      · have : u = ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self ..⟩ := Subtype.ext (Subtype.ext hu)
        rw [this]; exact hg0
      · have hmem' := ((hs_mem u.1).mp u.2).resolve_left hu
        let f : b.support → ℤ := fun j =>
          if hj : ∃ v : s, v.1.1 = j.1 then
            (if j.1 = negθ then 0 else g hj.choose)
          else 0
        have hf_sum : ∑ j : b.support, f j • P.coroot j.1 = 0 := by
          rw [← hsum_eq]
          symm
          refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.1.1, ?_⟩) ?_ ?_ ?_ ?_
          · by_contra hnot
            rename_i hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            exact hnot (((hs_mem v.1).mp v.2).resolve_left hv_neq).1
          · intro _ _ _; exact Finset.mem_univ _
          · intro v₁ _ _ v₂ _ _ heq
            exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.support → ι) heq))
          · intro j _ hjf
            have hex : ∃ v : s, v.1.1 = j.1 := by
              by_contra h; exact hjf (by simp only [f, dif_neg h, zero_smul])
            refine ⟨hex.choose, Finset.mem_univ _, ?_, Subtype.ext hex.choose_spec⟩
            intro h0
            apply hjf
            simp only [f, hex, ↓reduceDIte]
            have hspec := hex.choose_spec
            rwa [hspec] at h0
          · intro v _ hv_ne
            have hv_neq : v.1.1 ≠ negθ := fun h => hv_ne (by simp [h])
            have hex : ∃ w : s, w.1.1 = v.1.1 := ⟨v, rfl⟩
            have hch : hex.choose = v := Subtype.ext (Subtype.ext hex.choose_spec)
            simp [f, hex, hch, hv_neq]
        have hf0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot f hf_sum ⟨u.1.1, hmem'.1⟩
        have hex : ∃ v : s, v.1.1 = u.1.1 := ⟨u, rfl⟩
        have hch : hex.choose = u := Subtype.ext (Subtype.ext hex.choose_spec)
        simpa [f, hex, hch, hu] using hf0
    root_mem_or_neg_mem := fun α => by
      -- For `u ∈ Ψ` with `b.IsPos u`, `rootCoeff b u i ∈ {0, rootCoeff b θ i}`!
      have hpos_case : ∀ u : Ψ, b.IsPos u.1 →
          P_Ψ.root u ∈ AddSubmonoid.closure (P_Ψ.root '' s) ∨
          -P_Ψ.root u ∈ AddSubmonoid.closure (P_Ψ.root '' s) := by
        intro u hu_pos
        have hnn_i : 0 ≤ rootCoeff b u.1 i := rootCoeff_nonneg_of_isPos b hu_pos i
        have hle_i : rootCoeff b u.1 i ≤ rootCoeff b θ i :=
          rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _) i
        have hdvd_i : rootCoeff b θ i ∣ rootCoeff b u.1 i := u.2
        have hcases : rootCoeff b u.1 i = 0 ∨ rootCoeff b u.1 i = rootCoeff b θ i := by
          obtain ⟨m, hm⟩ := hdvd_i
          have hm0 : 0 ≤ m := by nlinarith
          have hm1 : m ≤ 1 := by nlinarith
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        rcases hcases with h0 | heq_c
        · left
          change P.root u.1 ∈ _
          rw [root_eq_sum_rootCoeff b u.1]
          refine AddSubmonoid.sum_mem _ fun j _ => ?_
          by_cases hji : j = i
          · subst hji; rw [h0, zero_smul]; exact zero_mem _
          · have hnn := rootCoeff_nonneg_of_isPos b hu_pos j
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.root j.1 ∈ P_Ψ.root '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · right
          -- `-P.root u.1 = P.root negθ + ∑_{j ≠ i} (rootCoeff b θ j - rootCoeff b u.1 j) • P.root j`!
          have hneg_eq : -P.root u.1 = P.root negθ +
              ∑ j : b.support, (rootCoeff b θ j - rootCoeff b u.1 j) • P.root j.1 := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
              root_eq_sum_rootCoeff b θ, root_eq_sum_rootCoeff b u.1]
            simp only [sub_smul, Finset.sum_sub_distrib]
            abel
          change -P.root u.1 ∈ _
          rw [hneg_eq]
          refine AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure
            ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self .., rfl⟩) (AddSubmonoid.sum_mem _ fun j _ => ?_)
          by_cases hji : j = i
          · subst hji; rw [heq_c, sub_self, zero_smul]; exact zero_mem _
          · have hnn : 0 ≤ rootCoeff b θ j - rootCoeff b u.1 j := by
              have hle : rootCoeff b u.1 j ≤ rootCoeff b θ j :=
                rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u.1 ∈ compRoots b C₀) j
              omega
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.root j.1 ∈ P_Ψ.root '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      letI := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact hpos_case α hpos
      · have hnegΨ : P.reflectionPerm α.1 α.1 ∈ Ψ :=
          hΨ.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hneg_eq : P_Ψ.root ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ = -P_Ψ.root α := by
          change P.root (P.reflectionPerm α.1 α.1) = -P.root α
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        rcases hpos_case ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ hneg with h1 | h2
        · exact Or.inr (by rwa [hneg_eq] at h1)
        · exact Or.inl (by rwa [hneg_eq, neg_neg] at h2)
    coroot_mem_or_neg_mem := fun α => by
      have hpos_case : ∀ u : Ψ, b.IsPos u.1 →
          P_Ψ.coroot u ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) ∨
          -P_Ψ.coroot u ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) := by
        intro u hu_pos
        have hnn_i : 0 ≤ rootCoeff b u.1 i := rootCoeff_nonneg_of_isPos b hu_pos i
        have hle_i : rootCoeff b u.1 i ≤ rootCoeff b θ i :=
          rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _) i
        have hdvd_i : rootCoeff b θ i ∣ rootCoeff b u.1 i := u.2
        have hcases : rootCoeff b u.1 i = 0 ∨ rootCoeff b u.1 i = rootCoeff b θ i := by
          obtain ⟨m, hm⟩ := hdvd_i
          have hm0 : 0 ≤ m := by nlinarith
          have hm1 : m ≤ 1 := by nlinarith
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        rcases hcases with h0 | heq_c
        · left
          change P.coroot u.1 ∈ _
          rw [coroot_eq_sum_corootCoeff b u.1]
          refine AddSubmonoid.sum_mem _ fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            have hc0 : corootCoeff b u.1 j = 0 := by
              have hrel := rootForm_mul_corootCoeff b u.1 j
              rw [h0, zero_mul] at hrel
              have hLpos : P.RootForm (P.root u.1) (P.root u.1) ≠ 0 := by
                obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
                have : P.RootForm (P.root u.1) (P.root u.1) = r := by
                  simpa [RootPairing.posRootForm] using hreq.symm
                omega
              exact (mul_eq_zero.mp hrel).resolve_left hLpos
            rw [hc0, zero_smul]; exact zero_mem _
          · have hnn := corootCoeff_nonneg_of_isPos b hu_pos j
            have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.coroot j.1 ∈ P_Ψ.coroot '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg hnn, natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
        · right
          -- Use `L θ = k * L u` (`k ≥ 1`) so `-P.coroot u = k • P.coroot negθ + ∑_{j ≠ i} (k * c_j^∨ - corootCoeff u j) • P.coroot j`!
          obtain ⟨k, hk_pos, hk_eq⟩ := hL_dvd u.1
          have hLu_pos : 0 < P.RootForm (P.root u.1) (P.root u.1) := by
            obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq u.1
            have : P.RootForm (P.root u.1) (P.root u.1) = r := by
              simpa [RootPairing.posRootForm] using hreq.symm
            omega
          have hdiff_nn : ∀ j : b.support, 0 ≤ (k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j := by
            intro j
            have hrel_θ := rootForm_mul_corootCoeff b θ j
            have hrel_u := rootForm_mul_corootCoeff b u.1 j
            have hLj_pos : 0 < P.RootForm (P.root j.1) (P.root j.1) := by
              obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq j.1
              have : P.RootForm (P.root j.1) (P.root j.1) = r := by
                simpa [RootPairing.posRootForm] using hreq.symm
              omega
            have hle : rootCoeff b u.1 j ≤ rootCoeff b θ j :=
              rootCoeff_le_highestRootOfComp b (Subsingleton.elim _ _ : u.1 ∈ compRoots b C₀) j
            have hmul : P.RootForm (P.root u.1) (P.root u.1) *
                ((k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j) =
                (rootCoeff b θ j - rootCoeff b u.1 j) * P.RootForm (P.root j.1) (P.root j.1) := by
              rw [hk_eq] at hrel_θ
              linear_combination hrel_θ - hrel_u
            have hrhs : 0 ≤ (rootCoeff b θ j - rootCoeff b u.1 j) * P.RootForm (P.root j.1) (P.root j.1) :=
              mul_nonneg (by omega) (le_of_lt hLj_pos)
            nlinarith
          have hdiff_i0 : (k : ℤ) * corootCoeff b θ i - corootCoeff b u.1 i = 0 := by
            have hrel_θ := rootForm_mul_corootCoeff b θ i
            have hrel_u := rootForm_mul_corootCoeff b u.1 i
            have hmul : P.RootForm (P.root u.1) (P.root u.1) *
                ((k : ℤ) * corootCoeff b θ i - corootCoeff b u.1 i) = 0 := by
              rw [hk_eq] at hrel_θ
              rw [heq_c] at hrel_u
              linear_combination hrel_θ - hrel_u
            exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hLu_pos)
          have hneg_eq : -P.coroot u.1 = (k : ℕ) • P.coroot negθ +
              ∑ j : b.support, ((k : ℤ) * corootCoeff b θ j - corootCoeff b u.1 j) • P.coroot j.1 := by
            rw [coroot_reflectionPerm_self,
              coroot_eq_sum_corootCoeff b θ, coroot_eq_sum_corootCoeff b u.1]
            simp only [sub_smul, Finset.sum_sub_distrib, smul_neg, ← natCast_zsmul, Finset.smul_sum,
              mul_smul]
            abel
          change -P.coroot u.1 ∈ _
          rw [hneg_eq]
          have hnegθ_cl : P.coroot negθ ∈ AddSubmonoid.closure (P_Ψ.coroot '' s) :=
            AddSubmonoid.subset_closure ⟨⟨negθ, hnegθ_mem⟩, Finset.mem_insert_self .., rfl⟩
          refine AddSubmonoid.add_mem _ (nsmul_mem hnegθ_cl k)
            (AddSubmonoid.sum_mem _ fun j _ => ?_)
          by_cases hji : j = i
          · subst hji; rw [hdiff_i0, zero_smul]; exact zero_mem _
          · have hjΨ : j.1 ∈ Ψ := by
              change rootCoeff b θ i ∣ rootCoeff b j.1 i
              rw [rootCoeff_of_mem_support]; simp [Ne.symm hji]
            have hmem : P.coroot j.1 ∈ P_Ψ.coroot '' s :=
              ⟨⟨j.1, hjΨ⟩, (hs_mem _).mpr (Or.inr ⟨j.2, fun h => hji (Subtype.ext h)⟩), rfl⟩
            rw [← Int.toNat_of_nonneg (hdiff_nn j), natCast_zsmul]
            exact nsmul_mem (AddSubmonoid.subset_closure hmem) _
      letI := P.indexNeg
      rcases RootPairing.Base.IsPos.or_neg b α.1 with hpos | hneg
      · exact hpos_case α hpos
      · have hnegΨ : P.reflectionPerm α.1 α.1 ∈ Ψ :=
          hΨ.neg_mem α.2 (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])
        have hneg_eq : P_Ψ.coroot ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ = -P_Ψ.coroot α := by
          change P.coroot (P.reflectionPerm α.1 α.1) = -P.coroot α
          exact coroot_reflectionPerm_self P α.1
        rcases hpos_case ⟨P.reflectionPerm α.1 α.1, hnegΨ⟩ hneg with h1 | h2
        · exact Or.inr (by rwa [hneg_eq] at h1)
        · exact Or.inl (by rwa [hneg_eq, neg_neg] at h2) }

/-- Exact membership criterion for `subsystemRootSpan P (extSubsystem b C₀ i)`:
`x ∈ ℤΨ_i ↔ c_i ∣ repr_i(x)`. -/
lemma mem_extSubsystem_rootSpan_iff (b : P.Base) (C₀ : Component b) (i : b.support)
    (u : P.rootSpan ℤ) :
    u.1 ∈ subsystemRootSpan P (extSubsystem b C₀ i) ↔
      rootCoeff b (highestRootOfComp b C₀) i ∣ b.toWeightBasisInt.repr u i := by
  classical
  let θ := highestRootOfComp b C₀
  let c := rootCoeff b θ i
  constructor
  · intro hu
    have hdiv : ∀ v ∈ subsystemRootSpan P (extSubsystem b C₀ i),
        ∀ hv : v ∈ P.rootSpan ℤ, c ∣ b.toWeightBasisInt.repr ⟨v, hv⟩ i := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨γ, hγ, rfl⟩ hv'; exact hγ
      · intro hv'; change c ∣ b.toWeightBasisInt.repr 0 i; simp
      · intro v₁ v₂ h1 h2 ih1 ih2 hv'
        have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
        have hv2 : v₂ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h2
        have : (⟨v₁ + v₂, hv'⟩ : P.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
        rw [this, map_add, Finsupp.add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
      · intro r v₁ h1 ih1 hv'
        have hv1 : v₁ ∈ P.rootSpan ℤ := subsystemRootSpan_le_rootSpan P _ h1
        have : (⟨r • v₁, hv'⟩ : P.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
    exact hdiv u.1 hu u.2
  · rintro ⟨m, hm⟩
    have hθ_mem : P.root θ ∈ subsystemRootSpan P (extSubsystem b C₀ i) :=
      Submodule.subset_span ⟨θ, dvd_rfl, rfl⟩
    have hdiff : u.1 - m • P.root θ ∈ subsystemRootSpan P (extSubsystem b C₀ i) := by
      have hsum := congrArg Subtype.val (b.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply] at hsum
      rw [← hsum, root_eq_sum_rootCoeff b θ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← mul_smul, ← sub_smul]
      by_cases hji : j = i
      · subst hji; rw [hm, mul_comm, sub_self, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [extSubsystem, Set.mem_setOf_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
    have heq : u.1 = (u.1 - m • P.root θ) + m • P.root θ := by abel
    rw [heq]
    exact Submodule.add_mem _ hdiff (Submodule.smul_mem _ m hθ_mem)

/-- Exact membership criterion for `subsystemCorootSpan P (extSubsystem b C₀ i)`:
`y ∈ ℤΨ_i^∨ ↔ c_i^∨ ∣ repr_i^∨(y)`. -/
lemma mem_extSubsystem_corootSpan_iff (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) (u : P.corootSpan ℤ) :
    u.1 ∈ subsystemCorootSpan P (extSubsystem b C₀ i) ↔
      corootCoeff b (highestRootOfComp b C₀) i ∣ b.flip.toWeightBasisInt.repr u i := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let θ := highestRootOfComp b C₀
  let c' := corootCoeff b θ i
  -- Key: for any `γ ∈ extSubsystem b C₀ i`, `c' ∣ corootCoeff b γ i`!
  have hdvd_coroot : ∀ γ ∈ extSubsystem b C₀ i, c' ∣ corootCoeff b γ i := by
    intro γ hγ
    -- `L_θ = k * L_γ` for a positive integer `k`!
    let t := compDynkinType b C₀
    let e := compEquiv b C₀
    obtain ⟨j, hj⟩ := exists_mem_compSupport_rootForm_eq b (Subsingleton.elim _ _ : γ ∈ compRoots b C₀)
    let m : Fin t.rank := e.symm j
    have hm_eq : P.RootForm (P.root γ) (P.root γ) = P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by
      simpa [m] using hj
    have hcoeff_r := (highestRootOfComp_coeffs_eq b C₀).2 m
    have hcoeff_c := (highestRootOfComp_coeffs_eq b C₀).1 m
    have hrel_m := rootForm_mul_corootCoeff b θ (e m).1
    have hdm := SimpleDynkinType.dualSymmetrizer_mul_highestCorootCoeff (compDynkinType_isCanonical b C₀) m
    have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
      have h1 : 0 < rootCoeff b θ (e m).1 :=
        rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C₀) (isPos_highestRootOfComp b C₀)
          (pairing_highestRootOfComp_nonneg b C₀) (e m)
      have h3 : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hd : (0 : ℤ) < (t.dualSymmetrizer m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetrizer_pos t m)
      nlinarith
    have hLθ_eq : P.RootForm (P.root θ) (P.root θ) =
        (t.dualSymmetrizer m : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
      rw [hm_eq]; rw [hcoeff_r, hcoeff_c] at hrel_m
      have hdmZ : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
        exact_mod_cast hdm
      have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
          ((t.dualSymmetrizer m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
            (t.highestCorootCoeff m : ℤ) := by
        calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
            = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel_m
          _ = ((t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
                P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := by rw [← hdmZ]
          _ = _ := by ring
      exact mul_right_cancel₀ (ne_of_gt hcm_pos) hmul
    obtain ⟨q, hq⟩ := hγ
    have hq' : rootCoeff b γ i = rootCoeff b θ i * q := hq
    have hrel_θi := rootForm_mul_corootCoeff b θ i
    have hrel_γi := rootForm_mul_corootCoeff b γ i
    have hLγ_pos : 0 < P.RootForm (P.root γ) (P.root γ) := by
      obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
      have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
      omega
    refine ⟨q * (t.dualSymmetrizer m : ℤ), ?_⟩
    have hmul : P.RootForm (P.root γ) (P.root γ) * corootCoeff b γ i =
        P.RootForm (P.root γ) (P.root γ) * (c' * (q * (t.dualSymmetrizer m : ℤ))) := by
      dsimp only [c']
      rw [hLθ_eq] at hrel_θi
      rw [hrel_γi, hq']
      linear_combination -q * hrel_θi
    exact mul_left_cancel₀ (ne_of_gt hLγ_pos) hmul
  let i' : b.flip.support := ⟨i.1, i.2⟩
  constructor
  · intro hu
    have hdiv : ∀ v ∈ subsystemCorootSpan P (extSubsystem b C₀ i),
        ∀ hv : v ∈ P.flip.rootSpan ℤ, c' ∣ b.flip.toWeightBasisInt.repr ⟨v, hv⟩ i' := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨γ, hγ, rfl⟩ hv'; exact hdvd_coroot γ hγ
      · intro hv'
        have hz : b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) i' = 0 := by rw [map_zero]; rfl
        change c' ∣ b.flip.toWeightBasisInt.repr (0 : P.flip.rootSpan ℤ) i'
        rw [hz]; exact dvd_zero _
      · intro v₁ v₂ h1 h2 ih1 ih2 hv'
        have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
        have hv2 : v₂ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h2
        have : (⟨v₁ + v₂, hv'⟩ : P.flip.rootSpan ℤ) = ⟨v₁, hv1⟩ + ⟨v₂, hv2⟩ := rfl
        rw [this, map_add, Finsupp.add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
      · intro r v₁ h1 ih1 hv'
        have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
        have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
    exact hdiv u.1 hu u.2
  · rintro ⟨m, hm⟩
    have hθ_mem : P.coroot θ ∈ subsystemCorootSpan P (extSubsystem b C₀ i) :=
      Submodule.subset_span ⟨θ, dvd_rfl, rfl⟩
    have hdiff : u.1 - m • P.coroot θ ∈ subsystemCorootSpan P (extSubsystem b C₀ i) := by
      have hsum := congrArg Subtype.val (b.flip.toWeightBasisInt.sum_repr u)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      have hcoe : ∀ j : b.support, (b.flip.toWeightBasisInt j).1 = P.coroot j.1 := fun j => by
        erw [RootPairing.Base.coe_toWeightBasisInt_apply]; rfl
      have hsum' : ∑ j : b.support, b.flip.toWeightBasisInt.repr u j • P.coroot j.1 = u.1 := by
        convert hsum using 1
        refine Finset.sum_congr rfl fun j _ => by rw [hcoe j]
      rw [← hsum', coroot_eq_sum_corootCoeff b θ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← mul_smul, ← sub_smul]
      by_cases hji : j = i
      · subst hji; rw [hm, mul_comm, sub_self, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
        rw [extSubsystem, Set.mem_setOf_eq, rootCoeff_of_mem_support]; simp [Ne.symm hji]
    have heq : u.1 = (u.1 - m • P.coroot θ) + m • P.coroot θ := by abel
    rw [heq]
    exact Submodule.add_mem _ hdiff (Submodule.smul_mem _ m hθ_mem)

/-- If prime `p ∤ c_i`, then `ℤΦ ⧸ ℤΨ_i` has no `p`-torsion. -/
lemma no_p_torsion_ext_rootSpan (b : P.Base) (C₀ : Component b) (i : b.support)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ ((p : ℤ) ∣ rootCoeff b (highestRootOfComp b C₀) i))
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P (extSubsystem b C₀ i)) :
    x ∈ subsystemRootSpan P (extSubsystem b C₀ i) := by
  rw [mem_extSubsystem_rootSpan_iff b C₀ i ⟨x, hx⟩]
  have hp_dvd : rootCoeff b (highestRootOfComp b C₀) i ∣
      (p : ℤ) * b.toWeightBasisInt.repr ⟨x, hx⟩ i := by
    have h1 := (mem_extSubsystem_rootSpan_iff b C₀ i ⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩).mp hpx
    have heq : (⟨p • x, (P.rootSpan ℤ).nsmul_mem hx p⟩ : P.rootSpan ℤ) = p • ⟨x, hx⟩ := rfl
    rw [heq, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
    exact h1
  have hcop : IsCoprime (rootCoeff b (highestRootOfComp b C₀) i) (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_left hp_dvd

/-- If prime `p ∤ c_i^∨`, then `ℤΦ^∨ ⧸ ℤΨ_i^∨` has no `p`-torsion. -/
lemma no_p_torsion_ext_corootSpan (b : P.Base) [Subsingleton (Component b)] (C₀ : Component b)
    (i : b.support) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ corootCoeff b (highestRootOfComp b C₀) i))
    {y : Y} (hy : y ∈ P.corootSpan ℤ) (hpy : p • y ∈ subsystemCorootSpan P (extSubsystem b C₀ i)) :
    y ∈ subsystemCorootSpan P (extSubsystem b C₀ i) := by
  let i' : b.flip.support := ⟨i.1, i.2⟩
  have hy' : y ∈ P.flip.rootSpan ℤ := hy
  rw [mem_extSubsystem_corootSpan_iff b C₀ i ⟨y, hy⟩]
  have hp_dvd : corootCoeff b (highestRootOfComp b C₀) i ∣
      (p : ℤ) * b.flip.toWeightBasisInt.repr ⟨y, hy'⟩ i' := by
    have h1 : corootCoeff b (highestRootOfComp b C₀) i ∣
        b.flip.toWeightBasisInt.repr ⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ i' :=
      (mem_extSubsystem_corootSpan_iff b C₀ i ⟨p • y, (P.corootSpan ℤ).nsmul_mem hy p⟩).mp hpy
    have heq : (⟨p • y, (P.flip.rootSpan ℤ).nsmul_mem hy' p⟩ : P.flip.rootSpan ℤ) = p • ⟨y, hy'⟩ := rfl
    rw [heq, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
    exact h1
  have hcop : IsCoprime (corootCoeff b (highestRootOfComp b C₀) i) (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_left hp_dvd

end BorelDeSiebenthal

/-! ### Part 4: Extended Cartan Matrix and Heredity of Bad & Torsion Primes -/

section ExtendedDynkinHeredity

/-- The extended Cartan matrix `C̃_t` of a simple Dynkin type `t`, indexed by `Option (Fin t.rank)`
where `none` corresponds to `-θ` (the negative of the highest root) and `some i` to the simple
root `α_i`. -/
def SimpleDynkinType.extCartanMatrix (t : SimpleDynkinType) :
    Matrix (Option (Fin t.rank)) (Option (Fin t.rank)) ℤ :=
  Matrix.of fun u v =>
    match u, v with
    | none, none => 2
    | none, some j =>
        -(t.dualSymmetrizer j : ℤ) * (t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) j
    | some i, none =>
        -(t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) i
    | some i, some j => t.cartanMatrix i j

/-- Graph degree of a vertex `v` in a generalized Cartan matrix `M`: number of `u ≠ v` with
`M v u ≠ 0`. -/
def cartanDeg {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (v : κ) : ℕ :=
  (Finset.univ.filter fun u : κ => u ≠ v ∧ M v u ≠ 0).card

/-- Principal submatrices never increase vertex degrees. -/
lemma cartanDeg_submatrix_le {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (M : Matrix κ₂ κ₂ ℤ) {f : κ₁ → κ₂} (hf : Function.Injective f)
    (v : κ₁) : cartanDeg (M.submatrix f f) v ≤ cartanDeg M (f v) := by
  simp only [cartanDeg]
  have hsub : (Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M (f v) (f u) ≠ 0).image f ⊆
      Finset.univ.filter fun u' : κ₂ => u' ≠ f v ∧ M (f v) u' ≠ 0 := by
    intro u' hu'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
    obtain ⟨u, ⟨huv, hne⟩, rfl⟩ := hu'
    exact ⟨hf.ne huv, hne⟩
  calc (Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M.submatrix f f v u ≠ 0).card
      = ((Finset.univ.filter fun u : κ₁ => u ≠ v ∧ M (f v) (f u) ≠ 0).image f).card :=
        (Finset.card_image_of_injective _ hf).symm
    _ ≤ (Finset.univ.filter fun u' : κ₂ => u' ≠ f v ∧ M (f v) u' ≠ 0).card :=
        Finset.card_le_card hsub

/-- Upper bound on `cartanDeg` by listing all possible neighbors. -/
private lemma cartanDeg_le_card_of_subset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) (v : κ) (S : Finset κ)
    (h : ∀ u : κ, u ≠ v → M v u ≠ 0 → u ∈ S) : cartanDeg M v ≤ S.card := by
  refine Finset.card_le_card fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact h u hu.1 hu.2

/-- Explicit `C *ᵥ c^∨` for `A n` (`n ≥ 2`). -/
private lemma mulVec_highestCoroot_A {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) i =
      if i.val = 0 ∨ i.val = n - 1 then 1 else 0 := by
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, mul_one]
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.A, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne]
    simp [CartanMatrix.A, hi0, hne]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_pair hne]
      have h1 : n - 2 + 1 = i.val := by omega
      simp [CartanMatrix.A, hin1, hne, h1]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      simp [CartanMatrix.A, hi0, hin1, hne1, hne2, ha1]

/-- Explicit `C *ᵥ c^∨` for `B n` (`n ≥ 3`). -/
private lemma mulVec_highestCoroot_B {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) i =
      if i.val = 1 then 1 else 0 := by
  have hi := i.isLt
  let c : Fin n → ℤ := fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)
  have hc_val : ∀ k : Fin n, c k = if k.val = 0 ∨ k.val = n - 1 then 1 else 2 := fun k => by
    dsimp [c, SimpleDynkinType.highestCorootCoeff]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, CartanMatrix.B n i j * c j = _
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.B, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h1n : (1 : ℕ) ≠ n - 1 := by omega
    rw [hS, Finset.sum_pair hne, hc_val, hc_val]
    simp [CartanMatrix.B, hi0, hne, h1n]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 : n - 2 + 1 = i.val := by omega
      have h2 : ¬ (i.val + 1 = n - 2) := by omega
      have h3 : n - 2 ≠ 0 := by omega
      have h4 : n - 2 ≠ n - 1 := by omega
      have h5 : i.val ≠ 1 := by omega
      have hne2 : n ≠ 2 := by omega
      rw [hS, Finset.sum_pair hne, hc_val, hc_val]
      simp [CartanMatrix.B, hin1, hne, h1, h3, h4, hne2]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12,
        hc_val, hc_val, hc_val]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      have ha2 : ¬ (i.val + 1 = i.val - 1) := by omega
      simp only [CartanMatrix.B, Matrix.of_apply, ↓reduceIte, hne1, hne2, ha1, ha2, hi0, hin1,
        or_self]
      by_cases hi1 : i.val = 1 <;> by_cases hin2 : i.val + 1 = n - 1
      · have h_1 : i.val - 1 = 0 := by omega
        have h_2 : ¬ (i.val + 1 = 0) := by omega
        rw [hi1] at hin2 h_1 h_2
        simp [hi1, hin2, h_1, h_2]
      · have h_1 : i.val - 1 = 0 := by omega
        have h_2 : ¬ (i.val + 1 = 0) := by omega
        rw [hi1] at hin2 h_1 h_2
        simp [hi1, hin2, h_1, h_2]
      · have h_1 : ¬ (i.val - 1 = 0) := by omega
        have h_2 : ¬ (i.val - 1 = n - 1) := by omega
        have h_3 : ¬ (i.val + 1 = 0) := by omega
        simp [hi1, hin2, h_1, h_2, h_3]
      · have h_1 : ¬ (i.val - 1 = 0) := by omega
        have h_2 : ¬ (i.val - 1 = n - 1) := by omega
        have h_3 : ¬ (i.val + 1 = 0) := by omega
        simp [hi1, hin2, h_1, h_2, h_3]

/-- Explicit `C *ᵥ c^∨` for `C n` (`n ≥ 3`). -/
private lemma mulVec_highestCoroot_C {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) i = if i.val = 0 then 1 else 0 := by
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, mul_one]
  let S : Finset (Fin n) := Finset.univ.filter fun j => j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp [CartanMatrix.C, Ne.symm hj.1, hj.2.1, hj.2.2]]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | h | h); · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
      · rintro (rfl | rfl); · exact Or.inl rfl
        · exact Or.inr (Or.inl (by dsimp; omega))
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne]
    simp [CartanMatrix.C, hi0, hne]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 2, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl); · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
      have hne : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h1 : n - 2 + 1 = i.val := by omega
      have h2 : ¬ (n - 1 + 1 = n - 2) := by omega
      have h3 : n - 1 ≠ 0 := by omega
      rw [hS, Finset.sum_pair hne]
      simp [CartanMatrix.C, hin1, hne, h1, h2, h3]
    · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | h | h); · exact Or.inl rfl
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by dsimp; omega))
          · exact Or.inr (Or.inl rfl)
      have hne1 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne12]
      have ha1 : i.val - 1 + 1 = i.val := by omega
      have ha2 : ¬ (i.val + 1 = i.val - 1) := by omega
      simp [CartanMatrix.C, hi0, hin1, hne1, hne2, ha1, ha2]

/-- Explicit `C *ᵥ c^∨` for `D n` (`n ≥ 4`). -/
private lemma mulVec_highestCoroot_D {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (CartanMatrix.D n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) i =
      if i.val = 1 then 1 else 0 := by
  have hi := i.isLt
  have hnotle2 : ¬ n ≤ 2 := by omega
  let c : Fin n → ℤ := fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)
  have hc_val : ∀ k : Fin n, c k = if k.val = 0 ∨ k.val = n - 2 ∨ k.val = n - 1 then 1 else 2 := fun k => by
    dsimp [c, SimpleDynkinType.highestCorootCoeff]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, CartanMatrix.D n i j * c j = _
  -- Compute row sum on the finite neighborhood of `i`!
  let S : Finset (Fin n) := Finset.univ.filter fun j => CartanMatrix.D n i j ≠ 0
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [hj, zero_mul]]
  have hD_adj : ∀ j : Fin n, CartanMatrix.D n i j ≠ 0 ↔
      j = i ∨ (i.val + 1 = j.val ∧ j.val + 2 < n) ∨ (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
      (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
      (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := fun j => by
    simp only [CartanMatrix.D, Matrix.of_apply, hnotle2, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      split_ifs <;> simp_all [Ne.symm hij]
  by_cases hi0 : i.val = 0
  · have hS : S = {i, ⟨1, by omega⟩} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega
        · omega
        · omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    have hne : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hS, Finset.sum_pair hne, hc_val, hc_val]
    have h1a : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
    have h1b : (i.val + 1 = 1 ∧ 1 + 2 < n) := ⟨by omega, by omega⟩
    simp [CartanMatrix.D, hnotle2, hi0, hne, h1a, h1b]
  · by_cases hin1 : i.val = n - 1
    · have hS : S = {i, ⟨n - 3, by omega⟩} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact Or.inl rfl
          · omega
          · omega
          · omega
          · exact Or.inr (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inr (by omega)⟩)))
      have hne : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hS, Finset.sum_pair hne, hc_val, hc_val]
      have ha : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
      have hb : n - 3 + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
      have hc : ¬ (n - 1 + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
      have hd : ¬ (n - 3 + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
      have he : ¬ (n - 1 + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
      have hf : n ≠ 2 := by omega
      simp [CartanMatrix.D, hnotle2, hin1, hne, ha, hb, hc, hd, he, hf]
    · by_cases hin2 : i.val = n - 2
      · have hS : S = {i, ⟨n - 3, by omega⟩} := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact Or.inl rfl
            · omega
            · omega
            · omega
            · exact Or.inr (Fin.ext (by dsimp; omega))
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inl (by omega)⟩)))
        have hne : i ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [hS, Finset.sum_pair hne, hc_val, hc_val]
        have ha : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
        have hb : n - 3 + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
        have hc : ¬ (n - 2 + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
        have hd : ¬ (n - 3 + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
        have he : ¬ (n - 2 + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
        have hf : n - 2 ≠ 1 := by omega
        simp [CartanMatrix.D, hnotle2, hin2, hne, ha, hb, hc, hd, he, hf]
      · by_cases hin3 : i.val = n - 3
        · have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨h, h2⟩ | ⟨h, _⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩)
              · exact Or.inl rfl
              · omega
              · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp; omega))))
              · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp; omega))))
              · omega
              · omega
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by dsimp; omega)⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by dsimp; omega)⟩)))
          have hne01 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne02 : i ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne03 : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne13 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne23 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [hS, Finset.sum_insert (by simp [hne01, hne02, hne03]),
            Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23,
            hc_val, hc_val, hc_val, hc_val]
          have hDi : CartanMatrix.D n i i = 2 := by simp [CartanMatrix.D]
          have hDm : CartanMatrix.D n i ⟨i.val - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = i.val - 1 ∧ i.val - 1 + 2 < n) := by omega
            have hb : i.val - 1 + 1 = i.val ∧ i.val + 2 < n := ⟨by omega, by omega⟩
            simp [CartanMatrix.D, hnotle2, hne01, ha, hb]
          have hDn2 : CartanMatrix.D n i ⟨n - 2, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
            have hb : ¬ (n - 2 + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hc : i.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n) := ⟨by omega, Or.inl (by omega)⟩
            simp [CartanMatrix.D, hnotle2, hne02, ha, hb, hc]
          have hDn1 : CartanMatrix.D n i ⟨n - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
            have hb : ¬ (n - 1 + 1 = i.val ∧ i.val + 2 < n) := by omega
            have hc : i.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n) := ⟨by omega, Or.inr (by omega)⟩
            simp [CartanMatrix.D, hnotle2, hne03, ha, hb, hc]
          rw [hDi, hDm, hDn2, hDn1]
          have hci : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
          by_cases hi1 : i.val = 1
          · have h1_not : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
            simp [hi1, h1_not]
          · have hm0 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
            simp [hci, hm0, hi1]
        · -- Generic interior vertex `1 ≤ i ≤ n - 4`!
          have hS : S = {i, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hD_adj,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
              · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
              · omega
              · omega
              · omega
            · rintro (rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
              · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
          have hne01 : i ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne02 : i ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne12 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [hS, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12,
            hc_val, hc_val, hc_val]
          have hDi : CartanMatrix.D n i i = 2 := by simp [CartanMatrix.D]
          have hDm : CartanMatrix.D n i ⟨i.val - 1, by omega⟩ = -1 := by
            have ha : ¬ (i.val + 1 = i.val - 1 ∧ i.val - 1 + 2 < n) := by omega
            have hb : i.val - 1 + 1 = i.val ∧ i.val + 2 < n := ⟨by omega, by omega⟩
            simp [CartanMatrix.D, hnotle2, hne01, ha, hb]
          have hDp : CartanMatrix.D n i ⟨i.val + 1, by omega⟩ = -1 := by
            have ha : i.val + 1 = i.val + 1 ∧ i.val + 1 + 2 < n := ⟨rfl, by omega⟩
            simp [CartanMatrix.D, hnotle2, hne02, ha]
          rw [hDi, hDm, hDp]
          have hci : ¬ (i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) := by omega
          have hcp : ¬ (i.val + 1 = n - 2 ∨ i.val + 1 = n - 1) := by omega
          by_cases hi1 : i.val = 1
          · have h1_not : ¬ (1 = n - 2 ∨ 1 = n - 1) := by omega
            have h2_not : ¬ (2 = n - 2 ∨ 2 = n - 1) := by omega
            simp [hi1, h1_not, h2_not]
          · have hm0 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = n - 2 ∨ i.val - 1 = n - 1) := by omega
            simp [hci, hcp, hm0, hi1]

private lemma SimpleDynkinType.isBadPrime_mem_235 (s : SimpleDynkinType) (p : ℕ)
    (hp : s.IsBadPrime p) : p = 2 ∨ p = 3 ∨ p = 5 := by
  cases s <;> simp [SimpleDynkinType.IsBadPrime] at hp <;> tauto

private lemma SimpleDynkinType.isTorsionPrime_mem_235 (s : SimpleDynkinType) (p : ℕ)
    (hp : s.IsTorsionPrime p) : p = 2 ∨ p = 3 ∨ p = 5 := by
  cases s <;> simp [SimpleDynkinType.IsTorsionPrime] at hp <;> tauto

private lemma SimpleDynkinType.isBadPrime_mem_23_of_ne_E8 (s : SimpleDynkinType) (hne : s ≠ .E8)
    (p : ℕ) (hp : s.IsBadPrime p) : p = 2 ∨ p = 3 := by
  cases s with
  | E8 => exact absurd rfl hne
  | _ => simp [SimpleDynkinType.IsBadPrime] at hp <;> tauto

private lemma SimpleDynkinType.isTorsionPrime_mem_23_of_ne_E8 (s : SimpleDynkinType) (hne : s ≠ .E8)
    (p : ℕ) (hp : s.IsTorsionPrime p) : p = 2 ∨ p = 3 := by
  cases s with
  | E8 => exact absurd rfl hne
  | _ => simp [SimpleDynkinType.IsTorsionPrime] at hp <;> tauto

private lemma extCartanMatrix_A_none_some {n : ℕ} (hn : 2 ≤ n)
    (j : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix none (some j) =
      if j.val = 0 ∨ j.val = n - 1 then -1 else 0 := by
  change -((1 : ℕ) : ℤ) * (CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) j = _
  rw [mulVec_highestCoroot_A hn j]
  split_ifs <;> norm_num

private lemma extCartanMatrix_A_some_none {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix (some i) none =
      if i.val = 0 ∨ i.val = n - 1 then -1 else 0 := by
  change -(CartanMatrix.A n *ᵥ fun _ => (1 : ℤ)) i = _
  rw [mulVec_highestCoroot_A hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_A_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.A n).rank) :
    (SimpleDynkinType.A n).extCartanMatrix (some i) (some j) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.A n i' j' = _
  simp only [CartanMatrix.A, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [if_pos (rfl : i' = j'), if_pos rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]; rfl

private lemma extCartanMatrix_B2_ne_neg3
    (u v : Option (Fin (SimpleDynkinType.B 2).rank)) (huv : u ≠ v) :
    (SimpleDynkinType.B 2).extCartanMatrix u v ≠ -3 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some j =>
      change -(((SimpleDynkinType.B 2).dualSymmetrizer j : ℤ)) *
        (CartanMatrix.B 2 *ᵥ fun k => ((SimpleDynkinType.B 2).highestCorootCoeff k : ℤ)) j ≠ -3
      fin_cases j <;> decide
  | some i =>
    cases v with
    | none =>
      change -(CartanMatrix.B 2 *ᵥ fun k => ((SimpleDynkinType.B 2).highestCorootCoeff k : ℤ)) i ≠ -3
      fin_cases i <;> decide
    | some j =>
      change CartanMatrix.B 2 i j ≠ -3
      fin_cases i <;> fin_cases j <;> decide

private lemma extCartanMatrix_B_none_some {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix none (some j) =
      if j.val = 1 then -1 else 0 := by
  change -(((SimpleDynkinType.B n).dualSymmetrizer j : ℤ)) *
    (CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) j = _
  rw [mulVec_highestCoroot_B hn j]
  dsimp only [SimpleDynkinType.dualSymmetrizer]
  by_cases hj1 : j.val = 1
  · have h1n : (1 : ℕ) ≠ n - 1 := by omega
    simp [hj1, h1n]
  · simp [hj1]

private lemma extCartanMatrix_B_some_none {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix (some i) none =
      if i.val = 1 then -1 else 0 := by
  change -(CartanMatrix.B n *ᵥ fun k => ((SimpleDynkinType.B n).highestCorootCoeff k : ℤ)) i = _
  rw [mulVec_highestCoroot_B hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_B_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.B n).rank) :
    (SimpleDynkinType.B n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if j.val = n - 1 then -2 else -1)
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.B n i' j' = _
  have hi : i'.val < n := i'.isLt
  have hj : j'.val < n := j'.isLt
  simp only [CartanMatrix.B, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [if_pos (rfl : i' = j'), if_pos rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val then if j'.val = n - 1 then (-2 : ℤ) else -1
        else if j'.val + 1 = i'.val then -1 else 0) =
      if i'.val + 1 = j'.val ∨ j'.val + 1 = i'.val then
        (if j'.val = n - 1 then -2 else -1)
      else 0
    split_ifs <;> first | rfl | omega

private lemma extCartanMatrix_C_none_some {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix none (some j) =
      if j.val = 0 then -2 else 0 := by
  change -(((SimpleDynkinType.C n).dualSymmetrizer j : ℤ)) *
    (CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) j = _
  rw [mulVec_highestCoroot_C hn j]
  dsimp only [SimpleDynkinType.dualSymmetrizer]
  by_cases hj0 : j.val = 0
  · have h0n : (0 : ℕ) ≠ n - 1 := by omega
    simp [hj0, h0n]
  · simp [hj0]

private lemma extCartanMatrix_C_some_none {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix (some i) none =
      if i.val = 0 then -1 else 0 := by
  change -(CartanMatrix.C n *ᵥ fun _ => (1 : ℤ)) i = _
  rw [mulVec_highestCoroot_C hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_C_some_some (n : ℕ)
    (i j : Fin (SimpleDynkinType.C n).rank) :
    (SimpleDynkinType.C n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if i.val = n - 1 then -2 else -1)
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.C n i' j' = _
  have hi : i'.val < n := i'.isLt
  have hj : j'.val < n := j'.isLt
  simp only [CartanMatrix.C, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [if_pos (rfl : i' = j'), if_pos rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val then (-1 : ℤ)
        else if j'.val + 1 = i'.val then if i'.val = n - 1 then -2 else -1 else 0) =
      if i'.val + 1 = j'.val ∨ j'.val + 1 = i'.val then
        (if i'.val = n - 1 then -2 else -1)
      else 0
    split_ifs <;> first | rfl | omega

private lemma extCartanMatrix_D_none_some {n : ℕ} (hn : 4 ≤ n)
    (j : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix none (some j) =
      if j.val = 1 then -1 else 0 := by
  change -((1 : ℕ) : ℤ) *
    (CartanMatrix.D n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) j = _
  rw [mulVec_highestCoroot_D hn j]
  split_ifs <;> norm_num

private lemma extCartanMatrix_D_some_none {n : ℕ} (hn : 4 ≤ n)
    (i : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix (some i) none =
      if i.val = 1 then -1 else 0 := by
  change -(CartanMatrix.D n *ᵥ fun k => ((SimpleDynkinType.D n).highestCorootCoeff k : ℤ)) i = _
  rw [mulVec_highestCoroot_D hn i]
  split_ifs <;> norm_num

private lemma extCartanMatrix_D_some_some {n : ℕ} (hn : 4 ≤ n)
    (i j : Fin (SimpleDynkinType.D n).rank) :
    (SimpleDynkinType.D n).extCartanMatrix (some i) (some j) =
      if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val + 2 < n) ∨
              (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
              (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
              (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) then -1
      else 0 := by
  let i' : Fin n := i
  let j' : Fin n := j
  change CartanMatrix.D n i' j' = _
  have hnot2 : ¬ n ≤ 2 := by omega
  simp only [CartanMatrix.D, Matrix.of_apply, hnot2, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; rw [if_pos (rfl : i' = j'), if_pos rfl]
  · have hij' : i' ≠ j' := hij
    simp only [hij, hij', ↓reduceIte]
    change (if i'.val + 1 = j'.val ∧ j'.val + 2 < n then (-1 : ℤ)
        else if j'.val + 1 = i'.val ∧ i'.val + 2 < n then -1
        else if i'.val + 3 = n ∧ (j'.val + 2 = n ∨ j'.val + 1 = n) then -1
        else if j'.val + 3 = n ∧ (i'.val + 2 = n ∨ i'.val + 1 = n) then -1 else 0) =
      if (i'.val + 1 = j'.val ∧ j'.val + 2 < n) ∨
         (j'.val + 1 = i'.val ∧ i'.val + 2 < n) ∨
         (i'.val + 3 = n ∧ (j'.val + 2 = n ∨ j'.val + 1 = n)) ∨
         (j'.val + 3 = n ∧ (i'.val + 2 = n ∨ i'.val + 1 = n)) then -1
      else 0
    split_ifs <;> first | rfl | tauto

set_option maxHeartbeats 400000 in
/-- **Heredity of bad primes and torsion primes** under proper principal submatrices of extended
Cartan matrices `t.extCartanMatrix`!
If `s, t` are canonical `SimpleDynkinType`s and `s.cartanMatrix` embeds as a principal submatrix
of `t.extCartanMatrix` omitting at least one vertex, then:
1. `∀ p, s.IsBadPrime p → t.IsBadPrime p`
2. `∀ p, s.IsTorsionPrime p → t.IsTorsionPrime p`. -/
theorem heredity_of_extCartan_submatrix {s t : SimpleDynkinType}
    (hs : s.IsCanonical) (ht : t.IsCanonical)
    {f : Fin s.rank → Option (Fin t.rank)} (hf_inj : Function.Injective f)
    (hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f)
    (hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix) :
    (∀ p, s.IsBadPrime p → t.IsBadPrime p) ∧ (∀ p, s.IsTorsionPrime p → t.IsTorsionPrime p) := by
  -- Rank bound: `s.rank ≤ t.rank` (since `f` omits an element of `Option (Fin t.rank)`, card `t.rank + 1`).
  have hrank_le : s.rank ≤ t.rank := by
    obtain ⟨x₀, hx₀⟩ := hf_proper
    have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Option (Fin t.rank))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
        hx₀ (by
          have : x₀ ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_univ _
          simpa using this)⟩)
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hlt
    omega
  -- Helper: entry transfer from `s.cartanMatrix` to `t.extCartanMatrix`.
  have hentry : ∀ a b : Fin s.rank, t.extCartanMatrix (f a) (f b) = s.cartanMatrix a b := fun a b =>
    congrFun (congrFun hmat a) b
  -- Helper: degree transfer `cartanDeg s.cartanMatrix a ≤ cartanDeg t.extCartanMatrix (f a)`.
  have hdeg_le : ∀ a : Fin s.rank, cartanDeg s.cartanMatrix a ≤ cartanDeg t.extCartanMatrix (f a) := fun a => by
    rw [← hmat]; exact cartanDeg_submatrix_le t.extCartanMatrix hf_inj a
  -- Elementary witnesses for `s` ruling out bad/torsion types!
  have hwitness_G2 : s = .G2 → ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -3 := by
    rintro rfl; exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  have hwitness_F4 : s = .F4 → ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 ∧
      2 ≤ cartanDeg s.cartanMatrix a ∧ 2 ≤ cartanDeg s.cartanMatrix b := by
    rintro rfl
    exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide, by decide⟩
  have hwitness_B_ge3 : ∀ m, 3 ≤ m → s = .B m →
      ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 ∧ 2 ≤ cartanDeg s.cartanMatrix a := by
    rintro m hm rfl
    refine ⟨⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
      ⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
      fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
    · change CartanMatrix.B m ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.B, Matrix.of_apply, h1, h2]
    · -- Neighbors of `m - 2` include `m - 3` and `m - 1`!
      let u1 : Fin m := ⟨m - 3, by omega⟩
      let u2 : Fin m := ⟨m - 1, by omega⟩
      let v0 : Fin m := ⟨m - 2, by omega⟩
      have hne12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
      have hsub : ({u1, u2} : Finset (Fin m)) ⊆
          Finset.univ.filter fun u : Fin m =>
            u ≠ v0 ∧ CartanMatrix.B m v0 u ≠ 0 := by
        intro u hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega, ?_⟩
          have h1 : ¬ (v0 = u1) := fun h => by
            have := congrArg Fin.val h; dsimp [u1, v0] at this; omega
          have h2 : ¬ (m - 2 + 1 = m - 3) := by omega
          have h3 : m - 3 + 1 = m - 2 := by omega
          simp [CartanMatrix.B, Matrix.of_apply, u1, v0, h1, h2, h3]
        · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega, ?_⟩
          have h1 : ¬ (v0 = u2) := fun h => by
            have := congrArg Fin.val h; dsimp [u2, v0] at this; omega
          have h2 : m - 2 + 1 = m - 1 := by omega
          simp [CartanMatrix.B, Matrix.of_apply, u2, v0, h1, h2]
      calc 2 = ({u1, u2} : Finset (Fin m)).card := (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hwitness_BC : ∀ m, (2 ≤ m ∧ s = .B m) ∨ (3 ≤ m ∧ s = .C m) →
      ∃ a b : Fin s.rank, a ≠ b ∧ s.cartanMatrix a b = -2 := by
    rintro m (⟨hm, rfl⟩ | ⟨hm, rfl⟩)
    · refine ⟨⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
        ⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      change CartanMatrix.B m ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.B, Matrix.of_apply, h1, h2]
    · refine ⟨⟨m - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
        ⟨m - 2, by dsimp [SimpleDynkinType.rank]; omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      change CartanMatrix.C m ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩ = -2
      have h1 : ¬ ((⟨m - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩) := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : ¬ (m - 1 + 1 = m - 2) := by omega
      have h3 : m - 2 + 1 = m - 1 := by omega
      simp [CartanMatrix.C, Matrix.of_apply, h1, h2, h3]
  have hwitness_D : ∀ m, 4 ≤ m → s = .D m → ∃ v : Fin s.rank, 3 ≤ cartanDeg s.cartanMatrix v := by
    rintro m hm rfl
    refine ⟨⟨m - 3, by dsimp [SimpleDynkinType.rank]; omega⟩, ?_⟩
    let u1 : Fin m := ⟨m - 4, by omega⟩
    let u2 : Fin m := ⟨m - 2, by omega⟩
    let u3 : Fin m := ⟨m - 1, by omega⟩
    let v0 : Fin m := ⟨m - 3, by omega⟩
    have h12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
    have h13 : u1 ≠ u3 := fun h => by have := congrArg Fin.val h; dsimp [u1, u3] at this; omega
    have h23 : u2 ≠ u3 := fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; omega
    have hnot2 : ¬ m ≤ 2 := by omega
    have hsub : ({u1, u2, u3} : Finset (Fin m)) ⊆
        Finset.univ.filter fun u : Fin m =>
          u ≠ v0 ∧ CartanMatrix.D m v0 u ≠ 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        CartanMatrix.D, Matrix.of_apply, hnot2, ↓reduceIte]
      rcases hu with rfl | rfl | rfl
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u1) := fun h => by have := congrArg Fin.val h; dsimp [u1, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 4 ∧ m - 4 + 2 < m) := by omega
        have hc : m - 4 + 1 = m - 3 ∧ m - 3 + 2 < m := ⟨by omega, by omega⟩
        simp [u1, v0, ha, hb, hc]
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u2) := fun h => by have := congrArg Fin.val h; dsimp [u2, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 2 ∧ m - 2 + 2 < m) := by omega
        have hc : ¬ (m - 2 + 1 = m - 3 ∧ m - 3 + 2 < m) := by omega
        have hd : m - 3 + 3 = m ∧ (m - 2 + 2 = m ∨ m - 2 + 1 = m) := ⟨by omega, Or.inl (by omega)⟩
        simp [u2, v0, ha, hb, hc, hd]
      · refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u3, v0] at this; omega, ?_⟩
        have ha : ¬ (v0 = u3) := fun h => by have := congrArg Fin.val h; dsimp [u3, v0] at this; omega
        have hb : ¬ (m - 3 + 1 = m - 1 ∧ m - 1 + 2 < m) := by omega
        have hc : ¬ (m - 1 + 1 = m - 3 ∧ m - 3 + 2 < m) := by omega
        have hd : m - 3 + 3 = m ∧ (m - 1 + 2 = m ∨ m - 1 + 1 = m) := ⟨by omega, Or.inr (by omega)⟩
        simp [u3, v0, ha, hb, hc, hd]
    have hcard3 : ({u1, u2, u3} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    calc 3 = ({u1, u2, u3} : Finset (Fin m)).card := hcard3.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hwitness_E : s = .E6 ∨ s = .E7 ∨ s = .E8 →
      ∃ v w₁ w₂ : Fin s.rank, w₁ ≠ w₂ ∧ w₁ ≠ v ∧ w₂ ≠ v ∧
        s.cartanMatrix v w₁ ≠ 0 ∧ s.cartanMatrix v w₂ ≠ 0 ∧
        3 ≤ cartanDeg s.cartanMatrix v ∧
        2 ≤ cartanDeg s.cartanMatrix w₁ ∧ 2 ≤ cartanDeg s.cartanMatrix w₂ := by
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  -- Universal prime bounds on any canonical `s`:
  have hall_bad_sub : ∀ p, s.IsBadPrime p → p = 2 ∨ p = 3 ∨ p = 5 :=
    SimpleDynkinType.isBadPrime_mem_235 s
  have hall_tor_sub : ∀ p, s.IsTorsionPrime p → p = 2 ∨ p = 3 ∨ p = 5 :=
    SimpleDynkinType.isTorsionPrime_mem_235 s
  have hneE8_sub : s ≠ .E8 →
      (∀ p, s.IsBadPrime p → p = 2 ∨ p = 3) ∧ (∀ p, s.IsTorsionPrime p → p = 2 ∨ p = 3) :=
    fun hne => ⟨SimpleDynkinType.isBadPrime_mem_23_of_ne_E8 s hne,
      SimpleDynkinType.isTorsionPrime_mem_23_of_ne_E8 s hne⟩
  -- Now case-split on `t`!
  cases t with
  | E8 =>
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact hall_bad_sub p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact hall_tor_sub p hp⟩
  | E7 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | E6 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | F4 =>
    have hne : s ≠ .E8 := fun h => by subst h; simp [SimpleDynkinType.rank] at hrank_le
    exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime]; exact (hneE8_sub hne).1 p hp,
      fun p hp => by simp [SimpleDynkinType.IsTorsionPrime]; exact (hneE8_sub hne).2 p hp⟩
  | G2 =>
    -- `s.rank ≤ 2` → `s ∈ {A 1, A 2, B 2, G2}` → bad ⊆ {2, 3}, torsion ⊆ {2}!
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | B m =>
      dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs
      have hm2 : m = 2 := by omega
      subst hm2
      exact ⟨fun p hp => by simp [SimpleDynkinType.IsBadPrime] at hp ⊢; exact Or.inl hp,
        fun p hp => by simp [SimpleDynkinType.IsTorsionPrime] at hp⟩
    | G2 => exact ⟨fun _ h => h, fun _ h => h⟩
    | C m | D m =>
      dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
    | F4 | E6 | E7 | E8 =>
      dsimp [SimpleDynkinType.rank] at hrank_le; omega
  | A n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    by_cases hn1 : n = 1
    · subst hn1
      cases s with
      | A m => exact ⟨fun _ h => h, fun _ h => h⟩
      | B m | C m | D m => dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
      | G2 | F4 | E6 | E7 | E8 => dsimp [SimpleDynkinType.rank] at hrank_le; omega
    · have hn2 : 2 ≤ n := by omega
      -- Every off-diagonal entry of `(A n).extCartanMatrix` is `∈ {0, -1}` and every vertex has deg `≤ 2`!
      have hext_off : ∀ u v : Option (Fin (SimpleDynkinType.A n).rank), u ≠ v →
          (SimpleDynkinType.A n).extCartanMatrix u v = 0 ∨
          (SimpleDynkinType.A n).extCartanMatrix u v = -1 := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j =>
            rw [extCartanMatrix_A_none_some hn2 j]; split_ifs <;> simp
        | some i =>
          cases v with
          | none =>
            rw [extCartanMatrix_A_some_none hn2 i]; split_ifs <;> simp
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_A_some_some n i j, if_neg hij]; split_ifs <;> simp
      have hext_deg : ∀ u : Option (Fin (SimpleDynkinType.A n).rank),
          cartanDeg (SimpleDynkinType.A n).extCartanMatrix u ≤ 2 := by
        intro u
        cases u with
        | none =>
          refine (cartanDeg_le_card_of_subset _ none
            {some (⟨0, by dsimp [SimpleDynkinType.rank]; omega⟩),
             some (⟨n - 1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
          intro v hv hne
          cases v with
          | none => exact absurd rfl hv
          | some j =>
            rw [extCartanMatrix_A_none_some hn2 j] at hne
            simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
            by_cases h0 : j.val = 0 ∨ j.val = n - 1
            · rcases h0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            · simp [h0] at hne
        | some i =>
          have hi : i.val < n := i.isLt
          by_cases hi0 : i.val = 0
          · refine (cartanDeg_le_card_of_subset _ (some i)
              {none, some (⟨1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
            intro v hv hne
            cases v with
            | none => simp
            | some j =>
              have hij : i ≠ j := fun h => hv (congrArg some h.symm)
              rw [extCartanMatrix_A_some_some n i j, if_neg hij] at hne
              by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
              · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                exact Or.inr (Fin.ext (by dsimp; omega))
              · simp [hadj] at hne
          · by_cases hin1 : i.val = n - 1
            · refine (cartanDeg_le_card_of_subset _ (some i)
                {none, some (⟨n - 2, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
              intro v hv hne
              cases v with
              | none => simp
              | some j =>
                have hj : j.val < n := j.isLt
                have hij : i ≠ j := fun h => hv (congrArg some h.symm)
                rw [extCartanMatrix_A_some_some n i j, if_neg hij] at hne
                by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
                · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                  exact Or.inr (Fin.ext (by dsimp; omega))
                · simp [hadj] at hne
            · refine (cartanDeg_le_card_of_subset _ (some i)
                {some (⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩),
                 some (⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩)} ?_).trans Finset.card_le_two
              intro v hv hne
              cases v with
              | none =>
                rw [extCartanMatrix_A_some_none hn2 i] at hne
                simp [hi0, hin1] at hne
              | some j =>
                have hij : i ≠ j := fun h => hv (congrArg some h.symm)
                rw [extCartanMatrix_A_some_some n i j, if_neg hij] at hne
                by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
                · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                  rcases hadj with h | h
                  · exact Or.inr (Fin.ext (by dsimp; omega))
                  · exact Or.inl (Fin.ext (by dsimp; omega))
                · simp [hadj] at hne
      -- Only `s = A m` can satisfy `off ∈ {0, -1}` and `deg ≤ 2`!
      cases s with
      | A m => exact ⟨fun _ h => h, fun _ h => h⟩
      | B m =>
        obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inl ⟨hs, rfl⟩)
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | C m =>
        obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inr ⟨hs, rfl⟩)
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h3] at h; omega
      | F4 =>
        obtain ⟨a, b, hab, h2, _, _⟩ := hwitness_F4 rfl
        have h := hext_off (f a) (f b) (hf_inj.ne hab)
        rw [hentry a b, h2] at h; omega
      | D m =>
        obtain ⟨v, hv⟩ := hwitness_D m hs rfl
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E6 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inl rfl)
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E7 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inl rfl))
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
      | E8 =>
        obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inr rfl))
        have h := (hdeg_le v).trans (hext_deg (f v)); omega
  | C n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    -- For `C n` (`n ≥ 3`):
    -- (1) No `-3` entry; (2) every vertex has `deg ≤ 2`; (3) every `u ≠ v` with `M u v = -2` has `deg u ≤ 1`!
    have hext_ne_neg3 : ∀ u v : Option (Fin (SimpleDynkinType.C n).rank), u ≠ v →
        (SimpleDynkinType.C n).extCartanMatrix u v ≠ -3 := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact absurd rfl huv
        | some j => rw [extCartanMatrix_C_none_some ht j]; split_ifs <;> norm_num
      | some i =>
        cases v with
        | none => rw [extCartanMatrix_C_some_none ht i]; split_ifs <;> norm_num
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_C_some_some n i j, if_neg hij]; split_ifs <;> norm_num
    have h0_lt : 0 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h1_lt : 1 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn2_lt : n - 2 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn1_lt : n - 1 < (SimpleDynkinType.C n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hext_deg_none : cartanDeg (SimpleDynkinType.C n).extCartanMatrix none ≤ 1 := by
      refine (cartanDeg_le_card_of_subset _ none {some ⟨0, h0_lt⟩} ?_).trans (by simp)
      intro v hv hne
      cases v with
      | none => exact absurd rfl hv
      | some j =>
        rw [extCartanMatrix_C_none_some ht j] at hne
        by_cases h0 : j.val = 0
        · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h0
        · simp [h0] at hne
    have hext_deg_last :
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix (some ⟨n - 1, hn1_lt⟩) ≤ 1 := by
      refine (cartanDeg_le_card_of_subset (SimpleDynkinType.C n).extCartanMatrix
        (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 2, hn2_lt⟩} ?_).trans (by simp)
      intro v hv hne
      cases v with
      | none =>
        rw [extCartanMatrix_C_some_none ht ⟨n - 1, hn1_lt⟩] at hne
        have h0 : n - 1 ≠ 0 := by omega
        simp [h0] at hne
      | some j =>
        have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.C n).rank) ≠ j :=
          fun h => hv (congrArg some h.symm)
        rw [extCartanMatrix_C_some_some n ⟨n - 1, hn1_lt⟩ j, if_neg hij] at hne
        have hj : j.val < n := j.isLt
        by_cases h1 : j.val = n - 2
        · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
        · have ha : ¬ (n - 1 + 1 = j.val) := by omega
          have hb : ¬ (j.val + 1 = n - 1) := by omega
          simp [ha, hb] at hne
    have hext_deg : ∀ u : Option (Fin (SimpleDynkinType.C n).rank),
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix u ≤ 2 := by
      intro u
      cases u with
      | none => exact hext_deg_none.trans (by omega)
      | some i =>
        have hi : i.val < n := i.isLt
        by_cases hi0 : i.val = 0
        · refine (cartanDeg_le_card_of_subset _ (some i) {none, some ⟨1, h1_lt⟩} ?_).trans Finset.card_le_two
          intro v hv hne
          cases v with
          | none => simp
          | some j =>
            have hij : i ≠ j := fun h => hv (congrArg some h.symm)
            rw [extCartanMatrix_C_some_some n i j, if_neg hij] at hne
            by_cases h1 : j.val = 1
            · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
              exact Or.inr (Fin.ext h1)
            · have ha : ¬ (i.val + 1 = j.val) := by omega
              have hb : ¬ (j.val + 1 = i.val) := by omega
              simp [ha, hb] at hne
        · by_cases hin1 : i.val = n - 1
          · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
            rw [this]; exact hext_deg_last.trans (by omega)
          · refine (cartanDeg_le_card_of_subset _ (some i)
              {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
               some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
            intro v hv hne
            cases v with
            | none =>
              rw [extCartanMatrix_C_some_none ht i] at hne; simp [hi0] at hne
            | some j =>
              have hij : i ≠ j := fun h => hv (congrArg some h.symm)
              rw [extCartanMatrix_C_some_some n i j, if_neg hij] at hne
              simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
              by_cases h1 : i.val + 1 = j.val
              · exact Or.inr (Fin.ext h1.symm)
              · by_cases h2 : j.val + 1 = i.val
                · exact Or.inl (Fin.ext (by dsimp; omega))
                · simp [h1, h2] at hne
    have hext_neg2_deg1 : ∀ u v : Option (Fin (SimpleDynkinType.C n).rank), u ≠ v →
        (SimpleDynkinType.C n).extCartanMatrix u v = -2 →
        cartanDeg (SimpleDynkinType.C n).extCartanMatrix u ≤ 1 := by
      intro u v huv h2
      cases u with
      | none => exact hext_deg_none
      | some i =>
        cases v with
        | none =>
          rw [extCartanMatrix_C_some_none ht i] at h2; split_ifs at h2 <;> norm_num at h2
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_C_some_some n i j, if_neg hij] at h2
          by_cases hin1 : i.val = n - 1
          · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
            rw [this]; exact hext_deg_last
          · split_ifs at h2 <;> norm_num at h2
    -- Only `A m`, `B 2`, `C m` survive!
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | C m => exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
        fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | B m =>
      by_cases hm2 : m = 2
      · subst hm2
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      · have hm3 : 3 ≤ m := by dsimp [SimpleDynkinType.IsCanonical] at hs; omega
        obtain ⟨a, b, hab, h2, hdeg_a⟩ := hwitness_B_ge3 m hm3 rfl
        have h1 := (hdeg_le a).trans (hext_neg2_deg1 (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
        omega
    | G2 =>
      obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
      exact absurd (hentry a b ▸ h3) (hext_ne_neg3 (f a) (f b) (hf_inj.ne hab))
    | F4 =>
      obtain ⟨a, b, hab, h2, hdeg_a, _⟩ := hwitness_F4 rfl
      have h1 := (hdeg_le a).trans (hext_neg2_deg1 (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
      omega
    | D m =>
      obtain ⟨v, hv⟩ := hwitness_D m hs rfl
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E6 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inl rfl)
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E7 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inl rfl))
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
    | E8 =>
      obtain ⟨v, _, _, _, _, _, _, _, hv, _, _⟩ := hwitness_E (Or.inr (Or.inr rfl))
      have h := (hdeg_le v).trans (hext_deg (f v)); omega
  | B n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    by_cases hn2 : n = 2
    · subst hn2
      -- `s.rank ≤ 2` and no `-3` entry → `s ∈ {A 1, A 2, B 2}`!
      cases s with
      | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
          fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | B m =>
        dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs
        have hm2 : m = 2 := by omega
        subst hm2; exact ⟨fun _ h => h, fun _ h => h⟩
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        exact absurd (hentry a b ▸ h3) (extCartanMatrix_B2_ne_neg3 (f a) (f b) (hf_inj.ne hab))
      | C m | D m => dsimp [SimpleDynkinType.rank, SimpleDynkinType.IsCanonical] at hrank_le hs; omega
      | F4 | E6 | E7 | E8 => dsimp [SimpleDynkinType.rank] at hrank_le; omega
    · have hn3 : 3 ≤ n := by omega
      have h0_lt : 0 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have h1_lt : 1 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have h2_lt : 2 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have hn2_lt : n - 2 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      have hn1_lt : n - 1 < (SimpleDynkinType.B n).rank := by dsimp [SimpleDynkinType.rank]; omega
      -- For `B n` (`n ≥ 3`): bad = `{2}`, torsion = `{2}`!
      -- We only need to rule out `G2`, `F4`, `E6`, `E7`, `E8`!
      have hext_ne_neg3 : ∀ u v : Option (Fin (SimpleDynkinType.B n).rank), u ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix u v ≠ -3 := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j => rw [extCartanMatrix_B_none_some hn3 j]; split_ifs <;> norm_num
        | some i =>
          cases v with
          | none => rw [extCartanMatrix_B_some_none hn3 i]; split_ifs <;> norm_num
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_B_some_some n i j, if_neg hij]; split_ifs <;> norm_num
      have hext_deg_none : cartanDeg (SimpleDynkinType.B n).extCartanMatrix none ≤ 1 := by
        refine (cartanDeg_le_card_of_subset _ none {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none => exact absurd rfl hv
        | some j =>
          rw [extCartanMatrix_B_none_some hn3 j] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · simp [h1] at hne
      have hext_deg_0 :
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some ⟨0, h0_lt⟩) ≤ 1 := by
        refine (cartanDeg_le_card_of_subset (SimpleDynkinType.B n).extCartanMatrix
          (some ⟨0, h0_lt⟩) {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_B_some_none hn3 ⟨0, h0_lt⟩] at hne; norm_num at hne
        | some j =>
          have hij : (⟨0, h0_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_B_some_some n ⟨0, h0_lt⟩ j, if_neg hij] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (0 + 1 = j.val) := by omega
            have hb : ¬ (j.val + 1 = 0) := by omega
            simp [ha, hb] at hne
      have hext_deg_last :
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some ⟨n - 1, hn1_lt⟩) ≤ 1 := by
        refine (cartanDeg_le_card_of_subset (SimpleDynkinType.B n).extCartanMatrix
          (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 2, hn2_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_B_some_none hn3 ⟨n - 1, hn1_lt⟩] at hne
          have h1 : n - 1 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_B_some_some n ⟨n - 1, hn1_lt⟩ j, if_neg hij] at hne
          have hj : j.val < n := j.isLt
          by_cases h1 : j.val = n - 2
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 1 + 1 = j.val) := by omega
            have hb : ¬ (j.val + 1 = n - 1) := by omega
            simp [ha, hb] at hne
      -- Every `u ≠ v` with `extCartanMatrix u v = -2` has `deg v ≤ 1` (rules out `F4`!):
      have hext_neg2_deg1_right : ∀ u v : Option (Fin (SimpleDynkinType.B n).rank), u ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix u v = -2 →
          cartanDeg (SimpleDynkinType.B n).extCartanMatrix v ≤ 1 := by
        intro u v huv h2
        cases u with
        | none =>
          cases v with
          | none => exact absurd rfl huv
          | some j =>
            rw [extCartanMatrix_B_none_some hn3 j] at h2; split_ifs at h2 <;> norm_num at h2
        | some i =>
          cases v with
          | none =>
            rw [extCartanMatrix_B_some_none hn3 i] at h2; split_ifs at h2 <;> norm_num at h2
          | some j =>
            have hij : i ≠ j := fun h => huv (congrArg some h)
            rw [extCartanMatrix_B_some_some n i j, if_neg hij] at h2
            by_cases hjn1 : j.val = n - 1
            · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
              rw [this]; exact hext_deg_last
            · split_ifs at h2 <;> norm_num at h2
      -- No vertex of degree ≥ 3 has 2 distinct neighbors of degree ≥ 2 (rules out `E6, E7, E8`!):
      have hext_no_E : ∀ v w₁ w₂ : Option (Fin (SimpleDynkinType.B n).rank),
          w₁ ≠ w₂ → w₁ ≠ v → w₂ ≠ v →
          (SimpleDynkinType.B n).extCartanMatrix v w₁ ≠ 0 →
          (SimpleDynkinType.B n).extCartanMatrix v w₂ ≠ 0 →
          3 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix v →
          2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w₁ →
          2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w₂ → False := by
        intro v w₁ w₂ hw12 hw1v hw2v hadj1 hadj2 hdegv hdeg1 hdeg2
        -- The ONLY vertex of `B̃_n` with degree ≥ 3 is `some 1`!
        have hv1 : v = some ⟨1, h1_lt⟩ := by
          cases v with
          | none => omega
          | some i =>
            have hi : i.val < n := i.isLt
            by_cases hi1 : i.val = 1
            · exact congrArg some (Fin.ext hi1)
            · exfalso
              have hle2 : cartanDeg (SimpleDynkinType.B n).extCartanMatrix (some i) ≤ 2 := by
                by_cases hi0 : i.val = 0
                · have : i = ⟨0, h0_lt⟩ := Fin.ext hi0
                  rw [this]; exact hext_deg_0.trans (by omega)
                · by_cases hin1 : i.val = n - 1
                  · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
                    rw [this]; exact hext_deg_last.trans (by omega)
                  · refine (cartanDeg_le_card_of_subset _ (some i)
                      {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
                       some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
                    intro u hu hne
                    cases u with
                    | none =>
                      rw [extCartanMatrix_B_some_none hn3 i] at hne; simp [hi1] at hne
                    | some j =>
                      have hij : i ≠ j := fun h => hu (congrArg some h.symm)
                      rw [extCartanMatrix_B_some_some n i j, if_neg hij] at hne
                      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                      by_cases h1 : i.val + 1 = j.val
                      · exact Or.inr (Fin.ext h1.symm)
                      · by_cases h2 : j.val + 1 = i.val
                        · exact Or.inl (Fin.ext (by dsimp; omega))
                        · simp [h1, h2] at hne
              omega
        rw [hv1] at hw1v hw2v hadj1 hadj2
        -- The neighbors of `some 1` are `{none, some 0, some 2}`, and `none`, `some 0` have degree ≤ 1!
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.B n).rank), w ≠ some ⟨1, h1_lt⟩ →
            (SimpleDynkinType.B n).extCartanMatrix (some ⟨1, h1_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.B n).extCartanMatrix w →
            w = some ⟨2, h2_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => omega
          | some j =>
            have h1j : (⟨1, h1_lt⟩ : Fin (SimpleDynkinType.B n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_B_some_some n ⟨1, h1_lt⟩ j, if_neg h1j] at hadj
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, h0_lt⟩ := Fin.ext hj0
              rw [this] at hdegw; omega
            · by_cases hj2 : j.val = 2
              · exact congrArg some (Fin.ext hj2)
              · have ha : ¬ (1 + 1 = j.val) := by omega
                have hb : ¬ (j.val + 1 = 1) := by omega
                simp [ha, hb, hj0] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
      cases s with
      | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
          fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | B m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨hn3, h.2⟩⟩
      | C m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
      | D m =>
        exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
          fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨hn3, h.2⟩⟩
      | G2 =>
        obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
        exact absurd (hentry a b ▸ h3) (hext_ne_neg3 (f a) (f b) (hf_inj.ne hab))
      | F4 =>
        obtain ⟨a, b, hab, h2, _, hdeg_b⟩ := hwitness_F4 rfl
        have h1 := (hdeg_le b).trans (hext_neg2_deg1_right (f a) (f b) (hf_inj.ne hab) (by rw [hentry, h2]))
        omega
      | E6 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inl rfl)
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
      | E7 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inl rfl))
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
      | E8 =>
        obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inr rfl))
        exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
          (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
          (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
  | D n =>
    dsimp only [SimpleDynkinType.IsCanonical, SimpleDynkinType.rank] at ht hrank_le
    -- For `D n` (`n ≥ 4`): bad = `{2}`, torsion = `{2}`!
    -- Simply laced (rules out `B, C, G2, F4`) + no deg-≥3 vertex with 2 neighbors of deg ≥ 2 (rules out `E6, E7, E8`)!
    have h0_lt : 0 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h1_lt : 1 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have h2_lt : 2 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn4_lt : n - 4 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn3_lt : n - 3 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn2_lt : n - 2 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hn1_lt : n - 1 < (SimpleDynkinType.D n).rank := by dsimp [SimpleDynkinType.rank]; omega
    have hext_off : ∀ u v : Option (Fin (SimpleDynkinType.D n).rank), u ≠ v →
        (SimpleDynkinType.D n).extCartanMatrix u v = 0 ∨
        (SimpleDynkinType.D n).extCartanMatrix u v = -1 := by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact absurd rfl huv
        | some j => rw [extCartanMatrix_D_none_some ht j]; split_ifs <;> simp
      | some i =>
        cases v with
        | none => rw [extCartanMatrix_D_some_none ht i]; split_ifs <;> simp
        | some j =>
          have hij : i ≠ j := fun h => huv (congrArg some h)
          rw [extCartanMatrix_D_some_some ht i j, if_neg hij]; split_ifs <;> simp
    have hext_deg_leaf : ∀ u : Option (Fin (SimpleDynkinType.D n).rank),
        (u = none ∨ u = some ⟨0, h0_lt⟩ ∨
          u = some ⟨n - 2, hn2_lt⟩ ∨ u = some ⟨n - 1, hn1_lt⟩) →
        cartanDeg (SimpleDynkinType.D n).extCartanMatrix u ≤ 1 := by
      rintro u (rfl | rfl | rfl | rfl)
      · refine (cartanDeg_le_card_of_subset _ none {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none => exact absurd rfl hv
        | some j =>
          rw [extCartanMatrix_D_none_some ht j] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · simp [h1] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨0, h0_lt⟩) {some ⟨1, h1_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨0, h0_lt⟩] at hne; norm_num at hne
        | some j =>
          have hij : (⟨0, h0_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨0, h0_lt⟩ j, if_neg hij] at hne
          by_cases h1 : j.val = 1
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (0 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = 0 ∧ 0 + 2 < n) := by omega
            have hc : ¬ (0 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (0 + 2 = n ∨ 0 + 1 = n)) := by omega
            simp [ha, hb, hc, hd] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨n - 2, hn2_lt⟩) {some ⟨n - 3, hn3_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨n - 2, hn2_lt⟩] at hne
          have h1 : n - 2 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 2, hn2_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨n - 2, hn2_lt⟩ j, if_neg hij] at hne
          by_cases h1 : j.val = n - 3
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 2 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = n - 2 ∧ n - 2 + 2 < n) := by omega
            have hc : ¬ (n - 2 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (n - 2 + 2 = n ∨ n - 2 + 1 = n)) := by omega
            simp [ha, hb, hc, hd] at hne
      · refine (cartanDeg_le_card_of_subset (SimpleDynkinType.D n).extCartanMatrix
          (some ⟨n - 1, hn1_lt⟩) {some ⟨n - 3, hn3_lt⟩} ?_).trans (by simp)
        intro v hv hne
        cases v with
        | none =>
          rw [extCartanMatrix_D_some_none ht ⟨n - 1, hn1_lt⟩] at hne
          have h1 : n - 1 ≠ 1 := by omega
          simp [h1] at hne
        | some j =>
          have hij : (⟨n - 1, hn1_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
            fun h => hv (congrArg some h.symm)
          rw [extCartanMatrix_D_some_some ht ⟨n - 1, hn1_lt⟩ j, if_neg hij] at hne
          by_cases h1 : j.val = n - 3
          · simp only [Finset.mem_singleton, Option.some.injEq]; exact Fin.ext h1
          · have ha : ¬ (n - 1 + 1 = j.val ∧ j.val + 2 < n) := by omega
            have hb : ¬ (j.val + 1 = n - 1 ∧ n - 1 + 2 < n) := by omega
            have hc : ¬ (n - 1 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
            have hd : ¬ (j.val + 3 = n ∧ (n - 1 + 2 = n ∨ n - 1 + 1 = n)) := by omega
            simp [ha, hb, hc, hd] at hne
    have hext_no_E : ∀ v w₁ w₂ : Option (Fin (SimpleDynkinType.D n).rank),
        w₁ ≠ w₂ → w₁ ≠ v → w₂ ≠ v →
        (SimpleDynkinType.D n).extCartanMatrix v w₁ ≠ 0 →
        (SimpleDynkinType.D n).extCartanMatrix v w₂ ≠ 0 →
        3 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix v →
        2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w₁ →
        2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w₂ → False := by
      intro v w₁ w₂ hw12 hw1v hw2v hadj1 hadj2 hdegv hdeg1 hdeg2
      -- The ONLY vertices of `D̃_n` with degree ≥ 3 are `some 1` and `some (n - 3)`!
      have hv_branch : v = some ⟨1, h1_lt⟩ ∨ v = some ⟨n - 3, hn3_lt⟩ := by
        cases v with
        | none => have := hext_deg_leaf none (Or.inl rfl); omega
        | some i =>
          have hi : i.val < n := i.isLt
          by_cases hi1 : i.val = 1
          · exact Or.inl (congrArg some (Fin.ext hi1))
          · by_cases hin3 : i.val = n - 3
            · exact Or.inr (congrArg some (Fin.ext hin3))
            · exfalso
              have hle2 : cartanDeg (SimpleDynkinType.D n).extCartanMatrix (some i) ≤ 2 := by
                by_cases hi0 : i.val = 0
                · have : i = ⟨0, h0_lt⟩ := Fin.ext hi0
                  rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inl rfl))).trans (by omega)
                · by_cases hin2 : i.val = n - 2
                  · have : i = ⟨n - 2, hn2_lt⟩ := Fin.ext hin2
                    rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl)))).trans (by omega)
                  · by_cases hin1 : i.val = n - 1
                    · have : i = ⟨n - 1, hn1_lt⟩ := Fin.ext hin1
                      rw [this]; exact (hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl)))).trans (by omega)
                    · refine (cartanDeg_le_card_of_subset _ (some i)
                        {some ⟨i.val - 1, by dsimp [SimpleDynkinType.rank]; omega⟩,
                         some ⟨i.val + 1, by dsimp [SimpleDynkinType.rank]; omega⟩} ?_).trans Finset.card_le_two
                      intro u hu hne
                      cases u with
                      | none =>
                        rw [extCartanMatrix_D_some_none ht i] at hne; simp [hi1] at hne
                      | some j =>
                        have hij : i ≠ j := fun h => hu (congrArg some h.symm)
                        rw [extCartanMatrix_D_some_some ht i j, if_neg hij] at hne
                        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
                        by_cases h1 : i.val + 1 = j.val ∧ j.val + 2 < n
                        · exact Or.inr (Fin.ext h1.1.symm)
                        · by_cases h2 : j.val + 1 = i.val ∧ i.val + 2 < n
                          · exact Or.inl (Fin.ext (by dsimp; omega))
                          · have hc : ¬ (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                            have hd : ¬ (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) := by omega
                            simp [h1, h2, hc, hd] at hne
              omega
      rcases hv_branch with hv1 | hvn3
      · rw [hv1] at hw1v hw2v hadj1 hadj2
        -- `v = some 1`: every neighbor of `deg ≥ 2` must be `some 2` (and if `n = 4`, `some 2` has deg 1 too)!
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.D n).rank), w ≠ some ⟨1, h1_lt⟩ →
            (SimpleDynkinType.D n).extCartanMatrix (some ⟨1, h1_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w →
            w = some ⟨2, h2_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => have := hext_deg_leaf none (Or.inl rfl); omega
          | some j =>
            have h1j : (⟨1, h1_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_D_some_some ht ⟨1, h1_lt⟩ j, if_neg h1j] at hadj
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, h0_lt⟩ := Fin.ext hj0
              rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inl rfl)); omega
            · by_cases hjn2 : j.val = n - 2
              · have : j = ⟨n - 2, hn2_lt⟩ := Fin.ext hjn2
                rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl))); omega
              · by_cases hjn1 : j.val = n - 1
                · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
                  rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl))); omega
                · by_cases hj2 : j.val = 2
                  · exact congrArg some (Fin.ext hj2)
                  · have ha : ¬ (1 + 1 = j.val ∧ j.val + 2 < n) := by omega
                    have hb : ¬ (j.val + 1 = 1 ∧ 1 + 2 < n) := by omega
                    have hc : ¬ (1 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                    have hd : ¬ (j.val + 3 = n ∧ (1 + 2 = n ∨ 1 + 1 = n)) := by omega
                    simp [ha, hb, hc, hd, hj0] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
      · rw [hvn3] at hw1v hw2v hadj1 hadj2
        -- `v = some (n - 3)`: every neighbor of `deg ≥ 2` must be `some (n - 4)`!
        have hnbr : ∀ w : Option (Fin (SimpleDynkinType.D n).rank), w ≠ some ⟨n - 3, hn3_lt⟩ →
            (SimpleDynkinType.D n).extCartanMatrix (some ⟨n - 3, hn3_lt⟩) w ≠ 0 →
            2 ≤ cartanDeg (SimpleDynkinType.D n).extCartanMatrix w →
            w = some ⟨n - 4, hn4_lt⟩ := by
          intro w hwv hadj hdegw
          cases w with
          | none => have := hext_deg_leaf none (Or.inl rfl); omega
          | some j =>
            have h3j : (⟨n - 3, hn3_lt⟩ : Fin (SimpleDynkinType.D n).rank) ≠ j :=
              fun h => hwv (congrArg some h.symm)
            rw [extCartanMatrix_D_some_some ht ⟨n - 3, hn3_lt⟩ j, if_neg h3j] at hadj
            by_cases hjn2 : j.val = n - 2
            · have : j = ⟨n - 2, hn2_lt⟩ := Fin.ext hjn2
              rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inl rfl))); omega
            · by_cases hjn1 : j.val = n - 1
              · have : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
                rw [this] at hdegw; have := hext_deg_leaf _ (Or.inr (Or.inr (Or.inr rfl))); omega
              · by_cases hjn4 : j.val = n - 4
                · exact congrArg some (Fin.ext hjn4)
                · have ha : ¬ (n - 3 + 1 = j.val ∧ j.val + 2 < n) := by omega
                  have hb : ¬ (j.val + 1 = n - 3 ∧ n - 3 + 2 < n) := by omega
                  have hc : ¬ (n - 3 + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) := by omega
                  have hd : ¬ (j.val + 3 = n ∧ (n - 3 + 2 = n ∨ n - 3 + 1 = n)) := by omega
                  simp [ha, hb, hc, hd] at hadj
        exact hw12 ((hnbr w₁ hw1v hadj1 hdeg1).trans (hnbr w₂ hw2v hadj2 hdeg2).symm)
    cases s with
    | A m => exact ⟨fun _ h => by simp [SimpleDynkinType.IsBadPrime] at h,
        fun _ h => by simp [SimpleDynkinType.IsTorsionPrime] at h⟩
    | D m => exact ⟨fun p h => by simp [SimpleDynkinType.IsBadPrime] at h ⊢; exact h,
        fun p h => by simp [SimpleDynkinType.IsTorsionPrime] at h ⊢; exact ⟨ht, h.2⟩⟩
    | B m =>
      obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inl ⟨hs, rfl⟩)
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | C m =>
      obtain ⟨a, b, hab, h2⟩ := hwitness_BC m (Or.inr ⟨hs, rfl⟩)
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | G2 =>
      obtain ⟨a, b, hab, h3⟩ := hwitness_G2 rfl
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h3] at h; omega
    | F4 =>
      obtain ⟨a, b, hab, h2, _, _⟩ := hwitness_F4 rfl
      have h := hext_off (f a) (f b) (hf_inj.ne hab)
      rw [hentry a b, h2] at h; omega
    | E6 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inl rfl)
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
    | E7 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inl rfl))
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))
    | E8 =>
      obtain ⟨v, w₁, w₂, h12, h1v, h2v, ha1, ha2, hdv, hd1, hd2⟩ := hwitness_E (Or.inr (Or.inr rfl))
      exact False.elim (hext_no_E (f v) (f w₁) (f w₂) (hf_inj.ne h12) (hf_inj.ne h1v) (hf_inj.ne h2v)
        (by rw [hentry]; exact ha1) (by rw [hentry]; exact ha2)
        (hdv.trans (hdeg_le v)) (hd1.trans (hdeg_le w₁)) (hd2.trans (hdeg_le w₂)))

/-- Connect the Cartan matrix of every component of `leviBase b i` to `t.extCartanMatrix`. -/
lemma heredity_leviBase {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) [Subsingleton (Component b)]
    (C₀ : Component b) (i : b.support) (C' : Component (leviBase b i)) :
    (∀ p, (compDynkinType (leviBase b i) C').IsBadPrime p → (compDynkinType b C₀).IsBadPrime p) ∧
    (∀ p, (compDynkinType (leviBase b i) C').IsTorsionPrime p → (compDynkinType b C₀).IsTorsionPrime p) := by
  classical
  let t := compDynkinType b C₀
  let e := compEquiv b C₀
  let s := compDynkinType (leviBase b i) C'
  let e' := compEquiv (leviBase b i) C'
  have hmem_supp : ∀ a : Fin s.rank, (e' a).1.1.1 ∈ b.support := fun a => by
    have hu := (e' a).1.2
    simp only [leviBase, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨⟨j, _⟩, hj⟩ := hu
    have : j.1 = (e' a).1.1.1 := congrArg Subtype.val hj
    rw [← this]; exact j.2
  let f : Fin s.rank → Option (Fin t.rank) := fun a =>
    some (e.symm ⟨⟨(e' a).1.1.1, hmem_supp a⟩, Subsingleton.elim _ _⟩)
  have hf_inj : Function.Injective f := fun a₁ a₂ h => by
    have h1 := e.symm.injective (Option.some.inj h)
    have h2 : (e' a₁).1.1.1 = (e' a₂).1.1.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h1
    exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext h2)))
  have hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f := ⟨none, by rintro ⟨a, ha⟩; simp [f] at ha⟩
  have hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix := by
    ext a₁ a₂
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv (leviBase b i) C') a₁) a₂
    have h2 := congrFun (congrFun (compCartan_submatrix_compEquiv b C₀)
      (e.symm ⟨⟨(e' a₁).1.1.1, hmem_supp a₁⟩, Subsingleton.elim _ _⟩))
      (e.symm ⟨⟨(e' a₂).1.1.1, hmem_supp a₂⟩, Subsingleton.elim _ _⟩)
    simp only [Matrix.submatrix_apply, f, SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
    rw [← h2, ← h1]
    simp only [compCartan, Matrix.submatrix_apply, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def]
    change P.pairingIn ℤ (e (e.symm _)).1.1 (e (e.symm _)).1.1 =
      (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairingIn ℤ
        (e' a₁).1.1 (e' a₂).1.1
    rw [e.apply_symm_apply, e.apply_symm_apply]
    have hp1 : P.pairingIn ℤ (e' a₁).1.1.1 (e' a₂).1.1.1 = P.pairing (e' a₁).1.1.1 (e' a₂).1.1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    have hp2 : (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairingIn ℤ
          (e' a₁).1.1 (e' a₂).1.1 =
        (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).pairing
          (e' a₁).1.1 (e' a₂).1.1 :=
      (restrictSubsystem P (leviSubsystem b i) (isClosedSubsystem_leviSubsystem b i)).algebraMap_pairingIn ℤ _ _
    exact hp1.trans hp2.symm
  exact heredity_of_extCartan_submatrix (compDynkinType_isCanonical (leviBase b i) C')
    (compDynkinType_isCanonical b C₀) hf_inj hf_proper hmat

/-- Connect the Cartan matrix of every component of `extBase b C₀ i hci` to `t.extCartanMatrix`. -/
lemma heredity_extBase {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} [P.IsReduced] (b : P.Base) [Subsingleton (Component b)]
    (C₀ : Component b) (i : b.support) (hci : 2 ≤ rootCoeff b (highestRootOfComp b C₀) i)
    (C' : Component (extBase b C₀ i hci)) :
    (∀ p, (compDynkinType (extBase b C₀ i hci) C').IsBadPrime p → (compDynkinType b C₀).IsBadPrime p) ∧
    (∀ p, (compDynkinType (extBase b C₀ i hci) C').IsTorsionPrime p → (compDynkinType b C₀).IsTorsionPrime p) := by
  classical
  let t := compDynkinType b C₀
  let e := compEquiv b C₀
  let ht := compDynkinType_isCanonical b C₀
  let θ := highestRootOfComp b C₀
  let negθ := P.reflectionPerm θ θ
  let s := compDynkinType (extBase b C₀ i hci) C'
  let e' := compEquiv (extBase b C₀ i hci) C'
  have hmem_case : ∀ a : Fin s.rank,
      (e' a).1.1.1 = negθ ∨ ((e' a).1.1.1 ∈ b.support ∧ (e' a).1.1.1 ≠ i.1) := fun a => by
    have hu := (e' a).1.2
    simp only [extBase, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.ext_iff] at hu
    rcases hu with h | ⟨⟨j, hj_filt⟩, hj⟩
    · exact Or.inl h
    · have hne : j ≠ i := (Finset.mem_filter.mp hj_filt).2
      have hj' : j.1 = (e' a).1.1.1 := hj
      rw [← hj']; exact Or.inr ⟨j.2, fun h => hne (Subtype.ext h)⟩
  let f : Fin s.rank → Option (Fin t.rank) := fun a =>
    if h : (e' a).1.1.1 = negθ then none
    else some (e.symm ⟨⟨(e' a).1.1.1, ((hmem_case a).resolve_left h).1⟩, Subsingleton.elim _ _⟩)
  have hf_inj : Function.Injective f := fun a₁ a₂ h => by
    dsimp only [f] at h
    split_ifs at h with h1 h2
    · exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext (h1.trans h2.symm))))
    · have h3 := e.symm.injective (Option.some.inj h)
      have h4 : (e' a₁).1.1.1 = (e' a₂).1.1.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h3
      exact e'.injective (Subtype.ext (Subtype.ext (Subtype.ext h4)))
  have hf_proper : ∃ x : Option (Fin t.rank), x ∉ Set.range f := by
    refine ⟨some (e.symm ⟨i, Subsingleton.elim _ _⟩), ?_⟩
    rintro ⟨a, ha⟩
    dsimp only [f] at ha
    split_ifs at ha with h1
    have h3 := e.symm.injective (Option.some.inj ha)
    have h4 : (e' a).1.1.1 = i.1 := congrArg (fun x : compSupport b C₀ => x.1.1) h3
    exact ((hmem_case a).resolve_left h1).2 h4
  -- Key pairing formulas for `θ` against simple roots `e k`:
  have hC_eq : ∀ k₁ k₂ : Fin t.rank, P.pairing (e k₁).1.1 (e k₂).1.1 = t.cartanMatrix k₁ k₂ := fun k₁ k₂ => by
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv b C₀) k₁) k₂
    have hp : P.pairingIn ℤ (e k₁).1.1 (e k₂).1.1 = P.pairing (e k₁).1.1 (e k₂).1.1 :=
      P.algebraMap_pairingIn ℤ _ _
    rw [← hp]; exact h1
  have hsum_all : ∀ g : b.support → ℤ, ∑ l : b.support, g l = ∑ k : Fin t.rank, g (e k).1 := fun g => by
    symm
    exact Finset.sum_bij (fun k _ => (e k).1) (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => e.injective (Subtype.ext h))
      (fun l _ => ⟨e.symm ⟨l, Subsingleton.elim _ _⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  have hpair_k_θ : ∀ k : Fin t.rank,
      P.pairing (e k).1.1 θ = (t.cartanMatrix *ᵥ fun m => (t.highestCorootCoeff m : ℤ)) k := fun k => by
    rw [← RootPairing.root_coroot_eq_pairing, coroot_eq_sum_corootCoeff b θ, map_sum]
    simp only [map_zsmul, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_all (fun l => corootCoeff b θ l * P.pairing (e k).1.1 l.1)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(highestRootOfComp_coeffs_eq b C₀).1 m, hC_eq k m, mul_comm]
  have hpair_θ_k : ∀ k : Fin t.rank,
      P.pairing θ (e k).1.1 = (t.dualSymmetrizer k : ℤ) *
        (t.cartanMatrix *ᵥ fun m => (t.highestCorootCoeff m : ℤ)) k := fun k => by
    rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_rootCoeff b θ, map_sum, LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
    rw [hsum_all (fun l => rootCoeff b θ l * P.pairing l.1 (e k).1.1)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(highestRootOfComp_coeffs_eq b C₀).2 m, hC_eq m k,
      ← SimpleDynkinType.dualSymmetrizer_mul_highestCorootCoeff ht m, Nat.cast_mul]
    have hsym := SimpleDynkinType.dualSymmetrizer_mul_cartanMatrix_symm ht m k
    calc ((t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ)) * t.cartanMatrix m k
        = ((t.dualSymmetrizer m : ℤ) * t.cartanMatrix m k) * (t.highestCorootCoeff m : ℤ) := by ring
      _ = ((t.dualSymmetrizer k : ℤ) * t.cartanMatrix k m) * (t.highestCorootCoeff m : ℤ) := by rw [hsym]
      _ = (t.dualSymmetrizer k : ℤ) * (t.cartanMatrix k m * (t.highestCorootCoeff m : ℤ)) := by ring
  have hmat : t.extCartanMatrix.submatrix f f = s.cartanMatrix := by
    ext a₁ a₂
    have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv (extBase b C₀ i hci) C') a₁) a₂
    rw [← h1]
    simp only [Matrix.submatrix_apply, compCartan, RootPairing.Base.cartanMatrix,
      RootPairing.Base.cartanMatrixIn_def]
    have hp_rhs : (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).pairingIn ℤ
          (e' a₁).1.1 (e' a₂).1.1 = P.pairing (e' a₁).1.1.1 (e' a₂).1.1.1 :=
      (restrictSubsystem P (extSubsystem b C₀ i) (isClosedSubsystem_extSubsystem b C₀ i)).algebraMap_pairingIn ℤ _ _
    rw [hp_rhs]
    dsimp only [f]
    split_ifs with h₁ h₂ h₂
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₁, h₂, P.pairing_same]
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₁]
      have hroot_neg : P.pairing negθ (e' a₂).1.1.1 = -P.pairing θ (e' a₂).1.1.1 := by
        rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing]
        change P.toLinearMap (P.root (P.reflectionPerm θ θ)) _ = _
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg,
          LinearMap.neg_apply]
      rw [hroot_neg]
      let k₂ := e.symm ⟨⟨(e' a₂).1.1.1, ((hmem_case a₂).resolve_left h₂).1⟩, Subsingleton.elim _ _⟩
      have hk₂ : (e k₂).1.1 = (e' a₂).1.1.1 := by simp [k₂]
      change -(t.dualSymmetrizer k₂ : ℤ) * (t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) k₂ =
        -P.pairing θ (e' a₂).1.1.1
      rw [← hk₂, hpair_θ_k k₂]; ring
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      rw [h₂]
      have hcoroot_neg : P.pairing (e' a₁).1.1.1 negθ = -P.pairing (e' a₁).1.1.1 θ := by
        rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing]
        change P.toLinearMap _ (P.coroot (P.reflectionPerm θ θ)) = _
        rw [coroot_reflectionPerm_self, map_neg]
      rw [hcoroot_neg]
      let k₁ := e.symm ⟨⟨(e' a₁).1.1.1, ((hmem_case a₁).resolve_left h₁).1⟩, Subsingleton.elim _ _⟩
      have hk₁ : (e k₁).1.1 = (e' a₁).1.1.1 := by simp [k₁]
      change -(t.cartanMatrix *ᵥ fun k => (t.highestCorootCoeff k : ℤ)) k₁ = -P.pairing (e' a₁).1.1.1 θ
      rw [← hk₁, hpair_k_θ k₁]
    · simp only [SimpleDynkinType.extCartanMatrix, Matrix.of_apply]
      let k₁ := e.symm ⟨⟨(e' a₁).1.1.1, ((hmem_case a₁).resolve_left h₁).1⟩, Subsingleton.elim _ _⟩
      let k₂ := e.symm ⟨⟨(e' a₂).1.1.1, ((hmem_case a₂).resolve_left h₂).1⟩, Subsingleton.elim _ _⟩
      have hk₁ : (e k₁).1.1 = (e' a₁).1.1.1 := by simp [k₁]
      have hk₂ : (e k₂).1.1 = (e' a₂).1.1.1 := by simp [k₂]
      rw [← hC_eq k₁ k₂, hk₁, hk₂]
  exact heredity_of_extCartan_submatrix (compDynkinType_isCanonical (extBase b C₀ i hci) C')
    ht hf_inj hf_proper hmat

end ExtendedDynkinHeredity

/-! ### Part 5: Main Theorems — Good Primes, Herpel's Lemma, and Combinatorial Steinberg Theorem -/

section MainHerpelTheorems

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **Core inductive theorem (roots)**: if `p` is a good prime for `P` (not a bad prime for any
component of a base `b`), then for every closed subsystem `Ψ ⊆ ι`, `ℤΦ ⧸ ℤΨ` has no `p`-torsion! -/
theorem no_p_torsion_rootSpan_quot_of_not_isBadPrime
    {ι : Type*} [Finite ι] {P : RootDatum ι X Y} [P.IsReduced]
    (b : P.Base) {p : ℕ} (hp : p.Prime)
    (hgood : ∀ C : Component b, ¬ (compDynkinType b C).IsBadPrime p)
    {Ψ : Set ι} (hΨ : IsClosedSubsystem P Ψ)
    {x : X} (hx : x ∈ P.rootSpan ℤ) (hpx : p • x ∈ subsystemRootSpan P Ψ) :
    x ∈ subsystemRootSpan P Ψ := by
  classical
  -- Strong induction on `n = Nat.card ι`, quantifying over all `ι` (in the same universe)!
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
    haveI : P_C.IsReduced := isReduced_restrictSubsystem P' (compRoots b' C) (isClosedSubsystem_compRoots b' C)
    let b_C := compBase b' C
    haveI : Subsingleton (Component b_C) := subsingleton_component_compBase b' C
    let Ψ_C : Set (compRoots b' C) := {α | α.1 ∈ Ψ'}
    have hΨ_C : IsClosedSubsystem P_C Ψ_C :=
      { neg_mem := fun hi h => hΨ'.neg_mem hi h
        add_mem := fun hi hj h => hΨ'.add_mem hi hj h }
    -- If `Ψ_C = Set.univ`, trivial!
    by_cases huniv : Ψ_C = Set.univ
    · change xC ∈ subsystemRootSpan P_C Ψ_C
      rw [huniv]
      simpa [P_C, RootPairing.rootSpan, subsystemRootSpan] using hxC
    · -- Since `b_C` is irreducible and `Ψ_C` is proper, apply Borel–de Siebenthal!
      obtain ⟨j₀⟩ : Nonempty (compSupport b' C) := inferInstance
      obtain ⟨eC, _⟩ := compBase_support_equiv b' C
      let C₀ : Component b_C := Quotient.mk (cartanSetoid b_C) (eC j₀)
      obtain ⟨w, i, hlevi | ⟨hci, hext⟩⟩ := borel_de_siebenthal_containment b_C C₀ hΨ_C huniv
      · -- Case L: `weylImage w Ψ_C ⊆ leviSubsystem b_C i`!
        refine (no_p_torsion_rootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ xC hxC hpxC
        intro u hu hpu
        let L := leviSubsystem b_C i
        let hL := isClosedSubsystem_leviSubsystem b_C i
        let P_L := restrictSubsystem P_C L hL
        haveI : P_L.IsReduced := isReduced_restrictSubsystem P_C L hL
        have hsub : weylImage w Ψ_C ⊆ L := hlevi
        have hpu_L : p • u ∈ subsystemRootSpan P_C L := Submodule.span_mono (Set.image_mono hsub) hpu
        have hu_L : u ∈ subsystemRootSpan P_C L := no_torsion_levi_rootSpan b_C i hp.pos hu hpu_L
        -- `Nat.card L < n`!
        have hcard_L : Nat.card L < n := by
          have h1 : Nat.card L < Nat.card (compRoots b' C) := by
            letI : Fintype L := Fintype.ofFinite _
            letI : Fintype (compRoots b' C) := Fintype.ofFinite _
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
        -- Apply IH to `P_L` with base `leviBase b_C i` and closed subsystem `Ψ_L := {α : L | α.1 ∈ weylImage w Ψ_C}`!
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
          simp only [Set.mem_image, Ψ_L, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← rootSpan_restrictSubsystem P_C L hL] at hu_L
        exact ih (Nat.card L) hcard_L (leviBase b_C i) rfl hgood_L hΨ_L hu_L hpu
      · -- Case E: `weylImage w Ψ_C ⊆ extSubsystem b_C C₀ i` (`2 ≤ c_i`)!
        refine (no_p_torsion_rootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ xC hxC hpxC
        intro u hu hpu
        let E := extSubsystem b_C C₀ i
        let hE := isClosedSubsystem_extSubsystem b_C C₀ i
        let P_E := restrictSubsystem P_C E hE
        haveI : P_E.IsReduced := isReduced_restrictSubsystem P_C E hE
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
            letI : Fintype E := Fintype.ofFinite _
            letI : Fintype (compRoots b' C) := Fintype.ofFinite _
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
          simp only [Set.mem_image, Ψ_E, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← rootSpan_restrictSubsystem P_C E hE] at hu_E
        exact ih (Nat.card E) hcard_E (extBase b_C C₀ i hci) rfl hgood_E hΨ_E hu_E hpu

/-- **Core inductive theorem (coroots)**: if `p` is NOT a torsion prime of `Φ` (not a torsion prime
for any component of a base `b`), then for every closed subsystem `Ψ ⊆ ι`, `ℤΦ^∨ ⧸ ℤΨ^∨` has no
`p`-torsion! -/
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
    haveI : P_C.IsReduced := isReduced_restrictSubsystem P' (compRoots b' C) (isClosedSubsystem_compRoots b' C)
    let b_C := compBase b' C
    haveI : Subsingleton (Component b_C) := subsingleton_component_compBase b' C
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
      · -- Case L: `weylImage w Ψ_C ⊆ leviSubsystem b_C i`!
        refine (no_p_torsion_corootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ yC hyC hpyC
        intro u hu hpu
        let L := leviSubsystem b_C i
        let hL := isClosedSubsystem_leviSubsystem b_C i
        let P_L := restrictSubsystem P_C L hL
        haveI : P_L.IsReduced := isReduced_restrictSubsystem P_C L hL
        have hsub : weylImage w Ψ_C ⊆ L := hlevi
        have hpu_L : p • u ∈ subsystemCorootSpan P_C L := Submodule.span_mono (Set.image_mono hsub) hpu
        have hu_L : u ∈ subsystemCorootSpan P_C L := no_torsion_levi_corootSpan b_C i hp.pos hu hpu_L
        have hcard_L : Nat.card L < n := by
          have h1 : Nat.card L < Nat.card (compRoots b' C) := by
            letI : Fintype L := Fintype.ofFinite _
            letI : Fintype (compRoots b' C) := Fintype.ofFinite _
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
          simp only [Set.mem_image, Ψ_L, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← corootSpan_restrictSubsystem P_C L hL] at hu_L
        exact ih (Nat.card L) hcard_L (leviBase b_C i) rfl hntor_L hΨ_L hu_L hpu
      · -- Case E: `weylImage w Ψ_C ⊆ extSubsystem b_C C₀ i` (`2 ≤ c_i`)!
        refine (no_p_torsion_corootSpan_quot_weylImage_iff w Ψ_C).mpr ?_ yC hyC hpyC
        intro u hu hpu
        let E := extSubsystem b_C C₀ i
        let hE := isClosedSubsystem_extSubsystem b_C C₀ i
        let P_E := restrictSubsystem P_C E hE
        haveI : P_E.IsReduced := isReduced_restrictSubsystem P_C E hE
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
            letI : Fintype E := Fintype.ofFinite _
            letI : Fintype (compRoots b' C) := Fintype.ofFinite _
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
          simp only [Set.mem_image, Ψ_E, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
        rw [← hspan_eq] at hpu ⊢
        rw [← corootSpan_restrictSubsystem P_C E hE] at hu_E
        exact ih (Nat.card E) hcard_E (extBase b_C C₀ i hci) rfl hntor_E hΨ_E hu_E hpu

/-! #### Deliverable (1): Herpel's Lemma (abstract `RootDatum` and reductive-group forms) -/

/-- **Herpel's Lemma** (abstract `RootDatum`, character lattice):
If `p` is a very good prime for a finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)` (with `X` finite
rank over `ℤ`), then for EVERY closed subsystem `Ψ ⊆ Φ`, the quotient `X ⧸ ℤΨ` has no `p`-torsion! -/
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
  -- Step 1: `p • x ∈ ℤΨ ⊆ ℤΦ`, so by very-goodness on `X ⧸ ℤΦ`, `x ∈ ℤΦ`!
  have hx_rootSpan : x ∈ P.rootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero (p := P.rootSpan ℤ)]
    refine no_p_torsion_rootQuot_of_isVeryGood hp hvg (Submodule.Quotient.mk x) ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact subsystemRootSpan_le_rootSpan P Ψ hpx
  -- Step 2: since `p` is good, `ℤΦ ⧸ ℤΨ` has no `p`-torsion!
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  have hgood : ∀ C : Component b, ¬ (compDynkinType b C).IsBadPrime p := fun C hbad =>
    hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr hbad⟩
  exact no_p_torsion_rootSpan_quot_of_not_isBadPrime b hp hgood hΨ hx_rootSpan hpx

/-- **Herpel's Lemma (dual / cocharacter lattice)**:
If `p` is a very good prime for a finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)`, then for EVERY
closed subsystem `Ψ ⊆ Φ`, the quotient `Y ⧸ ℤΨ^∨` has no `p`-torsion! -/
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
  -- Step 1: `p • y ∈ ℤΨ^∨ ⊆ ℤΦ^∨`, so by very-goodness on `Y ⧸ ℤΦ^∨`, `y ∈ ℤΦ^∨`!
  have hy_corootSpan : y ∈ P.corootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero (p := P.corootSpan ℤ)]
    refine no_p_torsion_corootQuot_of_isVeryGood hp hvg (Submodule.Quotient.mk y) ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact subsystemCorootSpan_le_corootSpan P Ψ hpy
  -- Step 2: since `p` is very good (hence not a torsion prime of `Φ`), `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion!
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  have hntor : ∀ C : Component b, ¬ (compDynkinType b C).IsTorsionPrime p := fun C htor =>
    hvg.1 ⟨hp, b, C, (comp_isBadPrime_iff b C hp).mpr
      (SimpleDynkinType.isTorsionPrime_imp_isBadPrime _ _ htor)⟩
  exact no_p_torsion_corootSpan_quot_of_not_isTorsionPrime b hp hntor hΨ hy_corootSpan hpy

/-! #### Combinatorial Steinberg Characterization of Torsion Primes -/

/-- **Steinberg's combinatorial characterization of torsion primes of a `RootDatum P`**
(Steinberg 1975, Theorem 2.28):
For any finite reduced `RootDatum P = (X, Φ, Y, Φ^∨)` (with `X` finite rank over `ℤ`) and prime `p`,
`p` is NOT a torsion prime of `P` if and only if `Y ⧸ ℤΨ^∨` has no `p`-torsion for EVERY closed
subsystem `Ψ ⊆ Φ`! -/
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
    -- Step 1: `Y ⧸ ℤΦ^∨` has no `p`-torsion, so `y ∈ ℤΦ^∨`!
    have hy_corootSpan : y ∈ P.corootSpan ℤ := by
      rw [← Submodule.Quotient.mk_eq_zero (p := P.corootSpan ℤ)]
      by_contra hne
      apply hntor
      refine ⟨hp, Or.inr ⟨Submodule.Quotient.mk y, hne, ?_⟩⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact subsystemCorootSpan_le_corootSpan P Ψ hpy
    -- Step 2: `p` is not a torsion prime of `Φ`, so `ℤΦ^∨ ⧸ ℤΨ^∨` has no `p`-torsion!
    obtain ⟨b⟩ := nonempty_base_of_rootDatum P
    have hntor_comp : ∀ C : Component b, ¬ (compDynkinType b C).IsTorsionPrime p := fun C htor =>
      hntor ⟨hp, Or.inl ⟨hp, b, C, (comp_isTorsionPrime_iff b C hp).mpr htor⟩⟩
    exact no_p_torsion_corootSpan_quot_of_not_isTorsionPrime b hp hntor_comp hΨ hy_corootSpan hpy
  · intro hno htor
    rcases htor.2 with ⟨_, b, C, j, hj_dvd⟩ | ⟨q, hq0, hqp⟩
    · -- Construct the explicit closed subsystem `Ψ ⊆ ι`:
      -- `extSubsystem` on component `C` at vertex `j`, and all roots on other components!
      classical
      let P_C := restrictComponent b C
      haveI : P_C.IsReduced := isReduced_restrictSubsystem P (compRoots b C) (isClosedSubsystem_compRoots b C)
      let b_C := compBase b C
      haveI : Subsingleton (Component b_C) := subsingleton_component_compBase b C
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
            · -- Check `u` and `v`: if `u ∉ C`, then `rootCoeff b u j.1 = 0` (trivially divisible)!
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
      -- Show `c' := corootCoeff b θ j.1` satisfies `p ∣ c'`, `0 < c'`, and `∀ γ ∈ Ψ, c' ∣ corootCoeff b γ j.1`!
      let c' := corootCoeff b θ j.1
      have hc'_pos : 0 < c' := by
        have hpos_r : 0 < rootCoeff b θ j.1 :=
          rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
            (pairing_highestRootOfComp_nonneg b C) j
        letI : Fintype ι := Fintype.ofFinite ι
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
        letI : Fintype ι := Fintype.ofFinite ι
        rcases hγ with hne | hdvd
        · have hrel := rootForm_mul_corootCoeff b γ j.1
          rw [rootCoeff_eq_zero_of_comp_ne b (by rw [j.2]; exact Ne.symm hne), zero_mul] at hrel
          have hLγ : P.RootForm (P.root γ) (P.root γ) ≠ 0 := by
            obtain ⟨r, hr, hreq⟩ := (P.posRootForm ℤ).exists_pos_eq γ
            have : P.RootForm (P.root γ) (P.root γ) = r := by simpa [RootPairing.posRootForm] using hreq.symm
            omega
          rw [(mul_eq_zero.mp hrel).resolve_left hLγ]; exact dvd_zero _
        · -- Same `L_θ = d_m * L_γ` argument on component `C`!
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
            have hdm := SimpleDynkinType.dualSymmetrizer_mul_highestCorootCoeff (compDynkinType_isCanonical b C) m
            have hcm_pos : (0 : ℤ) < (t.highestCorootCoeff m : ℤ) := by
              have h1 : 0 < rootCoeff b θ (e m).1 :=
                rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C) (isPos_highestRootOfComp b C)
                  (pairing_highestRootOfComp_nonneg b C) (e m)
              have h3 : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
                exact_mod_cast hdm
              have hd : (0 : ℤ) < (t.dualSymmetrizer m : ℤ) := Nat.cast_pos.mpr (SimpleDynkinType.dualSymmetrizer_pos t m)
              nlinarith
            have hLθ_eq : P.RootForm (P.root θ) (P.root θ) =
                (t.dualSymmetrizer m : ℤ) * P.RootForm (P.root γ) (P.root γ) := by
              rw [hm_eq]; rw [hcoeff_r, hcoeff_c] at hrel_m
              have hdmZ : (t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ) = (t.highestRootCoeff m : ℤ) := by
                exact_mod_cast hdm
              have hmul : P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ) =
                  ((t.dualSymmetrizer m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1)) *
                    (t.highestCorootCoeff m : ℤ) := by
                calc P.RootForm (P.root θ) (P.root θ) * (t.highestCorootCoeff m : ℤ)
                    = (t.highestRootCoeff m : ℤ) * P.RootForm (P.root (e m).1.1) (P.root (e m).1.1) := hrel_m
                  _ = ((t.dualSymmetrizer m : ℤ) * (t.highestCorootCoeff m : ℤ)) *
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
            refine ⟨q * (t.dualSymmetrizer m : ℤ), ?_⟩
            have hmul : P.RootForm (P.root γ) (P.root γ) * corootCoeff b γ j.1 =
                P.RootForm (P.root γ) (P.root γ) * (c' * (q * (t.dualSymmetrizer m : ℤ))) := by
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
      -- Every element of `subsystemCorootSpan P Ψ` has `j`-th coordinate in `b.flip.toWeightBasisInt` divisible by `c'`!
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
          rw [this, map_add, Finsupp.add_apply]; exact dvd_add (ih1 hv1) (ih2 hv2)
        · intro r v₁ h1 ih1 hv'
          have hv1 : v₁ ∈ P.flip.rootSpan ℤ := subsystemCorootSpan_le_corootSpan P _ h1
          have : (⟨r • v₁, hv'⟩ : P.flip.rootSpan ℤ) = r • ⟨v₁, hv1⟩ := rfl
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (ih1 hv1) r
      -- Witness element `y₀ := (c' / p) • P.coroot j.1.1`: `p • y₀ = c' • P.coroot j.1.1 ∈ ℤΨ^∨`,
      -- while `y₀ ∉ ℤΨ^∨`!
      obtain ⟨k, hk⟩ := hj_dvd
      have hk_pos : 0 < k := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        nlinarith
      let y₀ : Y := k • P.coroot j.1.1
      have hpy₀_mem : p • y₀ ∈ subsystemCorootSpan P Ψ := by
        have heq_c' : p • y₀ = c' • P.coroot j.1.1 := by
          dsimp only [y₀]; rw [← natCast_zsmul, smul_smul, ← hk]
        rw [heq_c']
        -- Express `c' • P.coroot j.1.1 = P.coroot θ - ∑_{l ≠ j.1} corootCoeff b θ l • P.coroot l`!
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
        rw [h1, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
        change k * rootCoeff b.flip j'.1 j' = k
        rw [rootCoeff_of_mem_support]
        simp
      rw [hrepr_y₀] at hdiv_k
      have hle := Int.le_of_dvd hk_pos hdiv_k
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      nlinarith
    · -- `q : Y ⧸ P.corootSpan ℤ` is nonzero `p`-torsion, contradicting `hno Set.univ`!
      have huniv_closed : IsClosedSubsystem P Set.univ :=
        { neg_mem := fun _ _ => trivial, add_mem := fun _ _ _ => trivial }
      have hspan_univ : subsystemCorootSpan P Set.univ = P.corootSpan ℤ := by
        simp [subsystemCorootSpan, RootPairing.corootSpan, RootPairing.rootSpan]
      apply hq0
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (P.corootSpan ℤ) q
      rw [Submodule.Quotient.mk_eq_zero, ← hspan_univ, ← Submodule.Quotient.mk_eq_zero]
      refine hno Set.univ huniv_closed (Submodule.Quotient.mk y) ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hspan_univ]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hqp
      exact hqp

end MainHerpelTheorems

/-! ### Group-Level Statements of Herpel's Lemma for Connected Reductive Groups `(G, T)` -/

section ReductiveGroupHerpel

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- **Herpel's Lemma for a connected reductive group `(G, T)`**:
If `p` is a very good prime for `(G, T)`, then for every closed subsystem `Ψ ⊆ Φ(G, T)`,
the character-lattice quotient `X(T) ⧸ ℤΨ` has no `p`-torsion! -/
theorem herpel_lemma {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    {Ψ : Set (rootSet I hT.isTorus)}
    (hΨ : IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ)
    (q : CharLattice k I ⧸ subsystemRootSpan (reductiveRootDatum I hred hT) Ψ)
    (hq : p • q = 0) : q = 0 := by
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  letI := moduleFinite_charLattice I hT.isTorus
  exact herpel_lemma_rootDatum (reductiveRootDatum I hred hT) hp hvg hΨ q hq

/-- **Herpel's Lemma (cocharacter lattice) for a connected reductive group `(G, T)`**:
If `p` is a very good prime for `(G, T)`, then for every closed subsystem `Ψ ⊆ Φ(G, T)`,
the cocharacter-lattice quotient `Y(T) ⧸ ℤΨ^∨` has no `p`-torsion! -/
theorem herpel_lemma_coroot {p : ℕ} (hp : p.Prime)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    {Ψ : Set (rootSet I hT.isTorus)}
    (hΨ : IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ)
    (q : CocharLattice k I ⧸ subsystemCorootSpan (reductiveRootDatum I hred hT) Ψ)
    (hq : p • q = 0) : q = 0 := by
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  letI := moduleFinite_charLattice I hT.isTorus
  exact herpel_lemma_coroot_rootDatum (reductiveRootDatum I hred hT) hp hvg hΨ q hq

end ReductiveGroupHerpel

end GroupScheme
end AlgebraicGeometry
