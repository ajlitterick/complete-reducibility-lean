/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Orbits
import ReductiveReps.Weights.SignedPerm
import ReductiveReps.Weights.Forms
import ReductiveReps.Weights.TypeB3

/-!
# Modules with alternating forms for groups of type `B_r` and `G_2`

Let `G` be a semisimple group in characteristic not two and let `n ∈ N_G(T)(k)` act as `-1` on the characters of `T`, so that `z = n ^ 2` is central with
`z ^ 2 = 1`. Let `V` be a rational module with a nondegenerate invariant alternating form, and suppose that all rational modules of dimension less than `b`
are semisimple (`AllSS`).

* `sq_apply_of_torusVal`: `z` acts on `V` trivially if all characters take the value `1` at `z`.
* `eigenSub`: the submodule on which `z` acts by a given sign; `minus_not_semisimple`: if `V` is not semisimple and `dim V < 2 b`, then the submodule for `-1` is not
  semisimple.
* `isSemisimple_of_B_large`: for type `B_r`, `r ≥ 3`, a module whose weights have nonzero coordinates and whose dimension is less than `r 2 ^ r` is semisimple.
* `two_mul_le_of_G2`, `two_mul_le_of_B3`, `two_mul_le_of_B`: `dim V ≥ 2 b` if `V` is not semisimple, for the types `G_2`, `B_3`, and `B_r` with
  `2 b ≤ r 2 ^ r`.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals RootPairing.TypeB ClassicalRoots

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type v} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- Every finite-dimensional rational module of dimension less than `b` is semisimple. -/
def AllSS (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A] (b : ℕ) : Prop :=
  ∀ (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W] (σ : Representation k (WithConv (A →ₐ[k] k)) W), IsRational σ →
    Module.finrank k W < b → σ.IsSemisimpleRepresentation

-- Retain the original hypotheses on the coordinate algebra.
theorem AllSS.subquot {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {V : Type v} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    [FiniteDimensional k V] {b : ℕ} (hb : AllSS.{u, v} k A b) (hρ : IsRational ρ) (X Y : Subrepresentation ρ) (_ : X ≤ Y)
    (h : ¬ (subquotRep X Y).IsSemisimpleRepresentation) : b ≤ Module.finrank k (Subquot X Y) := by
  by_contra h1
  exact h (hb _ _ (isRational_subquot hρ X Y) (not_le.1 h1))

include hT in
theorem sq_apply_of_torusVal [FiniteDimensional k V] (hρ : IsRational ρ) (z : torusPts (k := k) I) (h : ∀ μ : CharLattice k I, torusVal μ z = 1) (v : V) :
    ρ z.1 v = v := by
  have h6 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
  induction h6 using Submodule.iSup_induction' with
  | mem ν x hx =>
    have h1 := hx z.1 (kills_torusPts z)
    rw [← torusVal_apply, h, one_smul] at h1; exact h1
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb]

/-- The submodule on which the central element `z` acts as the scalar `c`. -/
noncomputable def eigenSub (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (z : WithConv (A →ₐ[k] k)) (hz : ∀ g, g * z = z * g) (c : k) : Subrepresentation ρ where
  toSubmodule := LinearMap.ker (ρ z - c • LinearMap.id)
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    rw [← mul_apply_eq_comp, ← map_mul, ← hz, map_mul, mul_apply_eq_comp, hv, map_smul]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem mem_eigenSub {z : WithConv (A →ₐ[k] k)} {hz : ∀ g, g * z = z * g} {c : k} {v : V} : v ∈ (eigenSub ρ z hz c).toSubmodule ↔ ρ z v = c • v := by
  change v ∈ LinearMap.ker (ρ z - c • LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- The action on a submodule. -/
noncomputable abbrev subRep (X : Subrepresentation ρ) : Representation k (WithConv (A →ₐ[k] k)) X.toSubmodule :=
  ρ.subrepresentation X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw

section Eigen

variable {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w) (h2 : (2 : k) ≠ 0) {z : WithConv (A →ₐ[k] k)}
  (hz : ∀ g, g * z = z * g) (hzz : ∀ v, ρ z (ρ z v) = v)

include h2 hzz in
omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem eigen_decomp (v : V) : ∃ a ∈ (eigenSub ρ z hz 1).toSubmodule, ∃ b ∈ (eigenSub ρ z hz (-1)).toSubmodule, a + b = v := by
  refine ⟨(2 : k)⁻¹ • (v + ρ z v), ?_, (2 : k)⁻¹ • (v - ρ z v), ?_, ?_⟩
  · rw [mem_eigenSub, map_smul, map_add, hzz, one_smul, add_comm]
  · rw [mem_eigenSub, map_smul, map_sub, hzz, smul_comm, neg_one_smul, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

include hinv h2 in
omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem eigen_orth {c d : k} (hcd : c * d = -1) {v w : V} (hv : v ∈ (eigenSub ρ z hz c).toSubmodule) (hw : w ∈ (eigenSub ρ z hz d).toSubmodule) : f v w = 0 := by
  have h1 := hinv z v w
  rw [mem_eigenSub.1 hv, mem_eigenSub.1 hw, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm d, hcd, neg_one_smul] at h1
  exact (mul_eq_zero.1 (by linear_combination -h1 : (2 : k) * _ = 0)).resolve_left h2

-- These eigenspace lemmas keep the public hypotheses on the field and coordinate algebra.
theorem eigen_nondegenerate {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {V : Type v} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w)
    (h2 : (2 : k) ≠ 0) {z : WithConv (A →ₐ[k] k)} (hz : ∀ g, g * z = z * g) (hzz : ∀ v, ρ z (ρ z v) = v)
    (halt : f.IsAlt) (hnd : f.Nondegenerate) {c : k} (hc : c = 1 ∨ c = -1) :
    (f.restrict (eigenSub ρ z hz c).toSubmodule).Nondegenerate := by
  have hl : ∀ x : (eigenSub ρ z hz c).toSubmodule, (∀ y : (eigenSub ρ z hz c).toSubmodule, f x y = 0) → x = 0 := fun x hx => by
    refine Subtype.ext (hnd.1 _ fun v => ?_)
    obtain ⟨a, ha, b, hb, rfl⟩ := eigen_decomp h2 hz hzz v
    rcases hc with rfl | rfl
    · rw [map_add, hx ⟨a, ha⟩, eigen_orth hinv h2 hz (by ring) x.2 hb, add_zero]
    · rw [map_add, hx ⟨b, hb⟩, eigen_orth hinv h2 hz (by ring) x.2 ha, add_zero]
  refine ⟨fun x hx => hl x hx, fun x hx => hl x fun y => ?_⟩
  rw [alt_swap halt, show f y x = 0 from hx y, neg_zero]

/-- If `z` has semisimple eigenspaces then the module is semisimple. -/
theorem isSemisimple_of_eigen {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {V : Type v} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    (h2 : (2 : k) ≠ 0) {z : WithConv (A →ₐ[k] k)} (hz : ∀ g, g * z = z * g) (hzz : ∀ v, ρ z (ρ z v) = v)
    (h1 : (subRep (eigenSub ρ z hz 1)).IsSemisimpleRepresentation) [FiniteDimensional k V]
    (h1' : (subRep (eigenSub ρ z hz (-1))).IsSemisimpleRepresentation) : ρ.IsSemisimpleRepresentation := by
  have key : ∀ X : Subrepresentation ρ, (subRep X).IsSemisimpleRepresentation → Compl ⊥ X := fun X h N _ hN => by
    obtain ⟨T, hT⟩ := h.exists_isCompl (⟨N.toSubmodule.comap X.toSubmodule.subtype, fun g w hw => N.apply_mem_toSubmodule g hw⟩ : Subrepresentation (subRep X))
    refine ⟨⟨T.toSubmodule.map X.toSubmodule.subtype, ?_⟩, ?_, ?_⟩
    · rintro g _ ⟨w, hw, rfl⟩
      exact ⟨_, T.apply_mem_toSubmodule g hw, rfl⟩
    · refine le_antisymm (fun v hv => ?_) bot_le
      obtain ⟨hv, ⟨w, hw, rfl⟩⟩ := hv
      have h3 : w ∈ (⟨N.toSubmodule.comap X.toSubmodule.subtype, fun g w hw => N.apply_mem_toSubmodule g hw⟩ : Subrepresentation (subRep X)) ⊓ T := ⟨hv, hw⟩
      rw [hT.inf_eq_bot] at h3
      have h4 : w = 0 := (Submodule.mem_bot k).1 h3
      rw [h4]; exact (Submodule.mem_bot k).2 rfl
    · refine le_antisymm (sup_le hN ?_) fun v hv => ?_
      · rintro _ ⟨w, -, rfl⟩; exact w.2
      · have h3 : (⟨v, hv⟩ : X.toSubmodule) ∈ (⟨N.toSubmodule.comap X.toSubmodule.subtype, fun g w hw => N.apply_mem_toSubmodule g hw⟩ : Subrepresentation (subRep X)) ⊔ T := by
          rw [hT.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
        have h4 : (a : V) + b = v := congrArg Subtype.val hab
        rw [← h4]
        exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have h3 : eigenSub ρ z hz 1 ⊔ eigenSub ρ z hz (-1) = ⊤ := by
    refine le_antisymm le_top fun v _ => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := eigen_decomp h2 hz hzz v
    exact Submodule.add_mem_sup ha hb
  exact isSemisimple_of_compl (h3 ▸ (key _ h1).sup bot_le bot_le (key _ h1'))

end Eigen

section Alternating

variable [FiniteDimensional k V] {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w) (h2 : (2 : k) ≠ 0) (halt : f.IsAlt)
  (hnd : f.Nondegenerate) (hρ : IsRational ρ) {n : normaliserPoints k I} (hn : ActsAsNeg n) {b : ℕ} (hb : AllSS.{u, v} k A b)
include hred hT hinv h2 halt hnd hρ hb

theorem two_mul_le_of_trivial (hz : ∀ μ : CharLattice k I, torusVal μ ⟨_, sq_mem_of_neg hred hT hn⟩ = 1) (hss : ¬ ρ.IsSemisimpleRepresentation) :
    2 * b ≤ Module.finrank k V :=
  two_mul_le_finrank_of_isAlt hred hT hinv hnd h2 halt hρ hn (sq_apply_of_torusVal hT hρ ⟨_, sq_mem_of_neg hred hT hn⟩ hz) (hb.subquot hρ) hss

theorem two_mul_le_of_G2 (hG : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT .G2) (hss : ¬ ρ.IsSemisimpleRepresentation) :
    2 * b ≤ Module.finrank k V := by
  obtain ⟨n, hn⟩ := exists_actsAsNeg_G2 hred hT hG ht
  exact two_mul_le_of_trivial hred hT hinv h2 halt hnd hρ hn hb (torusVal_sq_G2 hred hT hG ht hn) hss

theorem two_mul_le_of_B3 (hG : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT (.B 3)) (hss : ¬ ρ.IsSemisimpleRepresentation) :
    2 * b ≤ Module.finrank k V := by
  obtain ⟨c, α, h⟩ := exists_isTypeB hred hT hG (n := 2) ht
  obtain ⟨n, hn⟩ := exists_actsAsNeg_B hred hT h
  exact two_mul_le_of_trivial hred hT hinv h2 halt hnd hρ hn hb (torusVal_sq_B3 hred hT h hn) hss

include hn in
omit hinv h2 halt hnd hb in
theorem sq_sq_apply (v : V) : ρ (n.1 * n.1) (ρ (n.1 * n.1) v) = v := by
  have hz := sq_mem_of_neg hred hT hn
  have h1 := sq_apply_of_torusVal hT hρ (⟨_, hz⟩ * ⟨_, hz⟩ : torusPts (k := k) I) (fun μ => by rw [map_mul]; exact torusVal_sq_mul_self hred hT hn μ) v
  rw [← mul_apply_eq_comp, ← map_mul]
  exact h1

/-- If `V` is not semisimple and `dim V < 2 b`, then the submodule on which `z` acts as `-1` is not semisimple. -/
theorem minus_not_semisimple (hss : ¬ ρ.IsSemisimpleRepresentation) (hdim : Module.finrank k V < 2 * b) :
    ¬ (subRep (eigenSub ρ (n.1 * n.1) (sq_central hred hT hn) (-1))).IsSemisimpleRepresentation := fun h => by
  have hzz := sq_sq_apply hred hT hρ hn
  refine hss (isSemisimple_of_eigen h2 (sq_central hred hT hn) hzz ?_ h)
  by_contra h1
  have h3 := two_mul_le_finrank_of_isAlt (ρ := subRep (eigenSub ρ (n.1 * n.1) (sq_central hred hT hn) 1)) hred hT
    (f := f.restrict (eigenSub ρ (n.1 * n.1) (sq_central hred hT hn) 1).toSubmodule) (fun g v w => hinv g v w)
    (eigen_nondegenerate hinv h2 (sq_central hred hT hn) hzz halt hnd (.inl rfl)) h2 (fun v => halt v) (hρ.sub _ _) hn
    (fun v => Subtype.ext ((mem_eigenSub.1 v.2).trans (one_smul k _))) (hb.subquot (hρ.sub _ _)) h1
  have h4 := Submodule.finrank_le (eigenSub ρ (n.1 * n.1) (sq_central hred hT hn) 1).toSubmodule
  omega

end Alternating

section TypeB

variable {n : ℕ} {c : (reductiveRootDatum I hred hT).Base} {α : Fin (n + 1) → rootSet I hT.isTorus}
  (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) c α)
include h

/-- The weights of a module on which `z` acts as `-1` have odd coordinates. -/
theorem odd_of_minus [FiniteDimensional k V] {m : normaliserPoints k I} (hm : ActsAsNeg m) (h2 : (2 : k) ≠ 0) (hz : ∀ v, ρ (m.1 * m.1) v = -v)
    {μ : CharLattice k I} (hμ : wt I ρ μ ≠ ⊥) (i : Fin (n + 1)) : ¬ (2 : ℤ) ∣ coord (reductiveRootDatum I hred hT) α μ i := fun hi => by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  have h1 := torusVal_sq_of_even hred hT h hm (x := μ) fun j => by
    have := coord_parity (P := reductiveRootDatum I hred hT) (α := α) μ j i
    have := dvd_add this hi
    rwa [sub_add_cancel] at this
  obtain ⟨v, hv, hv0⟩ := (wt I ρ μ).ne_bot_iff.1 hμ
  have h3 := hv _ (kills_torusPts ⟨_, sq_mem_of_neg hred hT hm⟩)
  rw [← torusVal_apply, h1, one_smul, hz] at h3
  have h4 : (2 : k) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h3]; exact neg_add_cancel v
  exact hv0 ((smul_eq_zero.1 h4).resolve_left h2)

/-- The images of a weight under signed permutations are weights. -/
theorem exists_wt_sp [FiniteDimensional k V] {μ : CharLattice k I} (hμ : wt I ρ μ ≠ ⊥) {s : Fin (n + 1) → ℤ} (hs : ∀ i, IsSign (s i)) (σ : Equiv.Perm (Fin (n + 1))) :
    ∃ w : WeylGroup k I, wt I ρ (w • μ) ≠ ⊥ ∧ coord (reductiveRootDatum I hred hT) α (w • μ) = sp s σ (coord (reductiveRootDatum I hred hT) α μ) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨w, hw⟩ := exists_smul_coord h hs σ
  exact ⟨w, wt_smul_ne_bot w hμ, hw μ⟩

-- The dimension bound does not use the type B witness h, but callers pass it explicitly.
set_option linter.unusedSectionVars false in
/-- A finite set of images of weights under `coord` has at most `dim V` elements. -/
theorem card_coord_le [FiniteDimensional k V] (S : Finset (Fin (n + 1) → ℤ)) (hS : ∀ y ∈ S, ∃ μ : CharLattice k I, wt I ρ μ ≠ ⊥ ∧
    coord (reductiveRootDatum I hred hT) α μ = y) : S.card ≤ Module.finrank k V := by
  classical
  choose! F hF1 hF2 using hS
  refine le_trans ?_ (card_le_finrank hT (ρ := ρ) (S.image F) fun μ hμ => ?_)
  · rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    rw [← hF2 a ha, ← hF2 b hb]
    exact congrArg _ hab
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hμ
    exact hF1 y hy

theorem isSemisimple_of_B_large [FiniteDimensional k V] (hρ : IsRational ρ) (hn : 2 ≤ n)
    (h0 : ∀ μ : CharLattice k I, wt I ρ μ ≠ ⊥ → ∀ i, coord (reductiveRootDatum I hred hT) α μ i ≠ 0)
    (hdim : Module.finrank k V < (n + 1) * 2 ^ (n + 1)) : ρ.IsSemisimpleRepresentation := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  -- the coordinates of a weight have the same absolute value
  have habs : ∀ μ : CharLattice k I, wt I ρ μ ≠ ⊥ → ∀ i j, |coord (reductiveRootDatum I hred hT) α μ i| = |coord (reductiveRootDatum I hred hT) α μ j| := fun μ hμ i j => by
    by_contra hij
    obtain ⟨S, hS1, hS2⟩ := exists_large_orbit (h0 μ hμ) hij
    have := card_coord_le hred hT h (ρ := ρ) S fun y hy => by
      obtain ⟨s, σ, hs, rfl⟩ := hS2 y hy
      obtain ⟨w, h1, h2⟩ := exists_wt_sp hred hT h hμ hs σ
      exact ⟨_, h1, h2⟩
    omega
  refine isSemisimple_of_orbits hred hT hρ fun μ β hβ m hμ hν => ?_
  -- some coordinate of the root is zero
  obtain ⟨v, hv, h1, -⟩ := coord_root h ⟨β, hβ⟩
  obtain ⟨i, hi⟩ : ∃ i, v i = 0 := by
    rcases mem_PhiB.1 hv with ⟨i, j, -, s, t, -, -, rfl⟩ | ⟨i, s, -, rfl⟩
    · obtain ⟨l, hl⟩ := ({i, j} : Finset (Fin (n + 1))).exists_mem_notMem_of_card_lt_card (t := Finset.univ) (by
        have := Finset.card_le_two (a := i) (b := j); simp; omega)
      simp at hl
      exact ⟨l, by simp [eps, hl.1, hl.2]⟩
    · obtain ⟨l, hl⟩ := ({i} : Finset (Fin (n + 1))).exists_mem_notMem_of_card_lt_card (t := Finset.univ) (by simp; omega)
      simp at hl
      exact ⟨l, by simp [eps, hl]⟩
  have h1' : coord (reductiveRootDatum I hred hT) α β = (2 : ℤ) • v := h1
  have h3 : coord (reductiveRootDatum I hred hT) α (μ + m • β) i = coord (reductiveRootDatum I hred hT) α μ i := by
    rw [map_add, map_nsmul, h1']; simp [hi]
  obtain ⟨s, hs, hsp⟩ := exists_sp_eq (c := |coord (reductiveRootDatum I hred hT) α μ i|) (fun j => habs μ hμ j i) (fun j => (habs _ hν j i).trans (by rw [h3]))
  obtain ⟨w, hw⟩ := exists_smul_coord h hs 1
  exact ⟨w, coord_injective h ((hw μ).trans hsp)⟩

/-- Type `B_r` with `r ≥ 3` and `2 b ≤ r 2 ^ r`. -/
theorem two_mul_le_of_B [FiniteDimensional k V] {f : LinearMap.BilinForm k V} (hinv : ∀ g v w, f (ρ g v) (ρ g w) = f v w) (h2 : (2 : k) ≠ 0) (halt : f.IsAlt)
    (hnd : f.Nondegenerate) (hρ : IsRational ρ) {b : ℕ} (hb : AllSS.{u, v} k A b) (hn : 2 ≤ n) (hbn : 2 * b ≤ (n + 1) * 2 ^ (n + 1))
    (hss : ¬ ρ.IsSemisimpleRepresentation) : 2 * b ≤ Module.finrank k V := by
  by_contra hdim
  rw [not_le] at hdim
  obtain ⟨m, hm⟩ := exists_actsAsNeg_B hred hT h
  refine minus_not_semisimple hred hT hinv h2 halt hnd hρ hm hb hss hdim ?_
  refine isSemisimple_of_B_large hred hT h (hρ.sub _ _) hn (fun μ hμ i h0 => ?_) ?_
  · refine odd_of_minus hred hT h hm h2 (fun v => Subtype.ext ?_) hμ i (by rw [h0]; exact dvd_zero _)
    exact (mem_eigenSub.1 v.2).trans (neg_one_smul k _)
  · have := Submodule.finrank_le (eigenSub ρ (m.1 * m.1) (sq_central hred hT hm) (-1)).toSubmodule
    omega

end TypeB

end GroupScheme
end AlgebraicGeometry
