/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.DatumPrimes

/-!
# The roots of a root datum of type `D₄` in coordinates

`P` is a reduced root datum with a base `b` of type `D₄`; the simple roots are indexed by `Fin 4`, the branch node of the Dynkin diagram being `1`.

* `D4Roots.mem_range_vec_iff`: the coordinate vectors of the roots are the 24 listed ones.
* `D4Roots.pairing_eq`: `⟨γ, δ^∨⟩` is the symmetric form `B` of the coordinate vectors.

The finite checks run over the explicit list of roots, by kernel evaluation.
-/

open Set

namespace AlgebraicGeometry
namespace GroupScheme

namespace D4Roots

/-! ### Coordinate vectors -/

/-- The bilinear form of the Cartan matrix of `D₄` on `ℤ⁴`. -/
def B (x y : Fin 4 → ℤ) : ℤ :=
  2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) -
    (x 0 * y 1 + x 1 * y 0 + (x 1 * y 2 + x 2 * y 1) + (x 1 * y 3 + x 3 * y 1))

/-- The coordinate vector of the simple root `α_l`. -/
def sg (l : Fin 4) : Fin 4 → ℤ := fun j => if j = l then 1 else 0

/-- The 12 positive roots of `D₄`. -/
def posList : List (Fin 4 → ℤ) :=
  [![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 1, 0, 0],
    ![0, 1, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 2, 1, 1]]

/-- The 24 roots of `D₄`. -/
def rootList : List (Fin 4 → ℤ) := posList ++ posList.map fun x => -x

lemma B_comm (x y : Fin 4 → ℤ) : B x y = B y x := by unfold B; ring

lemma B_comb (m n : ℤ) (x y z : Fin 4 → ℤ) : B (m • x + n • y) z = m * B x z + n * B y z := by
  simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma sg_mem : ∀ l, sg l ∈ rootList := by decide +kernel

private lemma neg_mem : ∀ x ∈ rootList, -x ∈ rootList := by decide +kernel

private lemma refl_mem : ∀ x ∈ rootList, ∀ l, x - B x (sg l) • sg l ∈ rootList := by
  decide +kernel

private lemma B_self : ∀ x ∈ rootList, B x x = 2 := by decide +kernel

private lemma pos_step : ∀ x ∈ posList, (∃ l, x = sg l) ∨
    ∃ l, x - sg l ∈ posList ∧ B (x - sg l) (sg l) = -1 := by decide +kernel

private lemma pos_sum : ∀ x ∈ posList, 0 ≤ ∑ j, x j := by decide +kernel

section Transport

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootDatum ι X Y} (b : P.Base) (e : Fin 4 ≃ b.support)

/-- The coordinate vector of a root for the indexing `e` of the simple roots. -/
noncomputable def vec (γ : ι) : Fin 4 → ℤ := fun j => rootCoeff b γ (e j)

/-- Expand a root in the basis indexed by `e`. The finiteness argument is
retained for compatibility with the original theorem. -/
lemma root_eq_sum_vec {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    {P : RootDatum ι X Y} (b : P.Base) (e : Fin 4 ≃ b.support) (γ : ι) :
    P.root γ = ∑ j, vec b e γ j • P.root (e j) := by
  rw [root_eq_sum_rootCoeff b γ]
  exact (Equiv.sum_comp e fun l => rootCoeff b γ l • P.root l).symm

lemma vec_unique {γ : ι} {x : Fin 4 → ℤ} (h : P.root γ = ∑ j, x j • P.root (e j)) :
    vec b e γ = x := by
  funext j
  have h1 := rootCoeff_unique b (i := γ) (f := fun l => x (e.symm l)) (by
    rw [h]
    refine Fintype.sum_equiv e _ _ fun l => ?_
    rw [Equiv.symm_apply_apply]) (e j)
  simpa [vec] using h1

lemma vec_injective : Function.Injective (vec b e) := fun γ δ h =>
  P.root.injective (by rw [root_eq_sum_vec b e γ, root_eq_sum_vec b e δ, h])

lemma vec_comb {γ δ ε : ι} {m n : ℤ} (h : P.root γ = m • P.root δ + n • P.root ε) :
    vec b e γ = m • vec b e δ + n • vec b e ε := by
  refine vec_unique b e ?_
  rw [h, root_eq_sum_vec b e δ, root_eq_sum_vec b e ε, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

lemma vec_add {γ δ ε : ι} (h : P.root γ = P.root δ + P.root ε) :
    vec b e γ = vec b e δ + vec b e ε := by
  simpa using vec_comb b e (m := 1) (n := 1) (by simpa using h)

lemma root_eq_add {γ δ ε : ι} (h : vec b e γ = vec b e δ + vec b e ε) :
    P.root γ = P.root δ + P.root ε := by
  rw [root_eq_sum_vec b e γ, root_eq_sum_vec b e δ, root_eq_sum_vec b e ε, h,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_smul]

lemma vec_neg {γ δ : ι} (h : P.root γ = -P.root δ) : vec b e γ = -vec b e δ := by
  simpa using vec_comb b e (m := -1) (n := 0) (ε := δ) (by simpa using h)

lemma vec_simple (l : Fin 4) : vec b e (e l) = sg l := by
  refine vec_unique b e ?_
  simp [sg, ite_smul]

variable (hC : b.cartanMatrix.submatrix e e = (SimpleDynkinType.D 4).cartanMatrix)
include hC

omit [Finite ι] in
lemma pairing_simple_simple (j l : Fin 4) : P.pairing (e j) (e l) = B (sg j) (sg l) := by
  have h1 : b.cartanMatrix (e j) (e l) = CartanMatrix.DBourbaki 4 j l := congrFun (congrFun hC j) l
  have h2 : P.pairing (e j) (e l) = CartanMatrix.DBourbaki 4 j l :=
    (P.algebraMap_pairingIn ℤ (e j : ι) (e l : ι)).symm.trans h1
  have key : ∀ q : Fin 4 × Fin 4, CartanMatrix.DBourbaki 4 q.1 q.2 = B (sg q.1) (sg q.2) := by
    decide +kernel
  rw [h2]; exact key (j, l)

lemma pairing_simple (γ : ι) (l : Fin 4) : P.pairing γ (e l) = B (vec b e γ) (sg l) := by
  have h : P.pairing γ (e l) = ∑ j, vec b e γ j * P.pairing (e j) (e l) := by
    rw [← RootPairing.root_coroot_eq_pairing, root_eq_sum_vec b e γ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, RootPairing.root_coroot_eq_pairing]
  rw [h]
  simp only [pairing_simple_simple b e hC, Fin.sum_univ_four]
  generalize vec b e γ = x
  fin_cases l <;> simp [B, sg] <;> ring

lemma vec_reflectionPerm (γ : ι) (l : Fin 4) :
    vec b e (P.reflectionPerm (e l) γ) = vec b e γ - B (vec b e γ) (sg l) • sg l := by
  have h : P.root (P.reflectionPerm (e l) γ) =
      (1 : ℤ) • P.root γ + (-P.pairing γ (e l)) • P.root (e l) := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root]; module
  rw [vec_comb b e h, vec_simple, pairing_simple b e hC]; module

variable [P.IsReduced]

lemma vec_mem (γ : ι) : vec b e γ ∈ rootList := by
  induction γ using b.induction_reflect with
  | h₀ γ ih =>
    rw [vec_neg b e (δ := γ) (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])]
    exact neg_mem _ ih
  | h₁ γ hγ =>
    obtain ⟨l, hl⟩ := e.surjective ⟨γ, hγ⟩
    have : γ = e l := by rw [hl]
    rw [this, vec_simple]; exact sg_mem l
  | h₂ γ δ ih hδ =>
    obtain ⟨l, hl⟩ := e.surjective ⟨δ, hδ⟩
    have : δ = e l := by rw [hl]
    rw [this, vec_reflectionPerm b e hC]; exact refl_mem _ ih l

omit [P.IsReduced] in
private lemma exists_vec_of_pos (N : ℕ) : ∀ x ∈ posList, ∑ j, x j ≤ N → ∃ γ, vec b e γ = x := by
  induction N with
  | zero =>
    intro x hx h
    have : ∀ x ∈ posList, 0 < ∑ j, x j := by decide +kernel
    exact absurd (this x hx) (not_lt.2 (by simpa using h))
  | succ N ih =>
    intro x hx h
    rcases pos_step x hx with ⟨l, rfl⟩ | ⟨l, hl, hB⟩
    · exact ⟨_, vec_simple b e l⟩
    · have hs : ∑ j, (x - sg l) j = ∑ j, x j - 1 := by simp [sg]
      obtain ⟨γ, hγ⟩ := ih _ hl (by rw [hs]; push_cast at h; omega)
      refine ⟨P.reflectionPerm (e l) γ, ?_⟩
      rw [vec_reflectionPerm b e hC, hγ, hB]; module

omit [P.IsReduced] in
lemma exists_vec {x : Fin 4 → ℤ} (hx : x ∈ rootList) : ∃ γ, vec b e γ = x := by
  have key : ∀ y ∈ posList, ∃ γ, vec b e γ = y := fun y hy =>
    exists_vec_of_pos b e hC (∑ j, y j).toNat y hy (Int.self_le_toNat _)
  rcases List.mem_append.1 hx with h | h
  · exact key x h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨γ, rfl⟩ := key y hy
    exact ⟨P.reflectionPerm γ γ, vec_neg b e (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self])⟩

/-- **The roots of `D₄` in coordinates.** -/
theorem mem_range_vec_iff {x : Fin 4 → ℤ} : x ∈ range (vec b e) ↔ x ∈ rootList :=
  ⟨by rintro ⟨γ, rfl⟩; exact vec_mem b e hC γ, exists_vec b e hC⟩

/-- `⟨γ, δ^∨⟩` in coordinates; in particular it is symmetric in `γ` and `δ`. -/
theorem pairing_eq (γ δ : ι) : P.pairing γ δ = B (vec b e γ) (vec b e δ) := by
  induction δ using b.induction_reflect generalizing γ with
  | h₀ δ ih =>
    rw [vec_neg b e (γ := P.reflectionPerm δ δ) (δ := δ) (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]),
      RootPairing.pairing_reflectionPerm_self_right, ih]
    simp only [B, Pi.neg_apply]; ring
  | h₁ δ hδ =>
    obtain ⟨l, hl⟩ := e.surjective ⟨δ, hδ⟩
    have : δ = e l := by rw [hl]
    rw [this, vec_simple, pairing_simple b e hC]
  | h₂ δ ε ih hε =>
    obtain ⟨l, hl⟩ := e.surjective ⟨ε, hε⟩
    have : ε = e l := by rw [hl]
    rw [this, RootPairing.pairing_reflectionPerm, ih, vec_reflectionPerm b e hC,
      vec_reflectionPerm b e hC]
    generalize vec b e γ = x
    generalize vec b e δ = y
    fin_cases l <;> simp [B, sg] <;> ring

end Transport

end D4Roots

end GroupScheme
end AlgebraicGeometry
