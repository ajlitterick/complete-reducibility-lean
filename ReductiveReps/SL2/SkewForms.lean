/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Skew matrices for a symmetric or alternating form

Let `B` be an invertible matrix with `Bᵀ = ε B`, `ε = ±1`, and `b(x, y) = xᵀ B y`. A matrix `X` is skew if `Xᵀ B = - B X`.
* `SkewForm.sk B ε u v`: the skew matrix `w ↦ b(v, w) u - ε b(u, w) v`.
* `SkewForm.mem_of_hyperbolic`: a subspace of skew matrices which is an ideal in a large enough space of skew matrices, and which contains `∑ i, sk (u i) (v i)` for a hyperbolic
  family with at least three pairs, contains all skew matrices.
* `SkewForm.exists_dual`: a totally isotropic subspace has a totally isotropic dual.
-/

open Matrix

namespace SkewForm

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n k) (ε : k)

/-- The matrix of `w ↦ b(v, w) u - ε b(u, w) v`. -/
def sk (u v : n → k) : Matrix n n k := vecMulVec u (v ᵥ* B) - ε • vecMulVec v (u ᵥ* B)

/-- Skew matrices. -/
def IsSk (X : Matrix n n k) : Prop := Xᵀ * B = -(B * X)

/-- `sk` as a bilinear map. -/
def skL : (n → k) →ₗ[k] (n → k) →ₗ[k] Matrix n n k := LinearMap.mk₂ k (sk B ε)
  (fun a b c => by ext i j; simp [sk, vecMulVec_apply, add_vecMul]; ring)
  (fun a b c => by ext i j; simp [sk, vecMulVec_apply, smul_vecMul]; ring)
  (fun a b c => by ext i j; simp [sk, vecMulVec_apply, add_vecMul]; ring)
  (fun a b c => by ext i j; simp [sk, vecMulVec_apply, smul_vecMul]; ring)

variable {B ε}

omit [DecidableEq n] in
theorem sk_mulVec (u v w : n → k) : sk B ε u v *ᵥ w = (v ⬝ᵥ B *ᵥ w) • u - (ε * (u ⬝ᵥ B *ᵥ w)) • v := by
  rw [sk, sub_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec]
  ext i; simp; ring

omit [DecidableEq n] in
theorem lie_sk {X : Matrix n n k} (hX : IsSk B X) (u v : n → k) : X * sk B ε u v - sk B ε u v * X = sk B ε (X *ᵥ u) v + sk B ε u (X *ᵥ v) := by
  have h : ∀ v : n → k, (v ᵥ* B) ᵥ* X = -((X *ᵥ v) ᵥ* B) := fun v => by
    have h1 : B * X = -(Xᵀ * B) := by rw [hX, neg_neg]
    rw [vecMul_vecMul, h1, vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
  simp only [sk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, h]
  ext i j; simp [vecMulVec_apply]; ring

omit [DecidableEq n] in
theorem form_symm (hB : Bᵀ = ε • B) (x y : n → k) : y ⬝ᵥ B *ᵥ x = ε * (x ⬝ᵥ B *ᵥ y) := by
  rw [dotProduct_comm, ← vecMul_transpose, ← dotProduct_mulVec, hB, smul_mulVec, dotProduct_smul, smul_eq_mul]

section ideal
variable (h2 : (2 : k) ≠ 0) (hε : ε * ε = 1) (hB : Bᵀ = ε • B) {𝔤 K : Submodule k (Matrix n n k)} (hK : K ≤ 𝔤) (hsk : ∀ X ∈ 𝔤, IsSk B X)
  (hbr : ∀ X ∈ 𝔤, ∀ Y ∈ K, X * Y - Y * X ∈ K) (hc : ∀ u v, u ⬝ᵥ B *ᵥ u = 0 → u ⬝ᵥ B *ᵥ v = 0 → sk B ε u v ∈ 𝔤)
  {I : Type*} [Fintype I] [DecidableEq I] (hI : 3 ≤ Fintype.card I) {u v : I → n → k} (huu : ∀ i j, u i ⬝ᵥ B *ᵥ u j = 0) (hvv : ∀ i j, v i ⬝ᵥ B *ᵥ v j = 0)
  (huv : ∀ i j, u i ⬝ᵥ B *ᵥ v j = if i = j then 1 else 0) (hx : ∑ i, sk B ε (u i) (v i) ∈ K)
include h2 hε hB hK hsk hbr hc hI huu hvv huv hx

omit [DecidableEq n] in
theorem sk_mem (a c : n → k) : sk B ε a c ∈ K := by
  have hvu : ∀ i j, v i ⬝ᵥ B *ᵥ u j = if i = j then ε else 0 := fun i j => by
    rw [form_symm hB, huv]; by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hε0 : ε ≠ 0 := fun h => by rw [h, zero_mul] at hε; exact zero_ne_one hε
  set x := ∑ i, sk B ε (u i) (v i) with hxd
  have hxw : ∀ w, x *ᵥ w = ∑ i, ((v i ⬝ᵥ B *ᵥ w) • u i - (ε * (u i ⬝ᵥ B *ᵥ w)) • v i) := fun w => by
    rw [hxd, sum_mulVec]; exact Finset.sum_congr rfl fun i _ => sk_mulVec _ _ _
  have xu : ∀ j, x *ᵥ u j = ε • u j := fun j => by
    rw [hxw, Finset.sum_eq_single j (fun i _ hi => by rw [hvu, huu, ite_eq_right hi]; simp) (by simp), hvu, huu]; simp
  have xv : ∀ j, x *ᵥ v j = (-ε) • v j := fun j => by
    rw [hxw, Finset.sum_eq_single j (fun i _ hi => by rw [huv, hvv, ite_eq_right hi]; simp) (by simp), huv, hvv]; simp
  let Z : (n → k) → Prop := fun z => ∀ i, u i ⬝ᵥ B *ᵥ z = 0 ∧ v i ⬝ᵥ B *ᵥ z = 0
  have xz : ∀ z, Z z → x *ᵥ z = (0 : k) • z := fun z hz => by
    rw [hxw, zero_smul]; exact Finset.sum_eq_zero fun i _ => by rw [(hz i).1, (hz i).2]; simp
  have hanti : ∀ a c, sk B ε c a = (-ε) • sk B ε a c := fun a c => by
    simp only [sk, smul_sub, smul_smul, neg_mul, hε]; ext i j; simp; ring
  have flip : ∀ {a c}, sk B ε a c ∈ K → sk B ε c a ∈ K := fun h => by rw [hanti]; exact K.smul_mem _ h
  have hbr' : ∀ X ∈ K, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ K := fun X hX Y hY => by rw [← neg_sub]; exact K.neg_mem (hbr Y hY X hX)
  have eig : ∀ {a c : n → k} {α β : k}, x *ᵥ a = α • a → x *ᵥ c = β • c → α + β ≠ 0 → a ⬝ᵥ B *ᵥ a = 0 → a ⬝ᵥ B *ᵥ c = 0 → sk B ε a c ∈ K :=
    fun {a c α β} h3 h4 h5 h6 h7 => by
      have h8 := hbr' x hx _ (hc a c h6 h7)
      rw [lie_sk (hsk x (hK hx)), h3, h4] at h8
      change skL B ε (α • a) c + skL B ε a (β • c) ∈ K at h8
      rw [LinearMap.map_smul₂, map_smul, ← add_smul] at h8
      exact (K.smul_mem_iff h5).1 h8
  have h2ε : ε + ε ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hε0
  have h2ε' : -ε + -ε ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.2 h2ε
  have m11 : ∀ i j, sk B ε (u i) (u j) ∈ K := fun i j => eig (xu i) (xu j) h2ε (huu _ _) (huu _ _)
  have m22 : ∀ i j, sk B ε (v i) (v j) ∈ K := fun i j => eig (xv i) (xv j) h2ε' (hvv _ _) (hvv _ _)
  have m10 : ∀ i z, Z z → sk B ε (u i) z ∈ K := fun i z hz => eig (xu i) (xz z hz) (by rwa [add_zero]) (huu _ _) (hz i).1
  have m20 : ∀ i z, Z z → sk B ε (v i) z ∈ K := fun i z hz => eig (xv i) (xz z hz) (by rw [add_zero]; exact neg_ne_zero.2 hε0) (hvv _ _) (hz i).2
  -- brackets
  have br : ∀ a b c d, sk B ε a b ∈ K → sk B ε c d ∈ K → b ⬝ᵥ B *ᵥ c = 1 → a ⬝ᵥ B *ᵥ c = 0 → b ⬝ᵥ B *ᵥ d = 0 → sk B ε a d + (a ⬝ᵥ B *ᵥ d) • sk B ε b c ∈ K := by
    intro a b c d h3 h4 h5 h6 h7
    have h8 := hbr _ (hK h3) _ h4
    rw [lie_sk (hsk _ (hK h3)), sk_mulVec, sk_mulVec, h5, h6, h7] at h8
    simp only [mul_zero, zero_smul, one_smul, sub_zero, zero_sub] at h8
    have h9 : sk B ε c (-((ε * (a ⬝ᵥ B *ᵥ d)) • b)) = (a ⬝ᵥ B *ᵥ d) • sk B ε b c := by
      rw [← neg_smul]
      change skL B ε c (_ • b) = _
      rw [map_smul]
      change _ • sk B ε c b = _
      rw [hanti b c, smul_smul]
      congr 1; linear_combination (a ⬝ᵥ B *ᵥ d) * hε
    rwa [h9] at h8
  have hthird : ∀ i j : I, ∃ l, l ≠ i ∧ l ≠ j := fun i j => by
    by_contra! h
    have : (Finset.univ : Finset I) ⊆ {i, j} := fun l _ => by
      by_cases h' : l = i
      · simp [h']
      · simp [h l h']
    have h3 := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at h3; omega
  have m12' : ∀ i j l, l ≠ i → l ≠ j → sk B ε (u i) (v j) + (if i = j then (1 : k) else 0) • sk B ε (u l) (v l) ∈ K := fun i j l hi hj => by
    have := br (u i) (u l) (v l) (v j) (m11 _ _) (m22 _ _) (by simp [huv]) (by rw [huv, ite_eq_right hi.symm]) (by rw [huv, ite_eq_right hj])
    rwa [huv] at this
  have m12 : ∀ i j, sk B ε (u i) (v j) ∈ K := fun i j => by
    by_cases hij : i = j
    · subst hij
      obtain ⟨l, hl, -⟩ := hthird i i
      obtain ⟨m, hm, hm'⟩ := hthird i l
      have e1 := m12' i i l hl hl
      have e2 := m12' i i m hm hm
      have e3 := m12' l l m hm' hm'
      simp only [ite_true, one_smul] at e1 e2 e3
      refine (K.smul_mem_iff h2).1 ?_
      have : (2 : k) • sk B ε (u i) (v i) = (sk B ε (u i) (v i) + sk B ε (u l) (v l)) + (sk B ε (u i) (v i) + sk B ε (u m) (v m)) - (sk B ε (u l) (v l) + sk B ε (u m) (v m)) := by
        rw [two_smul]; abel
      rw [this]; exact K.sub_mem (K.add_mem e1 e2) e3
    · obtain ⟨l, hl, hl'⟩ := hthird i j
      have := m12' i j l hl hl'
      rwa [ite_eq_right hij, zero_smul, add_zero] at this
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have m00 : ∀ z z', Z z → Z z' → sk B ε z z' ∈ K := fun z z' hz hz' => by
    have := br z (u i₀) (v i₀) z' (flip (m10 _ _ hz)) (m20 _ _ hz') (by simp [huv]) (by rw [form_symm hB, (hz i₀).2, mul_zero]) (hz' i₀).1
    exact (K.add_mem_iff_left (K.smul_mem _ (m12 _ _))).1 this
  -- the vectors span
  have span : ∀ M : Submodule k (n → k), (∀ i, u i ∈ M) → (∀ i, v i ∈ M) → (∀ z, Z z → z ∈ M) → ∀ w, w ∈ M := fun M h3 h4 h5 w => by
    let y := ∑ i, ((ε * (v i ⬝ᵥ B *ᵥ w)) • u i + (u i ⬝ᵥ B *ᵥ w) • v i)
    have hy : y ∈ M := M.sum_mem fun i _ => M.add_mem (M.smul_mem _ (h3 i)) (M.smul_mem _ (h4 i))
    have hz : Z (w - y) := fun j => by
      have e : ∀ a : n → k, a ⬝ᵥ B *ᵥ y = ∑ i, ((ε * (v i ⬝ᵥ B *ᵥ w)) * (a ⬝ᵥ B *ᵥ u i) + (u i ⬝ᵥ B *ᵥ w) * (a ⬝ᵥ B *ᵥ v i)) := fun a => by
        simp only [y, mulVec_sum, dotProduct_sum, mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [mulVec_sub, dotProduct_sub, dotProduct_sub, e, e]
      constructor
      · rw [Finset.sum_eq_single j (fun i _ hi => by rw [huu, huv, ite_eq_right hi.symm]; ring) (by simp), huu, huv, ite_eq_left rfl]; ring
      · rw [Finset.sum_eq_single j (fun i _ hi => by rw [hvu, hvv, ite_eq_right hi.symm]; ring) (by simp), hvu, hvv, ite_eq_left rfl]
        linear_combination -(v j ⬝ᵥ B *ᵥ w) * hε
    have : w = (w - y) + y := by abel
    rw [this]; exact M.add_mem (h5 _ hz) hy
  have right : ∀ a, (∀ i, sk B ε a (u i) ∈ K) → (∀ i, sk B ε a (v i) ∈ K) → (∀ z, Z z → sk B ε a z ∈ K) → ∀ c, sk B ε a c ∈ K := fun a h3 h4 h5 =>
    span (K.comap (skL B ε a)) h3 h4 h5
  exact span (K.comap ((skL B ε).flip c)) (fun i => right _ (m11 i) (m12 i) (m10 i) c) (fun i => right _ (fun j => flip (m12 j i)) (m22 i) (m20 i) c)
    (fun z hz => right _ (fun i => flip (m10 i z hz)) (fun i => flip (m20 i z hz)) (fun z' hz' => m00 z z' hz hz') c) a

/-- **Ideals of skew matrices.** -/
theorem mem_of_hyperbolic (hu : IsUnit B.det) {X : Matrix n n k} (hX : IsSk B X) : X ∈ K := by
  have h3 : ∑ i, sk B ε (X *ᵥ Pi.single i 1) (B⁻¹ i) = (2 : k) • X := by
    have e1 : ∀ i, B⁻¹ i ᵥ* B = Pi.single i 1 := fun i => by
      have h4 : (B⁻¹ * B) i = (1 : Matrix n n k) i := by rw [nonsing_inv_mul _ hu]
      refine Eq.trans h4 (funext fun j => ?_)
      rw [Matrix.one_apply, Pi.single_apply]; simp only [eq_comm]
    have e2 : ∀ i, (X *ᵥ Pi.single i 1) ᵥ* B = -((B * X) i) := fun i => by
      rw [← vecMul_transpose, vecMul_vecMul, hX, vecMul_neg, single_one_vecMul]; rfl
    have e3 : (B⁻¹)ᵀ = ε • B⁻¹ := by
      rw [transpose_nonsing_inv, hB]
      refine inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hu, smul_smul, hε, one_smul]
    have e4 : ∑ i, vecMulVec (X *ᵥ Pi.single i 1) (Pi.single i 1) = X := by
      ext a b; rw [Matrix.sum_apply]; simp [vecMulVec_apply, Pi.single_apply]
    have e5 : ∑ i, vecMulVec (B⁻¹ i) ((B * X) i) = ε • X := by
      have : ∑ i, vecMulVec (B⁻¹ i) ((B * X) i) = (B⁻¹)ᵀ * (B * X) := by
        ext a b; rw [Matrix.sum_apply, Matrix.mul_apply]; rfl
      rw [this, e3, Matrix.smul_mul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    simp only [sk, e1, e2, vecMulVec_neg, smul_neg, sub_neg_eq_add]
    rw [Finset.sum_add_distrib, e4, ← Finset.smul_sum, e5, smul_smul, hε, one_smul, two_smul]
  refine (K.smul_mem_iff h2).1 ?_
  rw [← h3]
  exact K.sum_mem fun i _ => sk_mem h2 hε hB hK hsk hbr hc hI huu hvv huv hx _ _

end ideal

/-- A totally isotropic subspace has a totally isotropic dual. -/
theorem exists_dual (h2 : (2 : k) ≠ 0) (hε : ε * ε = 1) (hB : Bᵀ = ε • B) (hu : IsUnit B.det) {w : Type*} [Fintype w] [DecidableEq w] {P : Matrix n w k} {L : Matrix w n k}
    (hL : L * P = 1) (hP : Pᵀ * B * P = 0) : ∃ P' : Matrix n w k, Pᵀ * B * P' = 1 ∧ P'ᵀ * B * P' = 0 := by
  have tr : ∀ X Y : Matrix n w k, (Xᵀ * B * Y)ᵀ = ε • (Yᵀ * B * X) := fun X Y => by
    rw [transpose_mul, transpose_mul, transpose_transpose, hB, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  obtain ⟨Q, h3⟩ : ∃ Q : Matrix n w k, Pᵀ * B * Q = 1 := ⟨B⁻¹ * Lᵀ, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_nonsing_inv _ hu, Matrix.one_mul, ← transpose_mul, hL, transpose_one]⟩
  have h4 : Qᵀ * B * P = ε • 1 := by
    have := congrArg transpose h3
    rw [tr, transpose_one] at this
    rw [← this, smul_smul, hε, one_smul]
  obtain ⟨S, hS⟩ : ∃ S, S = Qᵀ * B * Q := ⟨_, rfl⟩
  have h5 : Sᵀ = ε • S := by rw [hS, tr]
  refine ⟨Q - P * ((ε * 2⁻¹) • S), ?_, ?_⟩
  · rw [Matrix.mul_sub, h3, ← Matrix.mul_assoc, hP, Matrix.zero_mul, sub_zero]
  · have e1 : ((ε * 2⁻¹) • S)ᵀ = (2⁻¹ : k) • S := by rw [transpose_smul, h5, smul_smul]; congr 1; linear_combination 2⁻¹ * hε
    rw [transpose_sub, transpose_mul, e1, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have e2 : Qᵀ * B * (P * ((ε * 2⁻¹) • S)) = (2⁻¹ : k) • S := by
      rw [← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.one_mul, smul_smul]; congr 1; linear_combination 2⁻¹ * hε
    have e3 : ((2⁻¹ : k) • S * Pᵀ) * B * Q = (2⁻¹ : k) • S := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, h3, Matrix.mul_one]
    have e4 : ((2⁻¹ : k) • S * Pᵀ) * B * (P * ((ε * 2⁻¹) • S)) = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc B, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hP, Matrix.zero_mul, Matrix.mul_zero]
    rw [e2, e3, e4, sub_zero, ← hS]
    change S - (2⁻¹ : k) • S - (2⁻¹ : k) • S = 0
    rw [sub_sub, ← add_smul, show (2⁻¹ : k) + 2⁻¹ = 1 by rw [← two_mul, mul_inv_cancel₀ h2], one_smul, sub_self]

end SkewForm
