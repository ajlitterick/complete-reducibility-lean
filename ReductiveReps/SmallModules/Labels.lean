/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Weights.ShortRootModule
import ReductiveReps.SmallModules.LabelData
import ReductiveReps.SmallModules.LabelledBase
import ReductiveReps.SmallModules.Reduction

/-!
# Linked weights in terms of labels

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)`. Weights are given by their labels,
with the data `D : IntVector.Dat` for the root system.

* `IntVector.IsOrbit`: the orbit of the highest weight of a small module, as a list of vectors, with its Gram matrix.
* `IsLabelled.exists_form`: the simple module whose highest weight has the given orbit has a nondegenerate trace form if `p` does not divide `2 T d`.
* `IsLabelled.dvd_sum`: the Casimir condition for linked weights.
* `IsLabelled.hwTwoMul`: a criterion for `HwTwoMul b p`. The number of weights of `L(lam)` is at least `B x` with `x = ⟨lam, θ^∨⟩`, and `L(mu)` has dimension at least `1`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic RootPairing

namespace IntVector

/-! ### Orbits -/

/-- The list `L` consists of the images of the dominant weight `w` under the Weyl group. A weight is found from its image under the reflection at its first negative label.
The Gram matrix of the coroots on `L` is a multiple of the invariant form, and the only dominant weights `≤ w` are `w` and possibly `0`. -/
structure IsOrbit (D : Dat) (r : ℕ) (w : List ℤ) (T : ℤ) (L : List (List ℤ)) : Prop where
  len : ∀ l ∈ L, l.length = r
  nodup : L.Nodup
  mem : w ∈ L
  pos : ∀ x ∈ w, 0 ≤ x
  top : ∀ l ∈ L, (∀ i : Fin r, 0 ≤ vec r l i) → l = w
  up : ∀ l ∈ L, ∀ i : Fin r, vec r l i < 0 → (∀ j < i, 0 ≤ vec r l j) → List.ofFn (vec r l - vec r l i • D.cart r i) ∈ L
  down : ∀ l ∈ L, ∀ i : Fin r, 0 < vec r l i → (∀ j < i, 0 ≤ (vec r l - vec r l i • D.cart r i) j) → List.ofFn (vec r l - vec r l i • D.cart r i) ∈ L
  ne : ∀ l ∈ L, ∃ i : Fin r, vec r l i ≠ 0
  dom : ∀ l ∈ doms D.m (wdot D.m w), Dat.leB D.d (D.up l) (D.up w) = true → l = w ∨ ∀ x ∈ l, x = 0
  gram : ∀ i j : Fin r, D.qq r i * (L.map fun l => vec r l i * vec r l j).sum = T * D.cart r i j

namespace IsOrbit

variable {D : Dat} {r : ℕ} {w : List ℤ} {T : ℤ} {L : List (List ℤ)} (h : IsOrbit D r w T L) (hD : D.Valid r)

include h hD

omit h in
/-- The height with respect to the simple roots increases under a reflection at a negative label. -/
theorem height_lt {v : Fin r → ℤ} {i : Fin r} (hv : v i < 0) : ∑ j, v j * ∑ l, D.G r j l < ∑ j, (v - v i • D.cart r i) j * ∑ l, D.G r j l := by
  rw [height_refl]
  have := mul_pos_of_neg_of_neg hv (neg_lt_zero.2 (hD.height i))
  linarith

omit h in
theorem refl_refl (v : Fin r → ℤ) (i : Fin r) : (v - v i • D.cart r i) i = -v i ∧ v - v i • D.cart r i - (v - v i • D.cart r i) i • D.cart r i = v := by
  have e : (v - v i • D.cart r i) i = -v i := by rw [Pi.sub_apply, Pi.smul_apply, hD.diag, smul_eq_mul]; ring
  exact ⟨e, by rw [e]; module⟩

omit h hD in
theorem first_neg {v : Fin r → ℤ} (hv : ¬ ∀ i, 0 ≤ v i) : ∃ i, v i < 0 ∧ ∀ j < i, 0 ≤ v j := by
  classical
  push Not at hv
  have hne : (Finset.univ.filter fun i => v i < 0).Nonempty := hv.imp fun i hi => by simpa using hi
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hcon
  exact absurd (Finset.min'_le _ j (by simpa using hcon)) (not_le.2 hj)

/-- An invariant finite set of weights whose only dominant elements are `w` and possibly `0` consists of the orbit of `w` and possibly `0`, and a property which is
invariant under reflections holds for the orbit if it holds for `w`. -/
theorem of_invariant {S : Finset (Fin r → ℤ)} (hS : ∀ v ∈ S, ∀ i, v - v i • D.cart r i ∈ S) (hw : ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = vec r w ∨ v = 0) (P : (Fin r → ℤ) → Prop)
    (hP : ∀ v ∈ S, ∀ i, P (v - v i • D.cart r i) → P v) (hPw : P (vec r w)) : ∀ v ∈ S, v ≠ 0 → List.ofFn v ∈ L ∧ P v := by
  classical
  by_contra! hcon
  obtain ⟨v0, h1, h2, h3⟩ := hcon
  let B := S.filter fun v => v ≠ 0 ∧ ¬ (List.ofFn v ∈ L ∧ P v)
  obtain ⟨v, hv, hmax⟩ := B.exists_max_image (fun v => ∑ j, v j * ∑ l, D.G r j l) ⟨v0, Finset.mem_filter.2 ⟨h1, h2, fun h => h3 h.1 h.2⟩⟩
  obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 hv
  by_cases hd : ∀ i, 0 ≤ v i
  · obtain rfl := (hw v a1 hd).resolve_right a2
    exact a3 ⟨by rw [ofFn_vec (h.len _ h.mem)]; exact h.mem, hPw⟩
  · obtain ⟨i, h4, h5⟩ := first_neg hd
    obtain ⟨e1, e2⟩ := refl_refl hD v i
    have h6 : v - v i • D.cart r i ∉ B := fun h6 => absurd (hmax _ h6) (not_le.2 (height_lt hD h4))
    have h7 : List.ofFn (v - v i • D.cart r i) ∈ L ∧ P (v - v i • D.cart r i) := by
      by_contra h7
      refine h6 (Finset.mem_filter.2 ⟨hS v a1 i, fun h8 => ?_, h7⟩)
      have := congrFun h8 i
      rw [e1, Pi.zero_apply] at this; omega
    refine a3 ⟨?_, hP v a1 i h7.2⟩
    have h8 := h.down _ h7.1 i
    rw [vec_ofFn, e2] at h8
    exact h8 (by rw [e1]; omega) h5

/-- The orbit is contained in each invariant set which contains `w`. -/
theorem subset {S : Finset (Fin r → ℤ)} (hS : ∀ v ∈ S, ∀ i, v - v i • D.cart r i ∈ S) (hw : vec r w ∈ S) : ∀ l ∈ L, vec r l ∈ S := by
  classical
  by_contra! hcon
  obtain ⟨l0, h1, h2⟩ := hcon
  obtain ⟨l, hl, hmax⟩ := (L.toFinset.filter fun l => vec r l ∉ S).exists_max_image (fun l => ∑ j, vec r l j * ∑ l, D.G r j l)
    ⟨l0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 h1, h2⟩⟩
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hl
  rw [List.mem_toFinset] at a1
  by_cases hd : ∀ i, 0 ≤ vec r l i
  · exact a2 (by rw [h.top l a1 hd]; exact hw)
  · obtain ⟨i, h4, h5⟩ := first_neg hd
    obtain ⟨e1, e2⟩ := refl_refl hD (vec r l) i
    have h6 := h.up l a1 i h4 h5
    by_cases h7 : vec r l - vec r l i • D.cart r i ∈ S
    · exact a2 (by have := hS _ h7 i; rwa [e2] at this)
    · have := hmax _ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 h6, by rwa [vec_ofFn]⟩)
      rw [vec_ofFn] at this
      exact absurd this (not_le.2 (height_lt hD h4))

/-- The Gram matrix of an orbit is invertible modulo `p`. -/
theorem det_ne_zero {k : Type*} [Field k] (hT : ((T * D.d : ℤ) : k) ≠ 0) :
    (Matrix.of fun i j : Fin r => (((L.map fun l => vec r l i * vec r l j).sum : ℤ) : k)).det ≠ 0 := by
  have h1 : (Matrix.of fun i j : Fin r => (((L.map fun l => vec r l i * vec r l j).sum : ℤ) : k)) * (Matrix.of fun i j : Fin r => ((D.G r i j * D.qq r j : ℤ) : k)) =
      ((T * D.d : ℤ) : k) • (1 : Matrix (Fin r) (Fin r) k) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.of_apply, ← Int.cast_mul, ← Int.cast_sum]
    rw [show (if i = j then (1 : k) else 0) = ((if i = j then 1 else 0 : ℤ) : k) by split <;> simp, ← Int.cast_mul]
    congr 1
    have h2 := hD.qpos i
    refine mul_left_cancel₀ h2.ne' ?_
    rw [Finset.mul_sum]
    have h3 : ∀ x : Fin r, D.qq r i * ((L.map fun l => vec r l i * vec r l x).sum * (D.G r x j * D.qq r j)) = T * D.qq r j * (D.cart r i x * D.G r x j) := fun x => by
      rw [← mul_assoc, h.gram]; ring
    rw [Finset.sum_congr rfl fun x _ => h3 x, ← Finset.mul_sum, hD.MG]
    split
    · rename_i hij; subst hij; ring
    · ring
  have h4 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h4
  exact left_ne_zero_of_mul (h4 ▸ pow_ne_zero _ hT)

end IsOrbit
end IntVector

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-! ### Labels -/

namespace IsLabelled

variable {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat} (h : IsLabelled b a D)

include h

theorem dominant_iff {x : CharLattice k I} : Dominant b x ↔ ∀ t, 0 ≤ lab hred hT a x t :=
  ⟨fun hx t => hx _ (h.mem t), fun hx i hi => by obtain ⟨t, rfl⟩ := (h.supp i).1 hi; exact hx t⟩

theorem sum_support {M : Type*} [AddCommMonoid M] (f : rootSet I hT.isTorus → M) : ∑ i ∈ b.support, f i = ∑ t, f (a t) := by
  classical
  have : b.support = Finset.univ.image a := by ext i; rw [h.supp, Finset.mem_image]; simp
  rw [this, Finset.sum_image fun x _ y _ hxy => h.inj hxy]

theorem card_support : b.support.card = r := by rw [Finset.card_eq_sum_ones, h.sum_support, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Sums of simple roots. -/
theorem exists_sum {x : CharLattice k I} (hx : x ∈ posCone b) : ∃ n : Fin r → ℕ, x = ∑ t, (n t : ℤ) • (a t).1 := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := (h.supp l).1 hl
    exact ⟨Pi.single t 1, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by rw [Pi.add_apply]; push_cast; module⟩

theorem lab_sum (n : Fin r → ℤ) : lab hred hT a (∑ t, n t • (a t).1) = ∑ t, n t • D.cart r t := by
  rw [map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, h.lab_simple]

/-- Saturated sets of weights are closed sets of labels. -/
theorem cartanClosed {S : Set (CharLattice k I)} (hS : (reductiveRootDatum I hred hT).IsSaturatedSet S) : CartanClosed (D.cart r) (lab hred hT a '' S) := by
  rintro _ ⟨x, hx, rfl⟩ t n hn
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    refine ⟨x - n • (a t).1, hS x hx (a t) n h2, ?_⟩
    rw [map_sub, map_nsmul, h.lab_simple, natCast_zsmul]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h2)
    have hneg := neg_mem_rootSet I hred hT (a t).2
    refine ⟨x - m • (-(a t).1), hS x hx ⟨_, hneg⟩ m ?_, ?_⟩
    · change (m : ℤ) ≤ cor hred hT (-(a t).1) x
      rw [IsShortFamily.cor_neg (a t).2, ← lab_apply]; omega
    · rw [map_sub, map_nsmul, map_neg, h.lab_simple, ← natCast_zsmul, ← hm]; module

/-- The labels of the weights of a module, if these are saturated. -/
theorem exists_finset [FiniteDimensional k V] (hS : (reductiveRootDatum I hred hT).IsSaturatedSet {μ | wt I ρ μ ≠ ⊥}) :
    ∃ S : Finset (Fin r → ℤ), CartanClosed (D.cart r) (S : Set (Fin r → ℤ)) ∧ S.card ≤ Module.finrank k V ∧ ∀ v, v ∈ S ↔ ∃ μ, wt I ρ μ ≠ ⊥ ∧ lab hred hT a μ = v := by
  classical
  have hfin : {μ | wt I ρ μ ≠ ⊥}.Finite := finite_weights hT ρ
  refine ⟨hfin.toFinset.image (lab hred hT a), ?_, ?_, fun v => ?_⟩
  · rw [Finset.coe_image, hfin.coe_toFinset]; exact h.cartanClosed hS
  · exact Finset.card_image_le.trans (card_le_finrank hT _ fun μ hμ => hfin.mem_toFinset.1 hμ)
  · simp only [Finset.mem_image, hfin.mem_toFinset, Set.mem_ofPred_eq]

/-! ### The trace form -/

/-- **A module with a nondegenerate trace form.** -/
theorem exists_form (hD : D.Valid r) (hss : IsSemisimpleGroup I hred hT) (hf : HasFundamental b) {w : List ℤ} {T : ℤ} {L : List (List ℤ)} (hL : IsOrbit D r w T L)
    (h2 : ((2 * T : ℤ) : k) ≠ 0) (hd : ((T * D.d : ℤ) : k) ≠ 0) :
    ∃ (m : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)) (hσ : IsRational σ), hσ.traceForm.Nondegenerate ∧
      ∀ t, D.qq r t * wtGram σ I (cor hred hT (a t).1) (cor hred hT (a t).1) = 2 * T := by
  classical
  have hinj := h.lab_injective hss
  -- the highest weight
  obtain ⟨ω, hω⟩ : ∃ ω, lab hred hT a ω = vec r w := by
    choose c hc using fun i : b.support => (h.supp i.1).1 i.2
    obtain ⟨ω, hω⟩ := hf fun i => vec r w (c i)
    refine ⟨ω, funext fun t => ?_⟩
    have := hω ⟨a t, h.mem t⟩
    rwa [show c ⟨a t, h.mem t⟩ = t from h.inj (hc ⟨a t, h.mem t⟩)] at this
  have hw0 : ∀ i, 0 ≤ vec r w i := fun i => by
    rw [vec, List.getD_eq_getElem _ _ (by rw [hL.len _ hL.mem]; exact i.2)]; exact hL.pos _ (List.getElem_mem _)
  obtain ⟨m, σ, hσ, hs, hl⟩ := (hasSimple_iff_dominant (b := b)).2 (h.dominant_iff.2 fun t => by rw [hω]; exact hw0 t : Dominant b ω)
  refine ⟨m, σ, hσ, ?_⟩
  have hfin : {μ | wt I σ μ ≠ ⊥}.Finite := finite_weights hT σ
  have hrefl : ∀ μ t, lab hred hT a (μ - cor hred hT (a t).1 μ • (a t).1) = lab hred hT a μ - lab hred hT a μ t • D.cart r t := fun μ t => by
    rw [map_sub, map_zsmul, h.lab_simple]; rfl
  let S := hfin.toFinset.image (lab hred hT a)
  have hmem : ∀ v, v ∈ S ↔ ∃ μ, wt I σ μ ≠ ⊥ ∧ lab hred hT a μ = v := fun v => by simp only [S, Finset.mem_image, hfin.mem_toFinset, Set.mem_ofPred_eq]
  have hS : ∀ v ∈ S, ∀ i, v - v i • D.cart r i ∈ S := fun v hv i => by
    obtain ⟨μ, h1, rfl⟩ := (hmem v).1 hv
    exact (hmem _).2 ⟨_, wt_refl_ne_bot hred hT (a i).2 h1, hrefl μ i⟩
  have hSw : vec r w ∈ S := (hmem _).2 ⟨ω, hl.ne_bot, hω⟩
  have hdom : ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = vec r w ∨ v = 0 := fun v hv h0 => by
    obtain ⟨μ, h1, rfl⟩ := (hmem v).1 hv
    obtain ⟨n, hn⟩ := h.exists_sum (hl.sub_mem μ h1)
    have h3 : vec r w - lab hred hT a μ = ∑ i, (n i : ℤ) • D.cart r i := by rw [← hω, ← map_sub, hn, h.lab_sum]
    have h4 := hD.sum_mm_le h3
    have hwo : List.ofFn (vec r w) = w := ofFn_vec (hL.len _ hL.mem)
    rcases hL.dom _ (hD.ofFn_mem_doms h0 (by rw [← hwo, hD.wdot_ofFn hw0]; exact h4)) (by rw [← hwo]; exact hD.leB_iff.2 ⟨n, h3⟩) with h5 | h5
    · left; rw [← h5, vec_ofFn]
    · right; funext i; exact h5 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  -- the weights and their multiplicities
  have key := hL.of_invariant hD hS hdom (fun v => ∀ μ, lab hred hT a μ = v → Module.finrank k (wt I σ μ) = 1) (fun v _ i hv μ hμ => by
    subst hμ
    have := hv _ (hrefl μ i)
    rwa [← (weylRootDatum I hred hT).s_smul (a i).2, finrank_wt_smul] at this) (fun μ hμ => by
    obtain rfl := hinj (hμ.trans hω.symm)
    exact finrank_wt_eq_one hσ hs hl 1 (one_smul _ _))
  have hsub := hL.subset hD hS hSw
  have hG : ∀ i j, wtGram σ I (cor hred hT (a i).1) (cor hred hT (a j).1) = (L.map fun l => vec r l i * vec r l j).sum := fun i j => by
    rw [wtGram_eq_sum hfin.toFinset (fun ν hν => hfin.mem_toFinset.2 hν)]
    have e1 : (L.map fun l => vec r l i * vec r l j).sum = ∑ v ∈ L.toFinset.image (vec r), v i * v j := by
      rw [Finset.sum_image fun x hx y hy hxy => ?_, List.sum_toFinset _ hL.nodup]
      rw [← ofFn_vec (hL.len x (List.mem_toFinset.1 hx)), hxy, ofFn_vec (hL.len y (List.mem_toFinset.1 hy))]
    rw [e1, ← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun ν => ν = 0), Finset.sum_eq_zero, zero_add]
    swap
    · intro ν hν; rw [(Finset.mem_filter.1 hν).2]; simp
    refine Finset.sum_bij (fun ν _ => lab hred hT a ν) (fun ν hν => ?_) (fun ν _ ν' _ e => hinj e) (fun v hv => ?_) (fun ν hν => ?_)
    · obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hν
      refine Finset.mem_image.2 ⟨List.ofFn (lab hred hT a ν), List.mem_toFinset.2 (key _ (Finset.mem_image_of_mem _ h1) fun h0 => h3 (hinj (h0.trans (map_zero _).symm))).1, ?_⟩
      exact vec_ofFn _
    · obtain ⟨l, hl', rfl⟩ := Finset.mem_image.1 hv
      rw [List.mem_toFinset] at hl'
      obtain ⟨μ, h1, h3⟩ := (hmem _).1 (hsub l hl')
      refine ⟨μ, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 h1, fun h0 => ?_⟩, h3⟩
      obtain ⟨i, hi⟩ := hL.ne l hl'
      exact hi (by rw [← h3, h0, map_zero]; rfl)
    · obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hν
      rw [(key _ (Finset.mem_image_of_mem _ h1) fun h0 => h3 (hinj (h0.trans (map_zero _).symm))).2 ν rfl, Nat.cast_one, one_mul]
      rfl
  have hN : ∀ t, D.qq r t * wtGram σ I (cor hred hT (a t).1) (cor hred hT (a t).1) = 2 * T := fun t => by rw [hG, hL.gram, hD.diag, mul_comm]
  refine ⟨nondegenerate_of_gram b hσ (fun t => cor hred hT (a t).1) ?_ ?_ fun i hi => ?_, hN⟩
  · rw [finrank_charLattice_of_hasFundamental hf hss, h.card_support, Fintype.card_fin]
  · simp only [hG]; exact hL.det_ne_zero hD hd
  · obtain ⟨t, rfl⟩ := (h.supp i).1 hi
    intro h0
    refine h2 ?_
    rw [← hN t, Int.cast_mul]
    exact mul_eq_zero_of_right _ h0

/-- **The Casimir condition for linked weights, in labels.** -/
theorem dvd_sum (hD : D.Valid r) (hss : IsSemisimpleGroup I hred hT) (hf : HasFundamental b) {w : List ℤ} {T : ℤ} {L : List (List ℤ)} (hL : IsOrbit D r w T L)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) (h2 : ¬ (p : ℤ) ∣ 2 * T * D.d) {mu lam : CharLattice k I} (hl : Linked b mu lam) {n : Fin r → ℕ}
    (hn : lam - mu = ∑ t, (n t : ℤ) • (a t).1) : (p : ℤ) ∣ ∑ t, n t * D.qq r t * (lab hred hT a lam t + lab hred hT a mu t + 2) := by
  have e : ∀ x : ℤ, ¬ (p : ℤ) ∣ x → (x : k) ≠ 0 := fun x hx h0 => hx ((CharP.intCast_eq_zero_iff k p x).1 h0)
  have h2' : ¬ (p : ℤ) ∣ 2 * T := fun h0 => h2 (h0.mul_right _)
  obtain ⟨m, σ, hσ, hnd, hN⟩ := h.exists_form hD hss hf hL (e _ h2') (e _ fun h0 => h2 (by rw [mul_assoc]; exact h0.mul_left 2))
  have h3 := hl.dvd_sum p hp2 hσ hnd (q := Function.extend a (D.qq r) 0) (N := 2 * T) (fun i hi => by
    obtain ⟨t, rfl⟩ := (h.supp i).1 hi
    rw [h.inj.extend_apply]; exact hN t) h2' (n := Function.extend a (fun t => (n t : ℤ)) 0) (by
    rw [h.sum_support, hn]; exact Finset.sum_congr rfl fun t _ => by rw [h.inj.extend_apply])
  rw [h.sum_support] at h3
  convert h3 using 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.inj.extend_apply, h.inj.extend_apply, map_add]; rfl

end IsLabelled

/-! ### The criterion -/

/-- **The criterion.** The prime `p` may divide `2 T d` (then there is no Casimir condition) if `2 p ≤ B x + 1` for all `x ≥ 1`. -/
theorem IsLabelled.hwTwoMul {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat} (h : IsLabelled b a D) (hD : D.Valid r)
    (hsc : IsSimplyConnected I hred hT) (hsub : Subsingleton (GroupRootComponent I hred hT)) (t0 : Fin r) {w : List ℤ} {T : ℤ} {L : List (List ℤ)}
    (hL : IsOrbit D r w T L) {B : ℕ → ℕ} (hB : D.Growth r B) {X N : ℕ} (hsmall : D.SmallPairs B X N) (hN : D.c * X ^ 2 + D.k * X < 2 * D.d * N)
    (hbig : ∀ x, X < x → D.c * x ^ 2 + D.k * x ≤ D.d * (B x + 1)) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (hbad : 5 ≤ p ∧ ¬ (p : ℤ) ∣ 2 * T * D.d ∨ ∀ x, 1 ≤ x → 2 * p ≤ B x + 1) : HwTwoMul b p := by
  intro n ε S lam mu v hε _ _ _ hm hl hr _ hne hlink
  have hQr : IsRational (ε.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) := hε.quot _ _
  have h2 := S.toSubmodule.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at h2
  have h1 : 1 ≤ Module.finrank k S.toSubmodule := by
    by_contra h0
    have h0' : Module.finrank k S.toSubmodule = 0 := by omega
    have : Subsingleton S.toSubmodule := Module.finrank_zero_iff.1 h0'
    exact hm.ne_bot (Submodule.eq_bot_of_subsingleton)
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have : Nonempty (rootSet I hT.isTorus) := ⟨a t0⟩
  obtain ⟨t, ht, hshort⟩ := exists_dominant_short b
  rcases lt_or_ge ((weylRootDatum I hred hT).coroot t.1 lam) p with hlt | hge
  swap
  · have := hl.two_mul_le_finrank_of_ge p hQr hr t.2 hge
    omega
  obtain ⟨Λ, c1, c2, c3⟩ := h.exists_finset (hl.isSaturatedSet_of_lt p hQr (fun i j => Subsingleton.elim _ _) ht hshort hlt)
  have hinj := h.lab_injective hsc.isSemisimpleGroup
  have d1 := h.dominant_iff.1 hlink.dominant_left
  have d2 := h.dominant_iff.1 hlink.dominant_right
  obtain ⟨m, hn⟩ := h.exists_sum hlink.sub_mem
  have hn' : lab hred hT a lam - lab hred hT a mu = ∑ i, (m i : ℤ) • D.cart r i := by rw [← map_sub, hn, h.lab_sum]
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (d2 i) :
    0 ≤ ∑ i, (D.mm r i : ℤ) * lab hred hT a lam i)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h3 := hD.sum_mm_le hn'
    rw [hx] at h3
    refine hne (hinj ?_)
    rw [hD.eq_zero_of_wdot d2 hx, hD.eq_zero_of_wdot d1 (le_antisymm h3 (Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (d1 i)))]
  have h3 := hB Λ c1 _ ((c3 _).2 ⟨lam, hl.ne_bot, rfl⟩) d2 (fun h0 => hx0 (by rw [h0] at hx; simpa using hx.symm)) x hx
  have h4 : 2 * p ≤ B x + 1 := by
    rcases hbad with ⟨h5, hb⟩ | hb
    · exact hD.two_mul_le hsmall hN hbig d2 d1 (fun h0 => hne (hinj h0)) hn' hp.1 h5
        (h.dvd_sum hD hsc.isSemisimpleGroup (.of_isSimplyConnected hsc) hL p hp2 hb hlink hn) hx
    · exact hb x (by omega)
  omega

/-! ### Small primes and binomial coefficients -/

/-- The only prime divisors of `2 ^ a * 3 ^ b * 5` are `2`, `3` and `5`. -/
theorem eq_five_of_dvd {p a b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : (p : ℤ) ∣ ((2 ^ a * 3 ^ b * 5 : ℕ) : ℤ)) : p = 5 := by
  rcases hp.dvd_mul.1 (Int.natCast_dvd_natCast.1 h) with h | h
  · rcases hp.dvd_mul.1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · exact le_antisymm (Nat.le_of_dvd (by norm_num) h) h5

theorem not_dvd_of_five_le {p a b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ (p : ℤ) ∣ ((2 ^ a * 3 ^ b : ℕ) : ℤ) := fun h => by
  rcases hp.dvd_mul.1 (Int.natCast_dvd_natCast.1 h) with h | h
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega

theorem eq_three_or_five_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p = 3 ∨ 5 ≤ p := by
  have := hp.two_le
  rcases Nat.lt_or_ge p 5 with h | h
  · interval_cases p
    · exact absurd rfl h2
    · exact .inl rfl
    · exact absurd hp (by decide)
  · exact .inr h

/-- `C(x + s, s) ≥ s + 1` for `x ≥ 1`. -/
theorem succ_le_choose {x s : ℕ} (hx : 1 ≤ x) : s + 1 ≤ (x + s).choose s := by
  have := Nat.choose_le_choose s (show 1 + s ≤ x + s by omega)
  rwa [add_comm 1 s, Nat.choose_succ_self_right] at this

end GroupScheme
end AlgebraicGeometry
