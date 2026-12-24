/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SmallModules.Labels

/-!
# Linked weights in type `F_4`

* `exists_hwTwoMul_F4`: `HwTwoMul b p` holds for some base `b` if `G` is simply connected of type `F_4` and `p ≠ 2`.

Let `v ≠ 0` be dominant with `x = ⟨v, θ^∨⟩`, for the highest short root `θ`. Then `x ≥ 2`, and with `a = ⌊x / 2⌋` a closed set of weights which contains `v` contains
`a θ`, so it has at least `(2 a ^ 2 + 2 a + 1) ^ 2` elements (`IntVector.F4Closed.card_ge`). This is larger than the Casimir value of `v` if `x ≥ 4`. The Casimir operator is
defined by the trace form of the module whose highest weight is `θ`. For `p = 3` this form is degenerate, but `2 p ≤ 5 ^ 2`.
-/

namespace IntVector

open Dat

set_option maxRecDepth 100000

/-! ### Type `F_4` -/

/-- The short roots `e_3`, `e_2` and `e_1` as images of the simple root `e_4` under a sequence of reflections. -/
def wordF4 : List (Fin 4 × List ℤ × List ℤ) :=
  [(1, [-1, 1, 0, -1], [0, 2, 1, 0]), (0, [1, 0, 0, -1], [2, 2, 1, 0]), (3, [1, 0, -1, 1], [2, 2, 1, 1]), (2, [1, -1, 1, 0], [2, 2, 2, 1]), (1, [0, 1, -1,
    0], [2, 4, 2, 1]), (2, [0, 0, 1, -1], [2, 4, 3, 1]), (3, [0, 0, 0, 1], [2, 4, 3, 2])]

/-- The long root `e_1 - e_2` as an image of the simple root `e_3 - e_4`. -/
def wordF4' : List (Fin 4 × List ℤ × List ℤ) :=
  [(2, [-1, 0, 2, -2], [0, 1, 1, 0]), (3, [-1, 0, 0, 2], [0, 1, 1, 1])]

/-! ### Lattice points for type `F_4`

In the usual coordinates the weights of `F_4` are the vectors `z + (e / 2, e / 2, e / 2, e / 2)` for `z ∈ ℤ ^ 4` and `e ∈ {0, 1}`.
-/

/-- The labels of the weight `z + (e / 2, e / 2, e / 2, e / 2)`. -/
def lab (e : ℤ) (z : Fin 4 → ℤ) : Fin 4 → ℤ := ![z 1 - z 2, z 2 - z 3, 2 * z 3 + e, z 0 - z 1 - z 2 - z 3 - e]

theorem lab_injective {e : ℤ} : Function.Injective (lab e) := fun z w h => by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [lab] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp <;> omega

/-- The closure conditions for the short roots `e_1, …, e_4` and the long roots `e_i - e_{i + 1}`. -/
structure F4Closed (S : Set (Fin 4 → ℤ)) : Prop where
  short : ∀ e z, lab e z ∈ S → ∀ k n, Between n (2 * z k + e) → lab e (z - n • Pi.single k 1) ∈ S
  swap : ∀ e z, lab e z ∈ S → ∀ t : Fin 3, lab e (z ∘ Equiv.swap t.castSucc t.succ) ∈ S
  last : ∀ v ∈ S, ∀ n, Between n (v 3) → v - n • ![0, 0, -1, 2] ∈ S

theorem f4Closed {S : Set (Fin 4 → ℤ)} (hS : CartanClosed (datF4.cart 4) S) : F4Closed S := by
  have h1 := (hS.simple 2).word hS validF4.diag wordF4 (by decide +kernel)
  have h2 := (hS.simple 1).word hS validF4.diag wordF4' (by decide +kernel) (3, [-1, 0, 0, 2], [0, 1, 1, 1]) (by decide +kernel)
  have e4 := hS.simple 2
  have e3 := h1 (1, [-1, 1, 0, -1], [0, 2, 1, 0]) (by decide +kernel)
  have e2 := h1 (0, [1, 0, 0, -1], [2, 2, 1, 0]) (by decide +kernel)
  have e1 := h1 (3, [0, 0, 0, 1], [2, 4, 3, 2]) (by decide +kernel)
  have c0 : datF4.cart 4 0 = ![2, -1, 0, 0] := by decide +kernel
  have c1 : datF4.cart 4 1 = ![-1, 2, -2, 0] := by decide +kernel
  have c2 : datF4.cart 4 2 = ![0, -1, 2, -1] := by decide +kernel
  have c3 : datF4.cart 4 3 = ![0, 0, -1, 2] := by decide +kernel
  refine ⟨fun e z hz k n hn => ?_, fun e z hz t => ?_, fun v hv n hn => by rw [← c3]; exact hS v hv 3 n hn⟩
  · fin_cases k
    · convert e1 _ hz n (by convert hn using 1; simp [Fin.sum_univ_four, vec, lab]; ring) using 1
      funext i; fin_cases i <;> simp [lab, vec]; ring
    · convert e2 _ hz n (by convert hn using 1; simp [Fin.sum_univ_four, vec, lab]; ring) using 1
      funext i; fin_cases i <;> simp [lab, vec] <;> ring
    · convert e3 _ hz n (by convert hn using 1; simp [Fin.sum_univ_four, vec, lab]; ring) using 1
      funext i; fin_cases i <;> simp [lab, vec] <;> ring
    · convert e4 _ hz n (by convert hn using 1; simp [lab, Pi.single_apply]) using 1
      rw [c2]; funext i; fin_cases i <;> simp [lab] <;> ring
  · have hb : ∀ x : ℤ, Between x x := fun x => by rcases le_total 0 x with h | h; exacts [.inl ⟨h, le_rfl⟩, .inr ⟨le_rfl, h⟩]
    fin_cases t
    · convert h2 _ hz (z 0 - z 1) (by convert hb _ using 1; simp [Fin.sum_univ_four, vec, lab]; ring) using 1
      have a0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
      have a1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
      have a2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      have a3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
      funext i; fin_cases i <;> simp [lab, vec, a0, a1, a2, a3]; ring
    · convert hS.refl hz 0 using 1
      have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      rw [c0]; funext i; fin_cases i <;> simp [lab, a0, a1, a2, a3] <;> ring
    · convert hS.refl hz 1 using 1
      have a0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have a1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      have a2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      have a3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      rw [c1]; funext i; fin_cases i <;> simp [lab, a0, a1, a2, a3] <;> ring

theorem F4Closed.box {S : Set (Fin 4 → ℤ)} (hS : F4Closed S) {a : ℕ} (h0 : ![0, 0, 0, (a : ℤ)] ∈ S) {e j : ℤ} (he : 0 ≤ e) (hj : 0 ≤ j) (hjc : 2 * j + e ≤ a)
    (i : Fin 4) {z : Fin 4 → ℤ} (h1 : ∀ k ≠ i, -(j + e) ≤ z k ∧ z k ≤ j) (h2 : -(a - j) ≤ z i ∧ z i ≤ a - j - e) : lab e z ∈ S := by
  have key : ∀ z : Fin 4 → ℤ, (∀ k ≠ 0, -(j + e) ≤ z k ∧ z k ≤ j) → (-(a - j) ≤ z 0 ∧ z 0 ≤ a - j - e) → lab e z ∈ S := fun z h1 h2 => by
    have a0 : lab e ![a - j - e, j, j, j] ∈ S := by
      convert hS.last _ h0 (2 * j + e) (.inl ⟨by omega, hjc⟩) using 1
      funext i; fin_cases i <;> simp [lab]
      ring
    have b1 := h1 1 (by decide); have b2 := h1 2 (by decide); have b3 := h1 3 (by decide)
    have a1 : lab e ![a - j - e, j, j, z 3] ∈ S := by
      convert hS.short _ _ a0 3 (j - z 3) (.inl ⟨by omega, by simp; omega⟩) using 2
      funext i; fin_cases i <;> simp [-zsmul_eq_mul]
    have a2 : lab e ![a - j - e, j, z 2, z 3] ∈ S := by
      convert hS.short _ _ a1 2 (j - z 2) (.inl ⟨by omega, by simp; omega⟩) using 2
      funext i; fin_cases i <;> simp [-zsmul_eq_mul]
    have a3 : lab e ![a - j - e, z 1, z 2, z 3] ∈ S := by
      convert hS.short _ _ a2 1 (j - z 1) (.inl ⟨by omega, by simp; omega⟩) using 2
      funext i; fin_cases i <;> simp [-zsmul_eq_mul]
    convert hS.short _ _ a3 0 (a - j - e - z 0) (.inl ⟨by omega, by simp; omega⟩) using 2
    funext i; fin_cases i <;> simp [-zsmul_eq_mul]
  have h3 := key (z ∘ Equiv.swap 0 i) (fun k hk => ?_) (by simpa using h2)
  · have h4 := comp_perm_mem (Z := {z | lab e z ∈ S}) (fun z hz t => hS.swap e z hz t) (Equiv.swap 0 i) _ h3
    have h5 : (z ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 i = z := by funext k; simp
    rw [h5] at h4; exact h4
  · refine h1 _ fun h => hk ?_
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h

/-- The points `z` with `|z_i| = a - j` and `|z_k| ≤ j` for `k ≠ i`, up to the shift `e`. -/
def pyr (a e : ℕ) (q : (Fin 4 × Bool) × ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(q.2 + e : ℤ)) q.2).image (q.1.1.insertNth (if q.1.2 then (a - q.2 - e : ℤ) else -(a - q.2)))

theorem card_pyr (a e : ℕ) (q : (Fin 4 × Bool) × ℕ) : (pyr a e q).card = (2 * q.2 + 1 + e) ^ 3 := by
  rw [pyr, Finset.card_image_of_injective _ (Fin.insertNth_right_injective _), Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1; omega

theorem mem_pyr {a e : ℕ} {q : (Fin 4 × Bool) × ℕ} {z : Fin 4 → ℤ} (h : z ∈ pyr a e q) :
    z q.1.1 = (if q.1.2 then (a - q.2 - e : ℤ) else -(a - q.2)) ∧ ∀ k ≠ q.1.1, -(q.2 + e : ℤ) ≤ z k ∧ z k ≤ q.2 := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
  refine ⟨Fin.insertNth_apply_same _ _ _, fun k hk => ?_⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
  rw [Fin.insertNth_apply_succAbove]
  exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy l)

/-- A set of points for one class of weights. -/
def pts (a e : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-((a + e) / 2 : ℕ) : ℤ) (((a + e) / 2 : ℕ) - e)) ∪ (Finset.univ ×ˢ Finset.range ((a + 1 - e) / 2)).biUnion
    (pyr a e)

theorem card_pts {a e : ℕ} (he : e ≤ 1) (ha : 1 ≤ a) :
    (pts a e).card = (2 * ((a + e) / 2) + 1 - e) ^ 4 + 8 * ∑ j ∈ Finset.range ((a + 1 - e) / 2), (2 * j + 1 + e) ^ 3 := by
  rw [pts, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · congr 1
    · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]; congr 1; omega
    · rw [Finset.sum_congr rfl fun q _ => card_pyr a e q, Finset.sum_product]
      simp
  · rintro ⟨⟨i, s⟩, j⟩ hq ⟨⟨i', s'⟩, j'⟩ hq' hne
    have hj := Finset.mem_range.1 (Finset.mem_product.1 hq).2
    have hj' := Finset.mem_range.1 (Finset.mem_product.1 hq').2
    refine Finset.disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨h1, h2⟩ := mem_pyr hz
    obtain ⟨h3, h4⟩ := mem_pyr hz'
    simp only at h1 h2 h3 h4 hj hj'
    by_cases hi : i = i'
    · subst hi
      rw [h1] at h3
      rcases s with _ | _ <;> rcases s' with _ | _ <;> simp at h3 ⊢ <;> omega
    · have h5 := h4 i hi
      rw [h1] at h5
      rcases s with _ | _ <;> simp at h5 <;> omega
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨⟨⟨i, s⟩, j⟩, hq, hz'⟩ := Finset.mem_biUnion.1 hz'
    have hj := Finset.mem_range.1 (Finset.mem_product.1 hq).2
    have h1 := (mem_pyr hz').1
    have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
    simp only at h1 hj
    rw [h1] at h2
    rcases s with _ | _ <;> simp at h2 <;> omega

theorem F4Closed.pts_subset {S : Set (Fin 4 → ℤ)} (hS : F4Closed S) {a e : ℕ} (he : e ≤ 1) (ha : 1 ≤ a) (h0 : ![0, 0, 0, (a : ℤ)] ∈ S) :
    ∀ z ∈ pts a e, lab e z ∈ S := fun z hz => by
  rcases Finset.mem_union.1 hz with hz | hz
  · have h1 := fun k => Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz k)
    refine hS.box h0 (j := ((a + e) / 2 : ℕ) - e) (by omega) (by omega) (by omega) 0 (fun k _ => ?_) ?_
    · have := h1 k; omega
    · have := h1 0; omega
  · obtain ⟨⟨⟨i, s⟩, j⟩, hq, hz⟩ := Finset.mem_biUnion.1 hz
    have hj := Finset.mem_range.1 (Finset.mem_product.1 hq).2
    obtain ⟨h1, h2⟩ := mem_pyr hz
    simp only at h1 h2 hj
    refine hS.box h0 (j := j) (by omega) (by omega) (by omega) i h2 ?_
    rw [h1]; split <;> omega

theorem F4Closed.card_ge {S : Finset (Fin 4 → ℤ)} (hS : F4Closed (S : Set (Fin 4 → ℤ))) {a : ℕ} (ha : 1 ≤ a) (h0 : ![0, 0, 0, (a : ℤ)] ∈ S) :
    (2 * a ^ 2 + 2 * a + 1) ^ 2 ≤ S.card := by
  classical
  have h1 : ((pts a 0).image (lab (0 : ℕ)) ∪ (pts a 1).image (lab (1 : ℕ))).card ≤ S.card := by
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    · exact hS.pts_subset (by norm_num) ha h0 z hz
    · exact hS.pts_subset (by norm_num) ha h0 z hz
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ lab_injective, Finset.card_image_of_injective _ lab_injective,
    card_pts (by norm_num) ha,
    card_pts (by norm_num) ha] at h1
  · have h2 : ∀ c : ℕ, ∑ j ∈ Finset.range c, (2 * j + 1 + 0) ^ 3 + ∑ j ∈ Finset.range c, (2 * j + 1 + 1) ^ 3 = c ^ 2 * (2 * c + 1) ^ 2 := fun c => by
      induction c with
      | zero => simp
      | succ c ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
    refine le_trans (le_of_eq ?_) h1
    rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩
    · have h3 := h2 c
      rw [show (2 * c + 0) / 2 = c by omega, show (2 * c + 1 - 0) / 2 = c by omega, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1 - 1) / 2 = c by omega,
        show 2 * c + 1 - 1 = 2 * c by omega, show 2 * c + 1 - 0 = 2 * c + 1 by omega]
      linarith
    · have h3 := h2 c
      rw [show (2 * c + 1 + 0) / 2 = c by omega, show (2 * c + 1 + 1 - 0) / 2 = c + 1 by omega, show (2 * c + 1 + 1) / 2 = c + 1 by omega,
        show (2 * c + 1 + 1 - 1) / 2 = c by omega, show 2 * (c + 1) + 1 - 1 = 2 * c + 2 by omega, show 2 * c + 1 - 0 = 2 * c + 1 by omega,
    Finset.sum_range_succ]
      linarith
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w, -, h⟩ := Finset.mem_image.1 hv'
    have := congrFun h 2
    simp [lab] at this
    omega

/-! ### Lower bounds for the number of weights -/

/-- The lower bound for the number of weights in type `F_4`. -/
def cardF4 (x : ℕ) : ℕ := (2 * (max 1 (x / 2)) ^ 2 + 2 * max 1 (x / 2) + 1) ^ 2

theorem growthF4 : datF4.Growth 4 cardF4 := fun S hS v hvS hv hv0 x hw => by
  have hx : (x : ℤ) = 2 * v 0 + 4 * v 1 + 3 * v 2 + 2 * v 3 := by rw [← hw, Fin.sum_univ_four]; rfl
  have a0 := hv 0; have a1 := hv 1; have a2 := hv 2; have a3 := hv 3
  have hx2 : 2 ≤ x := by
    by_contra h
    exact hv0 (funext fun i => by fin_cases i <;> simp <;> omega)
  obtain ⟨c, hc⟩ : ∃ c, c = x / 2 := ⟨_, rfl⟩
  have h2 : ![0, 0, 0, (c : ℤ)] ∈ S := by
    refine hS.mem_of_dominant (d := 1) one_pos validF4.Gnn validF4.MG validF4.off (fun i => by fin_cases i <;> simp) _ v
      ![(2 * v 0 + 3 * v 1 + 2 * v 2 + v 3 - c).toNat, (3 * v 0 + 6 * v 1 + 4 * v 2 + 2 * v 3 - 2 * c).toNat,
        (4 * v 0 + 8 * v 1 + 6 * v 2 + 3 * v 3 - 3 * c).toNat, (2 * v 0 + 4 * v 1 + 3 * v 2 + 2 * v 3 - 2 * c).toNat] hvS rfl ?_
    have c0 : datF4.cart 4 0 = ![2, -1, 0, 0] := by decide +kernel
    have c1 : datF4.cart 4 1 = ![-1, 2, -2, 0] := by decide +kernel
    have c2 : datF4.cart 4 2 = ![0, -1, 2, -1] := by decide +kernel
    have c3 : datF4.cart 4 3 = ![0, 0, -1, 2] := by decide +kernel
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    funext i
    fin_cases i <;> simp <;> omega
  have h3 := (f4Closed hS).card_ge (by omega) h2
  rwa [cardF4, ← hc, max_eq_right (by omega)]

theorem bigF4 (x : ℕ) (h : 3 < x) : 1 * x ^ 2 + 16 * x ≤ 1 * (cardF4 x + 1) := by
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x / 2 by omega)
  have h1 : x ≤ 2 * y + 5 := by omega
  rw [cardF4, hy, max_eq_right (by omega)]
  have h2 : x ^ 2 ≤ (2 * y + 5) ^ 2 := Nat.pow_le_pow_left h1 2
  nlinarith [Nat.zero_le (y ^ 4), Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]

end IntVector

universe u

open CategoryTheory AlgebraicGeometry RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

open IntVector

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-! ### The modules which define the Casimir operator -/

set_option maxRecDepth 100000

/-- Type `F_4`: the short roots. -/
def orbitF4 : List (List ℤ) :=
  [[0, 0, 0, 1], [0, 0, 1, -1], [0, 1, -1, 0], [1, -1, 1, 0], [-1, 0, 1, 0], [1, 0, -1, 1], [-1, 1, -1, 1], [1, 0, 0, -1], [0, -1, 1, 1], [-1, 1, 0, -1], [0,
    0, -1, 2], [0, -1, 2, -1], [0, 0, 1, -2], [0, 1, -2, 1], [0, 1, -1, -1], [1, -1, 0, 1], [1, -1, 1, -1], [-1, 0, 0, 1], [-1, 0, 1, -1], [1, 0, -1, 0],
    [-1, 1, -1, 0], [0, -1, 1, 0], [0, 0, -1, 1], [0, 0, 0, -1]]

theorem isOrbitF4 : IsOrbit datF4 4 [0, 0, 0, 1] 12 orbitF4 := by constructor <;> decide +kernel

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem exists_isLabelled_F4 (ht : IsOfDynkinType I hred hT .F4) :
    ∃ (b : (reductiveRootDatum I hred hT).Base) (a : Fin 4 → rootSet I hT.isTorus), IsLabelled b a datF4 :=
  ht.exists_isLabelled (show ∀ i j : Fin 4, CartanMatrix.F₄ i j = datF4.cart 4 i j by
    intro i j; fin_cases i <;> fin_cases j <;> rfl)

/-! ### The bound -/


/-- **Type `F_4`:** a highest weight module with exactly two composition factors, with different restricted highest weights, has dimension at least `2 p`. -/
theorem exists_hwTwoMul_F4 (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .F4) (hp2 : p ≠ 2) :
    ∃ b : (reductiveRootDatum I hred hT).Base, HwTwoMul b p := by
  obtain ⟨b, a, hb⟩ := exists_isLabelled_F4 ht
  refine ⟨b, hb.hwTwoMul validF4 hsc (ht.subsingleton_groupRootComponent trivial) 0 isOrbitF4 growthF4 (X := 3) (N := 49) (by decide +kernel) (by decide) bigF4 p hp2
    ?_⟩
  rcases eq_three_or_five_le hp.1 hp2 with rfl | h5
  · refine .inr fun x _ => ?_
    have h1 : 1 ≤ max 1 (x / 2) := le_max_left _ _
    have h2 : 5 ^ 2 ≤ cardF4 x := Nat.pow_le_pow_left (by nlinarith) 2
    omega
  · exact .inl ⟨h5, not_dvd_of_five_le (a := 3) (b := 1) hp.1 h5⟩

end GroupScheme
end AlgebraicGeometry
