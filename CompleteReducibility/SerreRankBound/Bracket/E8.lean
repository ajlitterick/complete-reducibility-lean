/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Table
import CompleteReducibility.SerreRankBound.Char.Cases

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₈` in characteristic `17`

The finite computations for the theorem in `Bracket.Seventeen`.

* `values17`: the values of the simple roots.
* `last17`: the values of the roots in the case which is left.

Suppose that the image is not completely reducible. By `exists_generic_chain_hom` there is a chain of `15` steps of weight `2 q`, `q = 17ⁱ`, on a level of a parabolic subgroup `P = L Q`, and some
simple root `α_g` of `L` has a value greater than `2 q`. The coefficients at `α_g` and at a simple root `α_j` outside `L` are constant in the chain, and the height grows by at least `15`. The
kernel checks that there are only `13` possibilities for `(j, g)` and the first root (`table17`), that `α_j` is the only simple root outside `L`, and that the other simple roots have the value `2 q`.
The value `-32 q` of the first root and the sum zero of the first level determine the values of `α_j` and `α_g`. All cases but one are excluded by these relations, by the bound for the value of
`α_g`, or by the next weight of a level. In the last case `L` has type `D₇`, the values are `(-32, 2, 2, 2, 2, 2, 2, 24) q`, and `false_of_top` gives a contradiction.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

set_option maxRecDepth 100000

/-! ### Finite computations -/

/-- The labels of the roots of type `E₈`, in the order of `signed posE8`. -/
def rootsE8 : List (List ℤ) := (signed posE8).map fun l => List.ofFn fun t : Fin 8 => ∑ s : Fin 8, l.getD s 0 * datE8.cart 8 s t

/-- The labels of a vector of coefficients. -/
def labE8 : List ℤ → List ℤ
  | [a, b, c, d, e, f, g, h] => [2 * a - c, 2 * b - d, 2 * c - a - d, 2 * d - b - c - e, 2 * e - d - f, 2 * f - e - g, 2 * g - f - h, 2 * h - g]
  | _ => []

theorem signed_eq (P : List (List ℕ)) : signed P = P.map (List.map fun n : ℕ => (n : ℤ)) ++ P.map (List.map fun n : ℕ => -(n : ℤ)) := by
  simp [signed, Function.comp_def, ← List.map_eq_flatMap]

theorem length_of_mem_posE8 : ∀ l ∈ posE8, l.length = 8 := by decide +kernel

theorem length_signed {P : List (List ℕ)} {r : ℕ} (h : ∀ l ∈ P, l.length = r) : ∀ l ∈ signed P, l.length = r := fun l hl => by
  rw [signed_eq, List.mem_append, List.mem_map, List.mem_map] at hl
  rcases hl with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;> rw [List.length_map, h m hm]

theorem lab_eq {l : List ℤ} (hl : l.length = 8) : (List.ofFn fun t : Fin 8 => ∑ s : Fin 8, l.getD s 0 * datE8.cart 8 s t) = labE8 l := by
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [labE8, Fin.sum_univ_succ, Dat.cart, datE8, List.ofFn_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem rootsE8_eq : rootsE8 = (signed posE8).map labE8 := List.map_congr_left fun l hl => lab_eq (length_signed length_of_mem_posE8 l hl)

theorem coe_lab {l : List ℤ} (hl : l.length = 8) : coe datE8 8 (labE8 l) = l := by
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [labE8, Fin.sum_univ_succ, coe, SerreBound.cf, vec, Dat.G, datE8, List.ofFn_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem map_coe_E8 : rootsE8.map (coe datE8 8) = signed posE8 := by
  rw [rootsE8_eq, List.map_map]
  exact (List.map_congr_left fun l hl => coe_lab (length_signed length_of_mem_posE8 l hl)).trans (List.map_id _)

theorem signed_nodup {P : List (List ℕ)} (hP : P.Nodup) (h0 : ∀ l ∈ P, l.sum ≠ 0) : (signed P).Nodup := by
  rw [signed_eq]
  refine List.nodup_append.2 ⟨hP.map (List.map_injective_iff.2 Nat.cast_injective), hP.map (List.map_injective_iff.2 fun a b h => Nat.cast_injective (neg_injective h)), ?_⟩
  rintro _ h1 _ h2 rfl
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
  obtain ⟨m, hm, h3⟩ := List.mem_map.1 h2
  have h4 : ∀ m : List ℕ, (m.map fun n : ℕ => (n : ℤ)).sum = m.sum ∧ (m.map fun n : ℕ => -(n : ℤ)).sum = -m.sum := fun m => by
    induction m with
    | nil => simp
    | cons a m ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; constructor <;> ring
  have h5 := congrArg List.sum h3
  rw [(h4 m).2, (h4 l).1] at h5
  have := h0 l hl
  omega

/-- A codeE8 which grows with the sum of the entries. -/
def keyE8 (l : List ℕ) : ℕ := l.foldl (fun a b => 16 * a + b) l.sum

theorem nodup_posE8 : posE8.Nodup := by
  have h : (posE8.map keyE8).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map keyE8 ((List.isChain_iff_pairwise.1 h).imp Nat.ne_of_lt)

/-- The codeE8 of a vector of labels. -/
def codeE8 (l : List ℤ) : ℕ := l.foldl (fun a b => 16 * a + (b + 8).toNat) 0

/-- The vector with a given codeE8. -/
def decodeE8 (n : ℕ) : List ℤ := [7, 6, 5, 4, 3, 2, 1, 0].map fun i => ((n / 16 ^ i % 16 : ℕ) : ℤ) - 8

/-- The image of a vector of labels under a simple reflection. -/
def reflE8 (i : ℕ) (l : List ℤ) : List ℤ := List.zipWith (fun x y => x - l.getD i 0 * y) l (datE8.ML.getD i [])

theorem ofFn_refl {l : List ℤ} (hl : l.length = 8) (i : Fin 8) : List.ofFn (vec 8 l - vec 8 l i • datE8.cart 8 i) = reflE8 i l := by
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ => fin_cases i <;> simp [reflE8, datE8, Dat.cart, vec, List.ofFn_succ]

/-- The condition of `genFrom` for the codes of the earlier vectors. -/
def genChk : List ℕ → List (List ℤ) → Bool
  | _, [] => true
  | seen, l :: L => (datE8.ML.any (fun m => decide (l = m)) || [0, 1, 2, 3, 4, 5, 6, 7].any fun i => !decide (l.getD i 0 = 0) && seen.any (Nat.beq (codeE8 (reflE8 i l))) &&
      decide (reflE8 i (decodeE8 (codeE8 (reflE8 i l))) = l)) &&
      genChk (codeE8 l :: seen) L

theorem genFrom_of_genChk : ∀ {L S : List (List ℤ)}, (∀ l ∈ S, l.length = 8 ∧ decodeE8 (codeE8 l) = l) → (∀ l ∈ L, l.length = 8 ∧ decodeE8 (codeE8 l) = l) →
    genChk (S.map codeE8) L = true → genFrom datE8 8 S L = true
  | [], _, _, _, _ => rfl
  | l :: L, S, hS, hL, h => by
    rw [genChk, Bool.and_eq_true, Bool.or_eq_true] at h
    rw [genFrom, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨h.1.imp (fun h1 => ?_) fun h1 => ?_, genFrom_of_genChk (S := l :: S) (List.forall_mem_cons.2 ⟨hL l List.mem_cons_self, hS⟩) (fun m hm => hL m (List.mem_cons_of_mem _ hm)) h.2⟩
    · obtain ⟨m, hm, h2⟩ := List.any_eq_true.1 h1
      have h3 : ∀ m ∈ datE8.ML, ∃ i : Fin 8, m = List.ofFn (datE8.cart 8 i) := by decide +kernel
      rw [of_decide_eq_true h2]
      exact decide_eq_true (h3 m hm)
    · obtain ⟨i, hi, h2⟩ := List.any_eq_true.1 h1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h2
      obtain ⟨n, hn, h3⟩ := List.any_eq_true.1 h2.1.2
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hn
      have h4 := of_decide_eq_true h2.2
      rw [Nat.eq_of_beq_eq_true h3, (hS l' hl').2] at h4
      have hi : i < 8 := by simp at hi; omega
      exact List.any_eq_true.2 ⟨l', hl', decide_eq_true ⟨⟨i, hi⟩, h4.symm.trans (ofFn_refl (hS l' hl').1 ⟨i, hi⟩).symm⟩⟩

theorem length_code_E8 : ∀ l ∈ (signed posE8).map labE8, l.length = 8 ∧ decodeE8 (codeE8 l) = l := by decide +kernel

theorem perm_E8 : rootsE8.Perm orbitE8 := by
  rw [rootsE8_eq]
  decide +kernel

theorem rootList_E8' : RootList datE8 8 rootsE8 64 where
  simple i := perm_E8.mem_iff.2 (rootList_E8.simple i)
  refl l hl i := perm_E8.mem_iff.2 (rootList_E8.refl l (perm_E8.mem_iff.1 hl) i)
  sign l hl := rootList_E8.sign l (perm_E8.mem_iff.1 hl)
  bound l hl := rootList_E8.bound l (perm_E8.mem_iff.1 hl)
  count j m hm := (perm_E8.filter _).length_eq.trans_le (rootList_E8.count j m hm)

theorem heights_E8' : Heights datE8 8 rootsE8 posE8 27 16 := ⟨fun l hl => heights_E8.mem l (perm_E8.mem_iff.1 hl), heights_E8.chk⟩

theorem rootGen_E8 : RootGen datE8 8 rootsE8 where
  nodup := List.Nodup.of_map (coe datE8 8) (map_coe_E8 ▸ signed_nodup nodup_posE8 (by decide +kernel))
  gen := rootsE8_eq ▸ genFrom_of_genChk (S := []) (by simp) length_code_E8 (by decide +kernel)

theorem full_E8 : Full datE8 8 rootsE8 posE8 where
  mem _ hl := map_coe_E8 ▸ List.mem_map_of_mem hl
  sur _ hz := map_coe_E8.symm ▸ hz
  nodup := signed_nodup nodup_posE8 (by decide +kernel)

/-- Equality of vectors, computed in the kernel. -/
def eqV : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqV l m
  | _, _ => false

/-- The lists are equal, or the first different entries are `a`, `b` with `b ≤ a + 1`, or there is another different entry. -/
def nearV : List ℕ → List ℕ → Bool
  | a :: l, b :: m => bif Nat.beq a b then nearV l m else Nat.ble b (a + 1) || !eqV l m
  | _, _ => true

theorem eqV_eq : ∀ {l m : List ℕ}, l.length = m.length → (∀ j, l.getD j 0 = m.getD j 0) → eqV l m = true
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, h1 => by
    rw [eqV, Bool.and_eq_true]
    exact ⟨Nat.beq_eq ▸ h1 0, eqV_eq (Nat.succ.inj h) fun j => h1 (j + 1)⟩

theorem nearV_le : ∀ {l m : List ℕ}, l.length = m.length → nearV l m = true → ∀ s, (∀ j, j ≠ s → l.getD j 0 = m.getD j 0) → m.getD s 0 ≤ l.getD s 0 + 1
  | [], [], _, _, _, _ => by simp
  | a :: l, b :: m, h, h1, 0, h2 => by
    rw [nearV, eqV_eq (Nat.succ.inj h) fun j => h2 (j + 1) (by omega), Bool.not_true, Bool.or_false] at h1
    change b ≤ a + 1
    by_cases h3 : a = b
    · omega
    · rw [show Nat.beq a b = false from by rwa [← Bool.not_eq_true, Nat.beq_eq]] at h1
      exact Nat.le_of_ble_eq_true h1
  | a :: l, b :: m, h, h1, s + 1, h2 => by
    rw [nearV, show Nat.beq a b = true from Nat.beq_eq ▸ h2 0 (by omega)] at h1
    exact nearV_le (Nat.succ.inj h) h1 s fun j hj => h2 (j + 1) (by omega)

/-- No two roots differ by a multiple `e α_s`, `e ≥ 2`. -/
theorem single_E8 : ∀ l₀ ∈ posE8, ∀ l₁ ∈ posE8, ∀ s : Fin 8, (∀ j : Fin 8, j ≠ s → l₀.getD j 0 = l₁.getD j 0) → l₁.getD s 0 ≤ l₀.getD s 0 + 1 := by
  have h : (posE8.all fun l₀ => posE8.all fun l₁ => nearV l₀ l₁) = true := by decide +kernel
  intro l₀ h₀ l₁ h₁ s hs
  have h2 := length_of_mem_posE8 _ h₀
  have h3 := length_of_mem_posE8 _ h₁
  refine nearV_le (h2.trans h3.symm) (List.all_eq_true.1 (List.all_eq_true.1 h _ h₀) _ h₁) s fun j hj => ?_
  by_cases h4 : j < 8
  · exact hs ⟨j, h4⟩ fun h => hj (congrArg Fin.val h)
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
theorem valN_E8 (x : Fin 8 → ℤ) (a b c d e f g h : ℕ) : valN x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [valN]; simp [Fin.sum_univ_succ]; ring

theorem val_E8 (x : Fin 8 → ℤ) (a b c d e f g h : ℤ) : val x [a, b, c, d, e, f, g, h] = a * x 0 + b * x 1 + c * x 2 + d * x 3 + e * x 4 + f * x 5 + g * x 6 + h * x 7 := by
  rw [val]; simp [Fin.sum_univ_succ]; ring

theorem sum_E8_0 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 0 x) :
    64 * x 0 + 80 * x 1 + 112 * x 2 + 160 * x 3 + 128 * x 4 + 96 * x 5 + 64 * x 6 + 32 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((0 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [64, 80, 112, 160, 128, 96, 64, 32] from by decide +kernel, val_E8] at h

theorem sum_E8_6 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 6 x) :
    36 * x 0 + 54 * x 1 + 72 * x 2 + 108 * x 3 + 90 * x 4 + 72 * x 5 + 54 * x 6 + 27 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((6 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [36, 54, 72, 108, 90, 72, 54, 27] from by decide +kernel, val_E8] at h

theorem sum_E8_7 {p i : ℕ} {x : Fin 8 → ℤ} (S : Sys p i 8 (signed posE8) 7 x) :
    56 * x 0 + 84 * x 1 + 112 * x 2 + 168 * x 3 + 140 * x 4 + 112 * x 5 + 84 * x 6 + 56 * x 7 = 0 := by
  have h := S.sum 1 one_ne_zero
  rwa [sum_map_val, show (List.ofFn fun s : Fin 8 => (((signed posE8).filter fun l => l.getD (((7 : Fin 8) : ℕ)) 0 = 1).map (·.getD s 0)).sum) =
    [56, 84, 112, 168, 140, 112, 84, 56] from by decide +kernel, val_E8] at h

/-- The values in the last case, as multiples of `q`. -/
def X17 : Fin 8 → ℤ := ![-32, 2, 2, 2, 2, 2, 2, 24]

/-- A vector is determined by its entries. -/
theorem eq_smul_vec {x X : Fin 8 → ℤ} {q : ℤ} (h : ∀ s, x s = X s * q) : x = fun s => X s * q := funext h

/-- **The values of the simple roots.** -/
theorem values17 {i : ℕ} {x : Fin 8 → ℤ} {q : ℤ} (hq : q = (((17 : ℕ) ^ i : ℕ) : ℤ)) (hq0 : 0 < q) {j g : Fin 8} {l₀ : List ℕ} (hc : (j, g, l₀) ∈ cases17)
    (S : Sys 17 i 8 (signed posE8) j x) (h2 : ∀ s, s ≠ j → s ≠ g → x s = 2 * q) (hg : 2 * q < x g) (h0 : valN x l₀ = -(32 * q)) : j = 0 ∧ x = fun s => X17 s * q := by
  simp only [cases17, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rw [valN_E8] at h0 <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero] at h0
  · have s0 := sum_E8_0 S
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    refine ⟨rfl, eq_smul_vec fun s => ?_⟩
    fin_cases s <;> simp [X17] <;> omega
  · exfalso
    have s0 := sum_E8_0 S
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    omega
  all_goals exfalso
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, -32, 32] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, -34, 36] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 2] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_6 S
    omega
  · have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have p6 := h2 6 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, 16, -48] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 1] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    have hx : x = fun s => (![2, 2, 2, 2, 2, 2, 20, -54] : Fin 8 → ℤ) s * q := eq_smul_vec fun s => by fin_cases s <;> simp <;> omega
    rw [hx, hq] at S
    exact S.not_below (by norm_num) [2, 3, 4, 6, 5, 4, 3, 1] (by decide +kernel)
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega
  · have p0 := h2 0 (by decide) (by decide)
    have p1 := h2 1 (by decide) (by decide)
    have p2 := h2 2 (by decide) (by decide)
    have p3 := h2 3 (by decide) (by decide)
    have p4 := h2 4 (by decide) (by decide)
    have p5 := h2 5 (by decide) (by decide)
    have s0 := sum_E8_7 S
    omega

/-- The roots which matter in the last case. -/
theorem last17 : ∀ l ∈ signed posE8, l.getD 0 0 ≤ 2 ∧ (1 ≤ l.getD 0 0 → val X17 l ≤ 34 ∧ Even (val X17 l) ∧ (val X17 l = 32 → l = [1, 3, 3, 5, 4, 3, 2, 1])) ∧
    (l.getD 0 0 = 1 → val X17 l = 2 → l = [1, 0, 1, 1, 1, 1, 1, 1]) ∧ (l.getD 1 0 = 3 → l.getD 2 0 = l.getD 0 0 + 2 → l.getD 3 0 = l.getD 0 0 + 4 → l.getD 0 0 = 1 ∨ l.getD 0 0 = 2) := by
  decide +kernel

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
