/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Factor
import Mathlib.Data.List.GetD

/-!
# Homomorphisms from `SL₂` which are not completely reducible: a finite condition on the root system

Let `S_{j, m}` be the set of roots with `α_j`-coefficient `m`, written as vectors of coefficients, and let `E = L(p - 2) ⊗ L(1)^[1]`, with the weights `±2, ±4, …, ±2 (p - 1)`.

* `Hit p r S`: there are integers `g_1, …, g_r`, the values of the simple roots at a cocharacter, such that the sum of the values of the vectors in `S` is zero, and the numbers
  `±2 (l + 1) p^i`, `l < p - 1`, are values of vectors in `S`, for some `i`.
* `gcr_of_not_hit`: **if `Hit p r S_{j, m}` is false for all `j` and all `m > 0`, then the image of every homomorphism from `SL₂` is completely reducible.** There is no condition on the
  Levi subgroups, and it is not used that the projection to the Levi subgroup is irreducible.
* `not_hit_of_length`: `Hit` is false for sets with less than `2 (p - 1)` elements.
* `not_hit_of_mod`: `Hit` is false if this is so for the values modulo `M`. This is a finite computation, over the vectors `g` modulo `M`. For `M = 4` it says: at least `p - 1` of the
  values are `2` and at least `p - 1` are `0` modulo `4`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Ext
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled SerreBound

/-! ### Vectors of coefficients -/

/-- The product of two vectors. -/
def dot : List ℤ → List ℤ → ℤ
  | x :: l, y :: g => x * y + dot l g
  | _, _ => 0

theorem dot_ofFn : ∀ {r : ℕ} (l : List ℤ) (g : Fin r → ℤ), dot l (List.ofFn g) = ∑ s : Fin r, l.getD s 0 * g s
  | 0, l, g => by cases l <;> simp [dot]
  | r + 1, [], g => by simp [dot]
  | r + 1, x :: l, g => by rw [List.ofFn_succ, dot, dot_ofFn l, Fin.sum_univ_succ]; rfl

/-- The coefficients of the root with labels `l`. -/
def coe (D : Dat) (r : ℕ) (l : List ℤ) : List ℤ := List.ofFn fun j : Fin r => SerreBound.cf D r j l / D.d

/-- The roots with `d · (α_j-coefficient) = m`, as vectors of coefficients. -/
def level (D : Dat) (r : ℕ) (L : List (List ℤ)) (j : Fin r) (m : ℕ) : List (List ℤ) := (L.filter fun l => SerreBound.cf D r j l = (m : ℤ)).map (coe D r)

/-- Every element of the list is a simple root, or the image of an earlier element under a simple reflection. -/
def genFrom (D : Dat) (r : ℕ) : List (List ℤ) → List (List ℤ) → Bool
  | _, [] => true
  | seen, l :: L => (decide (∃ i : Fin r, l = List.ofFn (D.cart r i)) || seen.any fun l' => decide (∃ i : Fin r, l = List.ofFn (vec r l' - vec r l' i • D.cart r i))) &&
      genFrom D r (l :: seen) L

/-- The list `L` consists of the labels of roots, without repetitions. -/
structure RootGen (D : Dat) (r : ℕ) (L : List (List ℤ)) : Prop where
  nodup : L.Nodup
  gen : genFrom D r [] L = true

/-- The weights of `E^[i]` are among the values of `S`, and the sum of the values is zero. -/
def Hit (p r : ℕ) (S : List (List ℤ)) : Prop :=
  ∃ (g : Fin r → ℤ) (i : ℕ), (S.map fun l => dot l (List.ofFn g)).sum = 0 ∧ ∀ x : Fin (p - 1) ⊕ Fin (p - 1), ∃ l ∈ S, dot l (List.ofFn g) = wtE p i x

section Group
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

theorem exists_root_of_genFrom (h : IsLabelled b a D) : ∀ (L seen : List (List ℤ)), (∀ l ∈ seen, ∃ β : rootSet I hT.isTorus, List.ofFn (lab hred hT a β.1) = l) →
    genFrom D r seen L = true → ∀ l ∈ L, ∃ β : rootSet I hT.isTorus, List.ofFn (lab hred hT a β.1) = l
  | [], _, _, _, l, hl => by simp at hl
  | l₀ :: L, seen, hs, hg, l, hl => by
    have := finite_rootSet_subtype I hT
    have := isReduced_reductiveRootDatum I hred hT
    rw [genFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, List.any_eq_true] at hg
    obtain ⟨h1, h2⟩ := hg
    have h3 : ∃ β : rootSet I hT.isTorus, List.ofFn (lab hred hT a β.1) = l₀ := by
      rcases h1 with ⟨i, rfl⟩ | ⟨l', hl', h1⟩
      · exact ⟨a i, by rw [h.lab_simple]⟩
      · obtain ⟨i, rfl⟩ := of_decide_eq_true h1
        obtain ⟨β, rfl⟩ := hs l' hl'
        refine ⟨(reductiveRootDatum I hred hT).reflectionPerm (a i) β, ?_⟩
        have h4 : ((reductiveRootDatum I hred hT).reflectionPerm (a i) β).1 = β.1 - cor hred hT (a i).1 β.1 • (a i).1 :=
          ((reductiveRootDatum I hred hT).root_reflectionPerm (a i) β).trans ((reductiveRootDatum I hred hT).reflection_apply (a i) _)
        rw [h4, map_sub, map_zsmul, h.lab_simple, vec_ofFn]; rfl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h3
    · exact exists_root_of_genFrom h L (l₀ :: seen) (fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact h3
        · exact hs l hl) h2 l hl

/-- The coefficients are integers. -/
theorem d_dvd_cw (h : IsLabelled b a D) (hD : D.Valid r) (j : Fin r) (β : rootSet I hT.isTorus) : (D.d : ℤ) ∣ cw hred hT a D j β.1 := by
  have h0 : ∀ i, (D.d : ℤ) ∣ cw hred hT a D j (a i).1 := fun i => by
    rw [cw_simple h hD]; split_ifs
    · exact dvd_rfl
    · exact dvd_zero _
  refine root_induction h (P := fun x => (D.d : ℤ) ∣ cw hred hT a D j x) h0 (fun β _ hβ i => ?_) β
  rw [map_sub, map_zsmul]
  exact dvd_sub hβ (Dvd.dvd.mul_left (h0 i) _)

/-- The value of a root, in terms of the values of the simple roots. -/
theorem dot_coe (h : IsLabelled b a D) (hD : D.Valid r) (y : CharLattice k I →+ ℤ) (β : rootSet I hT.isTorus) :
    dot (coe D r (List.ofFn (lab hred hT a β.1))) (List.ofFn fun j => y (a j).1) = y β.1 := by
  have hd : (D.d : ℤ) ≠ 0 := by exact_mod_cast hD.dpos.ne'
  refine mul_left_cancel₀ hd ?_
  rw [d_mul_apply h hD y β, dot_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (coe D r (List.ofFn (lab hred hT a β.1))).getD j 0 = cw hred hT a D j β.1 / D.d := by
    rw [coe, cw_eq]; simp
  rw [h1, ← mul_assoc, Int.mul_ediv_cancel' (d_dvd_cw h hD j β)]

/-- **The criterion.** -/
theorem gcr_of_not_hit {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType} {D : Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank)
    {L : List (List ℤ)} {N : ℕ} (hL : RootList D t.rank L N) (hG : RootGen D t.rank L) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t) (h2 : Odd p)
    (hno : ∀ (j : Fin t.rank) (m : Fin 10), 0 < m → ¬ Hit p t.rank (level D t.rank L j m)) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  by_contra hn
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, h, -, -, j, m, i, hm, -, hsum, hw⟩ := exists_generic_level hC hD hL hss hty h2 φ hn
  have hssJ := isSemisimpleGroup_of_maxTorus hred hT hJ hss
  let y := cocharLatticeOf J γ hγJ
  let lb : rootSet J hJ.isTorus → List ℤ := fun β => List.ofFn (lab hred hJ a β.1)
  have hlb : ∀ β, lb β ∈ L := mem_rootList h hL
  have hinj : Function.Injective lb := fun β β' e => Subtype.ext (h.lab_injective hssJ (List.ofFn_injective e))
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨β₀, h0, -⟩ := hw (.inl ⟨0, by omega⟩)
  have h10 : m < 10 := by
    have := hL.bound _ (hlb β₀) j
    rw [← cw_eq, h0] at this
    exact (abs_lt.1 this).2
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  have hmem : ∀ β : rootSet J hJ.isTorus, lb β ∈ L.filter (fun l => SerreBound.cf D t.rank j l = (m : ℤ)) ↔ cw hred hJ a D j β.1 = m := fun β => by
    rw [List.mem_filter, decide_eq_true_iff, cw_eq]
    exact ⟨And.right, fun h => ⟨hlb β, h⟩⟩
  refine hno j ⟨m, by exact_mod_cast h10⟩ (Fin.lt_def.2 (by exact_mod_cast hm)) ⟨fun j => y (a j).1, i, ?_, fun x => ?_⟩
  · rw [level, List.map_map, ← List.sum_toFinset _ (hG.nodup.filter _), ← hsum]
    refine (Finset.sum_bij (fun β _ => lb β) (fun β hβ => ?_) (fun β _ β' _ e => hinj e) (fun l hl => ?_) fun β _ => (dot_coe h hD y β).symm).symm
    · exact List.mem_toFinset.2 ((hmem β).2 (Finset.mem_filter.1 hβ).2)
    · rw [List.mem_toFinset] at hl
      obtain ⟨β, rfl⟩ := exists_root_of_genFrom h L [] (by simp) hG.gen l (List.mem_filter.1 hl).1
      exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem β).1 hl⟩, rfl⟩
  · obtain ⟨β, h1, h3⟩ := hw x
    exact ⟨_, List.mem_map.2 ⟨lb β, (hmem β).2 h1, rfl⟩, (dot_coe h hD y β).trans h3⟩

end Group

/-! ### Excluding the weights -/

theorem wtE_eq (p i : ℕ) (x : Fin (p - 1) ⊕ Fin (p - 1)) : wtE p i x = wtE p 0 x * (p : ℤ) ^ i := by
  rcases x with j | j <;> simp [wtE]

theorem wtE_injective {p : ℕ} (hp : 0 < p) (i : ℕ) : Function.Injective (wtE p i) := fun x y h => by
  have h0 : ((p : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [wtE_eq, wtE_eq p i y] at h
  have h1 := mul_right_cancel₀ h0 h
  rcases x with x | x <;> rcases y with y | y <;> simp only [wtE, pow_zero, mul_one] at h1
  · rw [Fin.ext (show (x : ℕ) = y by omega)]
  · omega
  · omega
  · rw [Fin.ext (show (x : ℕ) = y by omega)]

/-- The number of weights of `E^[i]` with a property is at most the number of vectors in `S` whose value has this property. -/
theorem card_le_of_weights {p i : ℕ} (hp : 0 < p) {S : List (List ℤ)} {f : List ℤ → ℤ} (h : ∀ x : Fin (p - 1) ⊕ Fin (p - 1), ∃ l ∈ S, f l = wtE p i x) (P : ℤ → Prop)
    [DecidablePred P] : (Finset.univ.filter fun x => P (wtE p i x)).card ≤ (S.filter fun l => P (f l)).length := by
  choose l hl hf using h
  refine le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn l (fun x hx => ?_) fun x _ y _ e => wtE_injective hp i (by rw [← hf, ← hf, e])
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
  refine ⟨hl x, decide_eq_true ?_⟩
  rw [hf]; exact (Finset.mem_filter.1 hx).2

theorem not_hit_of_length {p r : ℕ} (hp : 0 < p) {S : List (List ℤ)} (h : S.length < 2 * (p - 1)) : ¬ Hit p r S := fun ⟨g, i, _, hw⟩ => by
  have h1 := card_le_of_weights hp hw fun _ => True
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, decide_true, List.filter_true] at h1
  omega

/-- The product of two vectors of natural numbers. -/
def dotN : List ℕ → List ℕ → ℕ
  | x :: l, y :: g => x * y + dotN l g
  | _, _ => 0

/-- All vectors of length `r` with entries less than `M`. -/
def allMod (M : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 => (List.range M).flatMap fun x => (allMod M r).map (x :: ·)

theorem mem_allMod {M : ℕ} : ∀ {r : ℕ} (g : Fin r → ℕ), (∀ s, g s < M) → List.ofFn g ∈ allMod M r
  | 0, g, _ => by simp [allMod]
  | r + 1, g, h => by
    rw [List.ofFn_succ]
    exact List.mem_flatMap.2 ⟨_, List.mem_range.2 (h 0), List.mem_map.2 ⟨_, mem_allMod _ fun s => h s.succ, rfl⟩⟩

theorem dotN_modEq {M : ℕ} (hM : 0 < M) : ∀ {r : ℕ} (l : List ℕ) (g : Fin r → ℤ),
    ((dotN l (List.ofFn fun s => (g s % M).toNat) : ℕ) : ℤ) ≡ dot (l.map Nat.cast) (List.ofFn g) [ZMOD M]
  | 0, l, g => by cases l <;> simp [dotN, dot]
  | r + 1, [], g => by simp [dotN, dot]
  | r + 1, x :: l, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.map_cons, dotN, dot, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact ((Int.mod_modEq _ _).mul_left _).add (dotN_modEq hM l fun s => g s.succ)

/-- The number of weights of `E` which are `c` modulo `M` after multiplication by `u`. -/
def cntE (p M u c : ℕ) : ℕ := (Finset.univ.filter fun x : Fin (p - 1) ⊕ Fin (p - 1) => wtE p 0 x * u % M = c).card

/-- The computation for the values modulo `M`. Here `v` is proportional to the sum of the vectors in `S`, and `T` is a list of the powers of `p` modulo `M`, each with the
numbers of weights of `E^[i]` in the residue classes. -/
def modChk (r : ℕ) (S : List (List ℕ)) (M : ℕ) (v : List ℕ) (T : List (ℕ × List ℕ)) : Bool :=
  (allMod M r).all fun g => dotN v g % M != 0 || T.all fun q => (List.range M).any fun c => decide ((S.filter fun l => dotN l g % M == c).length < q.2.getD c 0)

/-- **Reduction modulo `M`.** -/
theorem not_hit_of_mod {p r : ℕ} (hp : 0 < p) {S : List (List ℤ)} (S' : List (List ℕ)) (hS : S = S'.map (·.map Nat.cast)) (M : ℕ) (hM : 0 < M) (κ : ℕ) (hκ : κ ≠ 0) (v : List ℕ)
    (hv : ∀ s : Fin r, (S'.map (·.getD s 0)).sum = κ * v.getD s 0) (T : List (ℕ × List ℕ)) (h1 : ∃ q ∈ T, q.1 = 1 % M) (h2 : ∀ q ∈ T, ∃ q' ∈ T, q'.1 = q.1 * p % M)
    (h3 : ∀ q ∈ T, ∀ c < M, q.2.getD c 0 ≤ cntE p M q.1 c) (h : modChk r S' M v T = true) : ¬ Hit p r S := by
  rintro ⟨g, i, hsum, hw⟩
  subst hS
  set g' : Fin r → ℕ := fun s => (g s % M).toNat
  have hmod : ∀ l : List ℕ, ((dotN l (List.ofFn g') : ℕ) : ℤ) ≡ dot (l.map Nat.cast) (List.ofFn g) [ZMOD M] := fun l => dotN_modEq hM l g
  have hget : ∀ (l : List ℕ) (s : ℕ), (l.map (Nat.cast : ℕ → ℤ)).getD s 0 = (l.getD s 0 : ℕ) := fun l s => by
    rw [← Nat.cast_zero (R := ℤ), List.getD_map]
  -- the sum of the values
  have hv0 : dot (v.map Nat.cast) (List.ofFn g) = 0 := by
    have h4 : ∀ S : List (List ℕ), ((S.map (·.map Nat.cast)).map fun l => dot l (List.ofFn g)).sum = ∑ s : Fin r, ((S.map (·.getD s 0)).sum : ℕ) * g s := fun S => by
      induction S with
      | nil => simp
      | cons l S ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
        rw [ih, dot_ofFn]; simp only [hget]
    rw [h4] at hsum
    have hκ' : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ
    refine (mul_eq_zero.1 (Eq.trans ?_ hsum)).resolve_left hκ'
    rw [dot_ofFn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hget, hv, Nat.cast_mul, mul_assoc]
  -- the powers of `p`
  obtain ⟨q, hq, hqi⟩ : ∃ q ∈ T, q.1 = p ^ i % M := by
    clear hw
    induction i with
    | zero => exact h1
    | succ i ih =>
      obtain ⟨q, hq, e⟩ := ih
      obtain ⟨q', hq', e'⟩ := h2 q hq
      exact ⟨q', hq', by rw [e', e, pow_succ, Nat.mod_mul_mod]⟩
  have h4 := List.all_eq_true.1 h _ (mem_allMod g' fun s => by
    have := Int.emod_lt_of_pos (g s) (show (0 : ℤ) < M by omega)
    have := Int.emod_nonneg (g s) (show (M : ℤ) ≠ 0 by omega)
    change (g s % M).toNat < M
    omega)
  have h5 : dotN v (List.ofFn g') % M = 0 := by
    have := hmod v
    rw [hv0, Int.modEq_zero_iff_dvd] at this
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast this)
  rw [h5] at h4
  simp only [bne_self_eq_false, Bool.false_or] at h4
  obtain ⟨c, hc, h6⟩ := List.any_eq_true.1 (List.all_eq_true.1 h4 q hq)
  have h6 := of_decide_eq_true h6
  have hc := List.mem_range.1 hc
  refine absurd (h6.trans_le ((h3 q hq c hc).trans ?_)) (lt_irrefl _)
  have h7 := card_le_of_weights hp hw fun z => z % M = c
  have h8 : cntE p M q.1 c = (Finset.univ.filter fun x : Fin (p - 1) ⊕ Fin (p - 1) => wtE p i x % M = c).card := by
    unfold cntE
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [wtE_eq p i x, hqi, Int.natCast_emod, Nat.cast_pow]
    exact Eq.congr_left ((Int.mod_modEq _ _).mul_left _)
  rw [h8]
  refine h7.trans (le_of_eq ?_)
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun l _ => ?_
  have h9 : ((dotN l (List.ofFn g') % M : ℕ) : ℤ) = dot (l.map Nat.cast) (List.ofFn g) % M := by rw [Int.natCast_emod]; exact hmod l
  simp only [Function.comp_apply]
  rw [← h9, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact_mod_cast Iff.rfl

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
