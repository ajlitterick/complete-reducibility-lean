/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Operators

/-!
# Representations of `SL₂` with a basis of weight vectors: strings

We continue `Char.Operators`. Let `q = pⁱ` and let `E`, `F` be the parts of weight `2 q` and `-2 q` of `x(1)` and `y(1)`. On the weight spaces with weights `a q` one has `E F - F E = a`
without further assumptions (`comm_mul`).

* `string_ne_zero`: if `F v = 0` for a vector `v ≠ 0` of weight `m q`, `p ∤ m`, then `Eⁿ v ≠ 0` for `n + (m mod p) ≤ p`.
* `exists_string_up`, `exists_string_down`: let `S` be a set of basis elements with weights in `q ℤ`, closed under the steps of weight `± 2 q` of `x(1)`. If `S` has more elements of weight `m q` than of
  weight `(m - 2) q`, then it has elements of weight `(m + 2 n) q` for `n + (m mod p) ≤ p`; and the same with all signs changed.
* `length_le_of_strings_down`: several strings with distinct eigenvalues of `E F` need a weight space of sufficient dimension.
* `not_twice_top`, `not_short_string`: two special cases which need the parts of weight `2 p q` and `4 (p - 1) q`.
-/

open Matrix Polynomial SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped Classical

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

/-! ### Linear algebra -/

section Linear
variable {k : Type*} [Field k] {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP k p] {E F : Matrix κ κ k} {a : κ → ℤ}

/-- **Strings.** Here `F v = 0` for a vector `v` of weight `m`. -/
theorem string_rel (hE : ∀ x y, E x y ≠ 0 → a x = a y + 2) (hEF : ∀ x y, (E * F) x y - (F * E) x y = if x = y then (a x : k) else 0) {m : ℤ} {v : κ → k}
    (hvm : ∀ x, v x ≠ 0 → a x = m) (hF : F *ᵥ v = 0) (n : ℕ) : (∀ x, ((E ^ n) *ᵥ v) x ≠ 0 → a x = m + 2 * n) ∧ F *ᵥ ((E ^ (n + 1)) *ᵥ v) = -(((n + 1 : ℤ) * (m + n) : ℤ) : k) • ((E ^ n) *ᵥ v) := by
  have hsupp : ∀ n : ℕ, ∀ x, ((E ^ n) *ᵥ v) x ≠ 0 → a x = m + 2 * n := fun n => by
    induction n with
    | zero => intro x hx; rw [pow_zero, one_mulVec] at hx; rw [hvm x hx]; simp
    | succ n ih =>
      intro x hx
      rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct] at hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      rw [hE x y (left_ne_zero_of_mul hy), ih y (right_ne_zero_of_mul hy)]; push_cast; ring
  have hrel : ∀ (u : κ → k) (e : ℤ), (∀ x, u x ≠ 0 → a x = e) → F *ᵥ (E *ᵥ u) = E *ᵥ (F *ᵥ u) - (e : k) • u := fun u e hu => by
    funext x
    have h1 : ((E * F - F * E) *ᵥ u) x = (e : k) * u x := by
      rw [mulVec, dotProduct, Finset.sum_eq_single x]
      · rw [Matrix.sub_apply, hEF, ite_eq_left rfl]
        by_cases h0 : u x = 0
        · rw [h0, mul_zero, mul_zero]
        · rw [hu x h0]
      · intro y _ hy; rw [Matrix.sub_apply, hEF, ite_eq_right hy.symm, zero_mul]
      · simp
    rw [sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec] at h1
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h1
  have hkey : ∀ n : ℕ, F *ᵥ ((E ^ (n + 1)) *ᵥ v) = -(((n + 1 : ℤ) * (m + n) : ℤ) : k) • ((E ^ n) *ᵥ v) := fun n => by
    induction n with
    | zero =>
      rw [zero_add, pow_one, hrel v m hvm, hF, mulVec_zero, zero_sub, pow_zero, one_mulVec, ← neg_smul]
      congr 2; push_cast; ring
    | succ n ih =>
      rw [pow_succ' E (n + 1), ← mulVec_mulVec, hrel _ _ (hsupp (n + 1)), ih, mulVec_smul, mulVec_mulVec, ← pow_succ', ← sub_smul]
      congr 1; push_cast; ring
  exact ⟨hsupp n, hkey n⟩

/-- **Strings.** The vectors `Eⁿ v` are not zero for `n + (m mod p) ≤ p`. -/
theorem string_ne_zero (hE : ∀ x y, E x y ≠ 0 → a x = a y + 2) (hEF : ∀ x y, (E * F) x y - (F * E) x y = if x = y then (a x : k) else 0) {m : ℤ} {v : κ → k} (hv : v ≠ 0)
    (hvm : ∀ x, v x ≠ 0 → a x = m) (hF : F *ᵥ v = 0) (hm : ¬ (p : ℤ) ∣ m) (n : ℕ) (hn : n + m % p ≤ p) : (E ^ n) *ᵥ v ≠ 0 ∧ ∀ x, ((E ^ n) *ᵥ v) x ≠ 0 → a x = m + 2 * n := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm0 : 0 < m % p := lt_of_le_of_ne (Int.emod_nonneg _ hp.ne') fun h => hm (Int.dvd_of_emod_eq_zero h.symm)
  have hsupp := fun n => (string_rel hE hEF hvm hF n).1
  have hkey := fun n => (string_rel hE hEF hvm hF n).2
  refine ⟨?_, hsupp n⟩
  induction n with
  | zero => rwa [pow_zero, one_mulVec]
  | succ n ih =>
    intro h0
    have h1 := hkey n
    rw [h0, mulVec_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h2 | h2
    · rw [neg_eq_zero, CharP.intCast_eq_zero_iff k p] at h2
      push_cast at hn
      rcases (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).dvd_or_dvd h2 with h3 | h3
      · exact absurd (Int.le_of_dvd (by omega) h3) (by omega)
      · have h4 : (p : ℤ) ∣ m % p + n := by
          have := Int.emod_add_mul_ediv m p
          have h5 : m % p + n = m + n - p * (m / p) := by linear_combination this
          rw [h5]; exact dvd_sub h3 (dvd_mul_right _ _)
        exact absurd (Int.le_of_dvd (by omega) h4) (by omega)
    · exact ih (by push_cast at hn; omega) h2

/-- A matrix which maps the space of functions on a set to the space of functions on a smaller set has a kernel. -/
theorem exists_ker_of_card (hF : ∀ x y, F x y ≠ 0 → a y = a x + 2) {m : ℤ} (hc : (Finset.univ.filter fun x => a x = m - 2).card < (Finset.univ.filter fun x => a x = m).card) :
    ∃ v : κ → k, v ≠ 0 ∧ (∀ x, v x ≠ 0 → a x = m) ∧ F *ᵥ v = 0 := by
  let ext : ({x // a x = m} → k) →ₗ[k] (κ → k) :=
    { toFun := fun u x => if h : a x = m then u ⟨x, h⟩ else 0
      map_add' := fun u v => funext fun x => by by_cases h : a x = m <;> simp [h]
      map_smul' := fun t u => funext fun x => by by_cases h : a x = m <;> simp [h] }
  have hext : ∀ u (x : {x // a x = m}), ext u x.1 = u x := fun u x => dite_eq_left x.2
  have hext0 : ∀ u x, a x ≠ m → ext u x = 0 := fun u x hx => dite_eq_right hx
  let f : ({x // a x = m} → k) →ₗ[k] ({x // a x = m - 2} → k) := LinearMap.funLeft k k Subtype.val ∘ₗ F.mulVecLin ∘ₗ ext
  have h1 : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_subtype]; exact hc)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨ext u, fun h0 => hu0 (funext fun x => by rw [← hext u x, h0]; rfl), fun x hx => by by_contra h; exact hx (hext0 u x h), funext fun y => ?_⟩
  by_cases hy : a y = m - 2
  · exact congrFun (LinearMap.mem_ker.1 hu) ⟨y, hy⟩
  · rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h2 : F y x = 0
    · rw [h2, zero_mul]
    · have h3 := hF y x h2
      rw [hext0 u x (by omega), mul_zero]

/-- The same for sets of the same size, if the image is contained in the kernel of a functional. -/
theorem exists_ker_of_functional (hF : ∀ x y, F x y ≠ 0 → a y = a x + 2) {m : ℤ} (hc : (Finset.univ.filter fun x => a x = m - 2).card ≤ (Finset.univ.filter fun x => a x = m).card)
    {r : κ → k} (hr : ∃ x, a x = m - 2 ∧ r x ≠ 0) (hrF : ∀ y, a y = m → ∑ x, r x * F x y = 0) : ∃ v : κ → k, v ≠ 0 ∧ (∀ x, v x ≠ 0 → a x = m) ∧ F *ᵥ v = 0 := by
  obtain ⟨x₀, hx₀, hr₀⟩ := hr
  let ext : ({x // a x = m} → k) →ₗ[k] (κ → k) :=
    { toFun := fun u x => if h : a x = m then u ⟨x, h⟩ else 0
      map_add' := fun u v => funext fun x => by by_cases h : a x = m <;> simp [h]
      map_smul' := fun t u => funext fun x => by by_cases h : a x = m <;> simp [h] }
  have hext : ∀ u (x : {x // a x = m}), ext u x.1 = u x := fun u x => dite_eq_left x.2
  have hext0 : ∀ u x, a x ≠ m → ext u x = 0 := fun u x hx => dite_eq_right hx
  let g : (κ → k) →ₗ[k] ({x // a x = m - 2} → k) := LinearMap.funLeft k k Subtype.val
  let f : ({x // a x = m} → k) →ₗ[k] ({x // a x = m - 2} → k) := g ∘ₗ F.mulVecLin ∘ₗ ext
  have h0 : ∀ u y, a y ≠ m - 2 → (F *ᵥ ext u) y = 0 := fun u y hy => by
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h2 : F y x = 0
    · rw [h2, zero_mul]
    · have h3 := hF y x h2
      rw [hext0 u x (by omega), mul_zero]
  have h1 : LinearMap.ker f ≠ ⊥ := fun hker => by
    have hinj := LinearMap.ker_eq_bot.1 hker
    have h2 : Function.Surjective f := by
      have h3 : Module.finrank k ({x // a x = m} → k) = Module.finrank k ({x // a x = m - 2} → k) :=
        le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (by
          rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_subtype]; exact hc)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).1 hinj
    obtain ⟨u, hu⟩ := h2 (Pi.single ⟨x₀, hx₀⟩ 1)
    have h3 : ∑ y, r y * (F *ᵥ ext u) y = r x₀ := by
      rw [Finset.sum_eq_single x₀]
      · have h4 := congrFun hu ⟨x₀, hx₀⟩
        rw [Pi.single_eq_same] at h4
        rw [show (F *ᵥ ext u) x₀ = 1 from h4, mul_one]
      · intro y _ hy
        by_cases h5 : a y = m - 2
        · have h4 := congrFun hu ⟨y, h5⟩
          rw [Pi.single_eq_of_ne fun h => hy (congrArg Subtype.val h)] at h4
          rw [show (F *ᵥ ext u) y = 0 from h4, mul_zero]
        · rw [h0 u y h5, mul_zero]
      · simp
    refine hr₀ (h3.symm.trans ?_)
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h5 : a y = m
    · have h6 := hrF y h5
      rw [Finset.sum_congr rfl fun x _ => (mul_assoc (r x) (F x y) (ext u y)).symm, ← Finset.sum_mul, h6, zero_mul]
    · exact Finset.sum_eq_zero fun x _ => by rw [hext0 u y h5, mul_zero, mul_zero]
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨ext u, fun h0 => hu0 (funext fun x => by rw [← hext u x, h0]; rfl), fun x hx => by by_contra h; exact hx (hext0 u x h), funext fun y => ?_⟩
  by_cases hy : a y = m - 2
  · exact congrFun (LinearMap.mem_ker.1 hu) ⟨y, hy⟩
  · exact h0 u y hy

/-- **Several strings.** Let `F` map the weight `m` to `m - 2`. If the weight `t - 2 k` is more frequent than the weight `t - 2 k - 2`, there is a string from the first weight upwards to the weight `t`, if this is
possible modulo `p`. The vectors of weight `t` in these strings are eigenvectors of `E F` for the eigenvalues `-k (t - k - 1)`. If the eigenvalues are distinct, the number of these `k` is not greater than the
multiplicity of `t`. -/
theorem length_le_of_strings (hE : ∀ x y, E x y ≠ 0 → a x = a y + 2) (hF : ∀ x y, F x y ≠ 0 → a y = a x + 2) (hEF : ∀ x y, (E * F) x y - (F * E) x y = if x = y then (a x : k) else 0) (t : ℤ) (ks : List ℕ)
    (h1 : ∀ k ∈ ks, 0 < k ∧ ¬ (p : ℤ) ∣ t - 2 * k ∧ k + (t - 2 * k) % p ≤ p ∧ (Finset.univ.filter fun x => a x = t - 2 * k - 2).card < (Finset.univ.filter fun x => a x = t - 2 * k).card)
    (h2 : (ks.map fun k : ℕ => (k * (t - k - 1)) % (p : ℤ)).Nodup) : ks.length ≤ (Finset.univ.filter fun x => a x = t).card := by
  have key : ∀ j : Fin ks.length, ∃ u : κ → k, u ≠ 0 ∧ (∀ x, u x ≠ 0 → a x = t) ∧ (E * F) *ᵥ u = -(((ks.get j : ℤ) * (t - ks.get j - 1) : ℤ) : k) • u := fun j => by
    obtain ⟨h3, h4, h5, h6⟩ := h1 (ks.get j) (List.get_mem _ _)
    set n := ks.get j with hn
    obtain ⟨v, hv, hvm, hv0⟩ := exists_ker_of_card hF h6
    obtain ⟨h7, h8⟩ := string_ne_zero (p := p) hE hEF hv hvm hv0 h4 n h5
    refine ⟨_, h7, fun x hx => by rw [h8 x hx]; ring, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h9 := (string_rel hE hEF hvm hv0 m).2
    rw [← mulVec_mulVec, hm, h9, mulVec_smul, mulVec_mulVec, ← pow_succ']
    have hnm : (n : ℤ) = m + 1 := by exact_mod_cast hm
    congr 3
    rw [hnm]; push_cast; ring
  choose u hu hut hue using key
  have hli : LinearIndependent k u := by
    refine Module.End.eigenvectors_linearIndependent' (E * F).mulVecLin (fun j => -(((ks.get j : ℤ) * (t - ks.get j - 1) : ℤ) : k)) (fun j j' h => ?_) u fun j => ⟨Module.End.mem_eigenspace_iff.2 (hue j), hu j⟩
    have h3 := neg_injective h
    rw [CharP.intCast_eq_intCast k p] at h3
    have h4 := (List.nodup_iff_injective_get.1 h2) (a₁ := ⟨j, by simp⟩) (a₂ := ⟨j', by simp⟩) (by simpa [Int.ModEq] using h3)
    exact Fin.ext (by simpa using h4)
  let g : (κ → k) →ₗ[k] ({x // a x = t} → k) := LinearMap.funLeft k k Subtype.val
  have hli' : LinearIndependent k fun j => g (u j) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c (funext fun x => ?_)
    by_cases hx : a x = t
    · have := congrFun hc ⟨x, hx⟩
      simpa [g, LinearMap.funLeft_apply] using this
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply, by_contra fun h => hx (hut j x h), smul_zero]
  have h3 := hli'.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h3

end Linear

variable {k : Type*} [Field k] [IsAlgClosed k] {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {w : ι → ℤ} {D : ℕ}
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-! ### The commutator on weight spaces with weights in `q ℤ` -/

theorem coeff_mul_pow (i : ℕ) (l : ℕ) (G : k[X]) : ((1 + X) ^ (l * p ^ i) * G).coeff (p ^ i) = G.coeff (p ^ i) + (l : k) * G.coeff 0 := by
  have hq : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
  have : ExpChar k p := ExpChar.prime Fact.out
  have h1 : ((1 + X) ^ (l * p ^ i) : k[X]) = expand k (p ^ i) ((1 + X) ^ l) := by
    rw [mul_comm, pow_mul, add_pow_expChar_pow, one_pow, map_pow, map_add, map_one, expand_X]
  rw [h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hq, Finset.sum_eq_zero fun m hm => ?_]
  · have h2 : ((expand k (p ^ i)) ((1 + X) ^ l) : k[X]).coeff (p ^ i) = l := by
      have := coeff_expand_mul (R := k) hq ((1 + X) ^ l) 1
      rw [one_mul] at this
      rw [this, coeff_one_add_X_pow, Nat.choose_one_right]
    have h3 : ((expand k (p ^ i)) ((1 + X) ^ l) : k[X]).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, expand_eval, zero_pow hq.ne']; simp
    simp only [h2, h3, tsub_zero, tsub_self, one_mul, add_zero]
  · rw [Finset.mem_Ico] at hm
    simp only
    rw [coeff_expand hq, ite_eq_right (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)), zero_mul]

/-- **`E F - F E = a` on the weight space of weight `a q`.** -/
theorem comm_mul (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) {i : ℕ} {β' β : ι} {a : ℤ} (hw : w β' = a * (p ^ i : ℕ)) (hw' : w β = a * (p ^ i : ℕ)) :
    aC σ w β' β (p ^ i) - bC σ w β' β (p ^ i) = if β' = β then (a : k) else 0 := by
  obtain ⟨F, G, hF, hG, hFG⟩ := exists_poly_pair hd hx hy (hw.trans hw'.symm)
  rcases le_total 0 a with h0 | h0
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hw', show ((l : ℤ) * (p ^ i : ℕ)) = ((l * p ^ i : ℕ) : ℤ) by push_cast; ring] at hFG
    rw [← hF, ← hG, poly_pos hFG, coeff_mul_pow (p := p), hG 0, bC_zero hd hx hy (hw.trans hw'.symm)]
    split_ifs <;> simp
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    obtain rfl : a = -(l : ℤ) := by omega
    rw [hw', show (-(l : ℤ) * (p ^ i : ℕ)) = -((l * p ^ i : ℕ) : ℤ) by push_cast; ring] at hFG
    rw [← hF, ← hG, poly_neg hFG, coeff_mul_pow (p := p), hF 0, aC_zero hd hx hy (hw.trans hw'.symm)]
    split_ifs <;> simp

/-! ### Strings in a closed set -/

section Closed
variable {i : ℕ} {S : Finset ι} {a : ι → ℤ}

/-- The matrix of `E` on `S`. -/
noncomputable def matE (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (S : Finset ι) (a : ι → ℤ) : Matrix S S k := Matrix.of fun x y => if a x = a y + 2 then ent σ x y else 0

/-- The matrix of `F` on `S`. -/
noncomputable def matF (σ : SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (S : Finset ι) (a : ι → ℤ) : Matrix S S k := Matrix.of fun x y => if a y = a x + 2 then lowEnt σ x y else 0

theorem matE_ne {x y : S} (h : matE σ S a x y ≠ 0) : a x = a y + 2 := by
  by_contra h1; exact h (ite_eq_right h1)

theorem matF_ne {x y : S} (h : matF σ S a x y ≠ 0) : a y = a x + 2 := by
  by_contra h1; exact h (ite_eq_right h1)

variable (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) (ha : ∀ x ∈ S, w x = a x * (p ^ i : ℕ))
    (h1 : ∀ x ∈ S, ∀ y, ent σ y x ≠ 0 → w y = w x + 2 * (p ^ i : ℕ) → y ∈ S) (h2 : ∀ x ∈ S, ∀ y, ent σ x y ≠ 0 → w x = w y + 2 * (p ^ i : ℕ) → y ∈ S)
include hd hx hy ha h1 h2

theorem mat_comm (x y : S) : (matE σ S a * matF σ S a) x y - (matF σ S a * matE σ S a) x y = if x = y then (a x : k) else 0 := by
  have hq : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos i).ne'
  have hst : ∀ x ∈ S, ∀ y ∈ S, (a x = a y + 2 ↔ w x = w y + 2 * (p ^ i : ℕ)) := fun x hx y hy => by
    rw [ha x hx, ha y hy, ← add_mul]; exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hq h⟩
  by_cases hxy : a x = a y
  · have h3 := comm_mul (p := p) (i := i) (a := a x) hd hx hy (ha x x.2) (by rw [hxy]; exact ha y y.2)
    have e1 : aC σ w x y (p ^ i) = (matE σ S a * matF σ S a) x y := by
      refine ((Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => ?_).symm.trans (Finset.sum_coe_sort S _).symm).trans (Finset.sum_congr rfl fun δ _ => ?_)
      · split_ifs with h
        · by_cases h5 : ent σ x δ = 0
          · rw [h5, zero_mul]
          · exact absurd (h2 x x.2 δ h5 (by rw [ha x x.2, hxy, ← ha y y.2]; exact h)) hδ
        · rfl
      · change _ = (if a x = a δ + 2 then ent σ x δ else 0) * (if a y = a δ + 2 then lowEnt σ δ y else 0)
        rw [if_congr (hst y y.2 δ δ.2).symm rfl rfl, hxy]
        split_ifs <;> simp
    have e2 : bC σ w x y (p ^ i) = (matF σ S a * matE σ S a) x y := by
      refine ((Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => ?_).symm.trans (Finset.sum_coe_sort S _).symm).trans (Finset.sum_congr rfl fun δ _ => ?_)
      · split_ifs with h
        · by_cases h5 : ent σ δ y = 0
          · rw [h5, mul_zero]
          · exact absurd (h1 y y.2 δ h5 h) hδ
        · rfl
      · change _ = (if a δ = a x + 2 then lowEnt σ x δ else 0) * (if a δ = a y + 2 then ent σ δ y else 0)
        rw [if_congr (hst δ δ.2 y y.2).symm rfl rfl, hxy]
        split_ifs <;> simp
    rw [← e1, ← e2, h3]
    simp only [Subtype.ext_iff]
  · rw [ite_eq_right fun h => hxy (by rw [h]), Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro δ _
      by_contra h0
      have h3 := matF_ne (left_ne_zero_of_mul h0)
      have h4 := matE_ne (right_ne_zero_of_mul h0)
      omega
    · intro δ _
      by_contra h0
      have h3 := matE_ne (left_ne_zero_of_mul h0)
      have h4 := matF_ne (right_ne_zero_of_mul h0)
      omega

/-- **The trace**, without conditions on small steps. -/
theorem dvd_sum_closed : (p : ℤ) ∣ ∑ x ∈ S, a x := by
  have h3 : ∑ x : S, ((a x : ℤ) : k) = 0 := by
    have h4 : ∀ x : S, ((a x : ℤ) : k) = (matE σ S a * matF σ S a) x x - (matF σ S a * matE σ S a) x x := fun x => by
      rw [mat_comm hd hx hy ha h1 h2 x x, ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (Matrix.trace_mul_comm _ _)
  rw [← CharP.intCast_eq_zero_iff k p, Int.cast_sum, ← Finset.sum_coe_sort S]
  exact h3

/-- **Strings upwards.** -/
theorem exists_string_up {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (hc : (S.filter fun x => a x = m - 2).card < (S.filter fun x => a x = m).card) (n : ℕ) (hn : n + m % p ≤ p) :
    ∃ x ∈ S, a x = m + 2 * n := by
  have hcard : ∀ e, (Finset.univ.filter fun x : S => a x = e).card = (S.filter fun x => a x = e).card := fun e => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm]
  obtain ⟨v, hv, hvm, hv0⟩ := exists_ker_of_card (F := matF σ S a) (a := fun x : S => a x) (fun x y h => matF_ne h) (m := m) (by rw [hcard, hcard]; exact hc)
  obtain ⟨h3, h4⟩ := string_ne_zero (p := p) (fun x y h => matE_ne h) (fun x y => by rw [mat_comm hd hx hy ha h1 h2 x y]) hv hvm hv0 hm n hn
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h3
  exact ⟨x, x.2, h4 x hx⟩

/-- **Strings downwards.** -/
theorem exists_string_down {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (hc : (S.filter fun x => a x = -(m - 2)).card < (S.filter fun x => a x = -m).card) (n : ℕ) (hn : n + m % p ≤ p) :
    ∃ x ∈ S, a x = -(m + 2 * n) := by
  have hcard : ∀ e, (Finset.univ.filter fun x : S => -a x = e).card = (S.filter fun x => a x = -e).card := fun e => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm, neg_eq_iff_eq_neg]
  obtain ⟨v, hv, hvm, hv0⟩ := exists_ker_of_card (F := matE σ S a) (a := fun x : S => -a x) (fun x y h => by have := matE_ne h; omega) (m := m) (by rw [hcard, hcard]; exact hc)
  obtain ⟨h3, h4⟩ := string_ne_zero (p := p) (E := matF σ S a) (F := matE σ S a) (fun x y h => by have := matF_ne h; omega) (fun x y => by
    have := mat_comm hd hx hy ha h1 h2 x y
    rw [← neg_sub, this]
    split_ifs <;> simp) hv hvm hv0 hm n hn
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h3
  exact ⟨x, x.2, by have := h4 x hx; omega⟩

/-- **Several strings downwards.** -/
theorem length_le_of_strings_down (t : ℤ) (ks : List ℕ)
    (h3 : ∀ k ∈ ks, 0 < k ∧ ¬ (p : ℤ) ∣ -t - 2 * k ∧ k + (-t - 2 * k) % p ≤ p ∧ (S.filter fun x => a x = t + 2 * k + 2).card < (S.filter fun x => a x = t + 2 * k).card)
    (h4 : (ks.map fun k : ℕ => (k * (-t - k - 1)) % (p : ℤ)).Nodup) : ks.length ≤ (S.filter fun x => a x = t).card := by
  have hcard : ∀ e, (Finset.univ.filter fun x : S => -a x = e).card = (S.filter fun x => a x = -e).card := fun e => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm, neg_eq_iff_eq_neg]
  have h5 := length_le_of_strings (p := p) (E := matF σ S a) (F := matE σ S a) (a := fun x : S => -a x) (fun x y h => by have := matF_ne h; omega) (fun x y h => by have := matE_ne h; omega) (fun x y => by
    have := mat_comm hd hx hy ha h1 h2 x y
    rw [← neg_sub, this]
    split_ifs <;> simp) (-t) ks (fun k hk => by
      obtain ⟨h5, h6, h7, h8⟩ := h3 k hk
      refine ⟨h5, h6, h7, ?_⟩
      rw [hcard, hcard, show -(-t - 2 * (k : ℤ) - 2) = t + 2 * k + 2 by ring, show -(-t - 2 * (k : ℤ)) = t + 2 * k by ring]; exact h8) h4
  rwa [hcard, neg_neg] at h5

end Closed

/-! ### Two special cases -/

/-- A composite of two parts of `x(1)`, as a sum of products of entries. -/
theorem sum_ent_ent (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (m n : ℕ) (x z : ι) (hw : w x = w z + 2 * (m + n : ℕ)) :
    ∑ y, (if w x = w y + 2 * m then ent σ x y else 0) * (if w y = w z + 2 * n then ent σ y z else 0) = ((m + n).choose n : k) * ent σ x z := by
  have hR : ∀ N y, op σ w N (Pi.single z 1) y = if w y = w z + 2 * N then ent σ y z else 0 := fun N y => by
    rw [op_apply, Finset.sum_eq_single z (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
  have h1 := congrFun (op_op hd hx m n (Pi.single z 1)) x
  rw [Pi.smul_apply, smul_eq_mul, hR, ite_eq_left hw, op_apply] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun y _ => by rw [hR]

/-- **The weight `2 p q` on the top.** Let `S` be closed under all steps, let `2 p q` be the highest weight, and suppose that `(2 p - 2) q` is not a weight. If the multiplicity of `-2 q` is not less than the
multiplicity of `0`, then all `-(2 + 2 n) q`, `n ≤ p - 2`, are weights. For the part of weight `2 p q` of `x(1)` is not zero on the weight space of weight `0`, but it is zero on the image of `E`. -/
theorem not_twice_top (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) (hodd : Odd p) {i : ℕ} {S : Finset ι} {a : ι → ℤ}
    (ha : ∀ x ∈ S, w x = a x * (p ^ i : ℕ)) (h1 : ∀ x ∈ S, ∀ y, ent σ y x ≠ 0 → y ∈ S) (h2 : ∀ x ∈ S, ∀ y, ent σ x y ≠ 0 → y ∈ S) {x₀ : ι} (hx₀ : x₀ ∈ S) (hx₀' : a x₀ = 2 * p)
    (htop : ∀ x ∈ S, a x ≤ 2 * p) (hgap : ∀ x ∈ S, a x ≠ 2 * p - 2) (hc : (S.filter fun x => a x = 0).card ≤ (S.filter fun x => a x = -2).card) (n : ℕ) (hn : n + 2 ≤ p) :
    ∃ x ∈ S, a x = -(2 + 2 * n) := by
  have hp : 2 < p := by
    rcases (Fact.out : p.Prime).two_le.eq_or_lt with h | h
    · rw [← h] at hodd; exact absurd hodd (by decide)
    · exact h
  have hq : (0 : ℤ) < (p ^ i : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos i
  have hq1 : 0 < p ^ (i + 1) := pow_pos (Fact.out : p.Prime).pos _
  have hpq : ((p ^ (i + 1) : ℕ) : ℤ) = p * (p ^ i : ℕ) := by push_cast; ring
  have hwx : w x₀ = 2 * (p ^ (i + 1) : ℕ) := by rw [ha _ hx₀, hx₀', hpq]; ring
  obtain ⟨y₀, h3, h4⟩ := exists_below (p := p) (i := i + 1) (m := 2) (s := 0) hd hx hy hq1 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) (x := x₀) (by rw [hwx]; push_cast; ring)
    fun z n hn _ h5 h6 => by
      have h7 := htop z (h1 _ hx₀ _ h5)
      rw [ha z (h1 _ hx₀ _ h5), ha _ hx₀, hx₀'] at h6
      nlinarith
  have hy₀ := h2 _ hx₀ _ h4
  have hy₀' : a y₀ = 0 := by
    rw [hwx, ha _ hy₀] at h3
    have : a y₀ * (p ^ i : ℕ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hq.ne'
  have hcard : ∀ e, (Finset.univ.filter fun x : S => -a x = e).card = (S.filter fun x => a x = -e).card := fun e => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm, neg_eq_iff_eq_neg]
  obtain ⟨v, hv, hvm, hv0⟩ := exists_ker_of_functional (F := matE σ S a) (a := fun x : S => -a x) (fun x y h => by have := matE_ne h; omega) (m := 2)
      (by rw [hcard, hcard]; exact hc) (r := fun x => if a x = 0 then ent σ x₀ x else 0) ⟨⟨y₀, hy₀⟩, by simp [hy₀'], by simpa [hy₀'] using h4⟩ fun z hz => by
    have hz' : a z = -2 := by omega
    have hwz : w x₀ = w z + 2 * (p ^ (i + 1) + p ^ i : ℕ) := by rw [ha _ hx₀, ha _ z.2, hx₀', hz', Nat.cast_add, hpq]; ring
    -- the entry of weight `2 (p + 1) q` is zero
    have h5 : ent σ x₀ z = 0 := by
      have h6 := sum_ent_ent hd hx (p ^ i) (p ^ (i + 1)) x₀ z (by rw [hwz]; push_cast; ring)
      rw [Finset.sum_eq_zero fun y _ => ?_] at h6
      · refine (mul_eq_zero.1 h6.symm).resolve_left fun h7 => ?_
        have h8 : (p ^ i + p ^ (i + 1)).choose (p ^ (i + 1)) ≡ 1 [MOD p] := by
          have h9 := choose_pow_mul (p := p) i (p + 1) p
          rw [show p ^ i * (p + 1) = p ^ i + p ^ (i + 1) by ring, show p ^ i * p = p ^ (i + 1) by ring, Nat.choose_succ_self_right] at h9
          exact h9.trans (Nat.add_mod_left p 1)
        rw [(CharP.natCast_eq_natCast k p).2 h8, Nat.cast_one] at h7
        exact one_ne_zero h7
      · split_ifs with h7 h8
        · by_cases h9 : ent σ x₀ y = 0
          · rw [h9, zero_mul]
          · have h10 := h2 _ hx₀ _ h9
            rw [ha _ hx₀, ha _ h10, hx₀'] at h7
            exact absurd (mul_right_cancel₀ hq.ne' (show a y * (p ^ i : ℕ) = (2 * p - 2) * (p ^ i : ℕ) by linarith)) (hgap y h10)
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [mul_zero]
    have h6 := sum_ent_ent hd hx (p ^ (i + 1)) (p ^ i) x₀ z hwz
    rw [h5, mul_zero, ← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S] at h6
    · refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h6
      change _ * (if a y = a z + 2 then ent σ y z else 0) = _
      have e1 : (w x₀ = w y + 2 * (p ^ (i + 1) : ℕ)) ↔ a y = 0 := by
        rw [hwx, ha _ y.2]
        exact ⟨fun h => (mul_eq_zero.1 (show a y * (p ^ i : ℕ) = 0 by linarith)).resolve_right hq.ne', fun h => by rw [h]; ring⟩
      have e2 : (w y = w z + 2 * (p ^ i : ℕ)) ↔ a y = a z + 2 := by
        rw [ha _ y.2, ha _ z.2, ← add_mul]; exact ⟨fun h => mul_right_cancel₀ hq.ne' h, fun h => by rw [h]⟩
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    · intro y _ hy
      split_ifs with h7
      · by_cases h9 : ent σ x₀ y = 0
        · rw [h9, zero_mul]
        · exact absurd (h2 _ hx₀ _ h9) hy
      all_goals simp
  have hm : (2 : ℤ) % p = 2 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp)
  obtain ⟨h5, h6⟩ := string_ne_zero (p := p) (E := matF σ S a) (F := matE σ S a) (fun x y h => by have := matF_ne h; omega) (fun x y => by
    have := mat_comm (p := p) (i := i) hd hx hy ha (fun x hx y h _ => h1 x hx y h) (fun x hx y h _ => h2 x hx y h) x y
    rw [← neg_sub, this]
    split_ifs <;> simp) hv hvm hv0 (fun h => by have := Int.emod_eq_zero_of_dvd h; omega) n (by rw [hm]; exact_mod_cast hn)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h5
  exact ⟨x, x.2, by have := h6 x hx; omega⟩

/-- **A short string below the lowest weight of the composition factor.** Suppose that all weights are in `q ℤ` and that `L((p - 2) q + p q)` is a composition factor. If the weight `-2 (p - 1) q` has multiplicity one, then it is
not possible that `-(2 (p - 1) + 4) q` is a weight and `-(2 (p - 1) + 6) q` is not a weight. For then `E²` maps the weight space of weight `-(2 (p - 1) + 4) q` onto the weight space of weight `-2 (p - 1) q`,
and `E^(p - 2)` is zero on it, since `E^p = 0`. -/
theorem not_short_string (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) (hy : PolyLE D fun t => σ (lower t)) (hodd : Odd p) {i : ℕ} (h : HasLink p i σ ⊤) {a : ι → ℤ}
    (ha : ∀ x, w x = a x * (p ^ i : ℕ)) {x₀ x₁ : ι} (hx₀ : ∀ x, a x = -(2 * (p - 1 : ℕ)) → x = x₀) (hx₁ : a x₁ = -(2 * (p - 1 : ℕ) + 4)) (hno : ∀ x, a x ≠ -(2 * (p - 1 : ℕ) + 6)) : False := by
  have hp : 2 < p := by
    rcases (Fact.out : p.Prime).two_le.eq_or_lt with h | h
    · rw [← h] at hodd; exact absurd hodd (by decide)
    · exact h
  have hq : (0 : ℤ) < (p ^ i : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos i
  have hst : ∀ x y, (w x = w y + 2 * (p ^ i : ℕ)) ↔ a x = a y + 2 := fun x y => by
    rw [ha x, ha y, ← add_mul]; exact ⟨fun h => mul_right_cancel₀ hq.ne' h, fun h => by rw [h]⟩
  let E : Matrix ι ι k := Matrix.of fun x y => if w x = w y + 2 * (p ^ i : ℕ) then ent σ x y else 0
  let F : Matrix ι ι k := Matrix.of fun x y => if w y = w x + 2 * (p ^ i : ℕ) then lowEnt σ x y else 0
  have hop : ∀ v, E *ᵥ v = op σ w (p ^ i) v := fun v => rfl
  have hE : ∀ x y, E x y ≠ 0 → a x = a y + 2 := fun x y h => by
    rw [← hst]; by_contra h1; exact h (ite_eq_right h1)
  have hF : ∀ x y, F x y ≠ 0 → a y = a x + 2 := fun x y h => by
    rw [← hst]; by_contra h1; exact h (ite_eq_right h1)
  have hEF : ∀ x y, (E * F) x y - (F * E) x y = if x = y then (a x : k) else 0 := fun x y => by
    by_cases hxy : a x = a y
    · have h3 := comm_mul (p := p) (i := i) (a := a x) hd hx hy (ha x) (by rw [hxy]; exact ha y)
      have e1 : aC σ w x y (p ^ i) = (E * F) x y := Finset.sum_congr rfl fun δ _ => by
        change _ = (if w x = w δ + 2 * (p ^ i : ℕ) then ent σ x δ else 0) * (if w y = w δ + 2 * (p ^ i : ℕ) then lowEnt σ δ y else 0)
        rw [ha x, hxy, ← ha y]; split_ifs <;> simp
      have e2 : bC σ w x y (p ^ i) = (F * E) x y := Finset.sum_congr rfl fun δ _ => by
        change _ = (if w δ = w x + 2 * (p ^ i : ℕ) then lowEnt σ x δ else 0) * (if w δ = w y + 2 * (p ^ i : ℕ) then ent σ δ y else 0)
        rw [ha x, hxy, ← ha y]; split_ifs <;> simp
      rw [← e1, ← e2, h3]
    · rw [ite_eq_right fun h => hxy (by rw [h]), Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro δ _
        by_contra h0
        have h3 := hF _ _ (left_ne_zero_of_mul h0)
        have h4 := hE _ _ (right_ne_zero_of_mul h0)
        omega
      · intro δ _
        by_contra h0
        have h3 := hE _ _ (left_ne_zero_of_mul h0)
        have h4 := hF _ _ (right_ne_zero_of_mul h0)
        omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by rw [Nat.cast_sub (by omega)]; rfl
  have hmod : (-(2 * (p - 1 : ℕ) + 4) : ℤ) % p = p - 2 := by
    rw [hp1, show (-(2 * ((p : ℤ) - 1) + 4)) = (p - 2) + p * (-3) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  obtain ⟨h1, h2⟩ := string_ne_zero (p := p) (v := Pi.single x₁ 1) hE (fun x y => by rw [hEF]) (fun h0 => one_ne_zero (α := k) (by rw [← Pi.single_eq_same (M := fun _ => k) x₁ 1, h0]; rfl)) (fun x hx => by
      by_cases h3 : x = x₁
      · rw [h3, hx₁]
      · exact absurd (Pi.single_eq_of_ne h3 _) hx) (funext fun x => by
      rw [mulVec, dotProduct, Finset.sum_eq_single x₁ (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
      by_contra h3
      have h4 := hF _ _ h3
      exact hno x (by rw [hx₁] at h4; omega)) (fun h3 => by have := Int.emod_eq_zero_of_dvd h3; omega) 2 (by rw [hmod]; push_cast; omega)
  rw [pow_two, ← mulVec_mulVec] at h1 h2
  set u := E *ᵥ (E *ᵥ (Pi.single x₁ 1 : ι → k)) with hu
  have hu0 : ∀ x, x ≠ x₀ → u x = 0 := fun x hx3 => by
    by_contra h3; exact hx3 (hx₀ x (by rw [h2 x h3]; push_cast; ring))
  have hux : u x₀ ≠ 0 := fun h3 => h1 (funext fun x => by
    by_cases h4 : x = x₀
    · rw [h4]; exact h3
    · exact hu0 x h4)
  obtain ⟨z, hz, hz'⟩ := exists_top hd hy h
  have hzu : z = (z x₀ / u x₀) • u := funext fun x => by
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h4 : x = x₀
    · rw [h4, div_mul_cancel₀ _ hux]
    · rw [hu0 x h4, mul_zero]
      by_contra h5
      refine h4 (hx₀ x (mul_right_cancel₀ hq.ne' ?_))
      rw [← ha x, hz x h5]; push_cast; ring
  -- `E^p = 0`
  have hEp : (op σ w (p ^ i) ^ (p - 2)) u = 0 := by
    have h3 : u = (op σ w (p ^ i) ^ 2) (Pi.single x₁ 1) := by
      rw [hu, hop, hop, pow_two]; rfl
    obtain ⟨y, -, h4⟩ := op_pow (k := k) hd hx i 0 (by omega) 0 (.inl rfl) (Pi.single x₁ 1) (p - 1) (by omega)
    rw [show p ^ i * (0 + 0) = 0 by simp, op_zero hd hx] at h4
    rw [h3, ← mul_apply_eq_comp, ← pow_add, show p - 2 + 2 = p - 1 + 1 by omega, pow_succ', mul_apply_eq_comp, h4, map_smul, op_op hd hx]
    have h5 : ((p ^ i + p ^ i * (p - 1 + 0 + 0)).choose (p ^ i * (p - 1 + 0 + 0)) : k) = 0 := by
      have h6 := choose_pow_mul (p := p) i p (p - 1)
      have h7 : p.choose (p - 1) = p := by
        have := Nat.choose_succ_self_right (p - 1)
        rwa [Nat.sub_add_cancel (by omega)] at this
      rw [h7] at h6
      have h8 : p ^ i + p ^ i * (p - 1 + 0 + 0) = p ^ i * p := by
        rw [add_zero, add_zero, show p ^ i + p ^ i * (p - 1) = p ^ i * (p - 1 + 1) by ring, Nat.sub_add_cancel (by omega)]
      rw [h8, add_zero, add_zero, (CharP.natCast_eq_natCast k p).2 h6, CharP.cast_eq_zero]
    rw [h5, zero_smul, smul_zero]
  obtain ⟨y, hy0, h3⟩ := op_factor hd hx i (p - 2) 0 (by omega) z
  refine smul_ne_zero hy0 hz' (h3.symm.trans ?_)
  rw [hzu, map_smul, hEp, smul_zero, map_zero, map_zero]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
