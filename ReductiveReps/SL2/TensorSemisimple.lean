/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.Tensor

/-!
# Semisimple tensor products for `SL₂`: the theorem for operators

* `simp k c`: the simple module of highest weight `c < p`, with basis `b 0, …, b c`;
* `ss_of_tens_simp`: `simp k c` can be removed from a semisimple tensor product if `c < p - 1`;
* `triv_eq_top`: if `p` is odd and `F ⊗ simp k (p - 1)` is semisimple then `X₁` and `Y₁` act trivially on `F`.

If `c < p - 1` then `c + 1 ≠ 0` in `k`, and `simp k c` can be removed from a semisimple tensor product with a trace, as in Serre's
theorem. If `c = p - 1` we show that `X₁` and `Y₁` act trivially on the other factor.
-/

open TensorProduct

namespace SL2Family

variable {k : Type*} [Field k]

/-! ### Simple modules -/

/-- The underlying space of `simp k c`. -/
abbrev Sp (k : Type*) (c : ℕ) := Fin (c + 1) → k

/-- The basis vectors, and zero for `i > c`. -/
def b (k : Type*) [Field k] (c i : ℕ) : Sp k c := if h : i < c + 1 then Pi.single ⟨i, h⟩ 1 else 0

theorem b_of_lt {c i : ℕ} (h : c < i) : b k c i = 0 := dite_eq_right (by omega)

theorem b_fin {c : ℕ} (i : Fin (c + 1)) : b k c i = Pi.single i 1 := dite_eq_left i.2

theorem b_ext {c : ℕ} {M : Type*} [AddCommGroup M] [Module k M] {f g : Sp k c →ₗ[k] M} (h : ∀ i ≤ c, f (b k c i) = g (b k c i)) :
    f = g := by
  refine (Pi.basisFun k (Fin (c + 1))).ext fun i => ?_
  rw [Pi.basisFun_apply, ← b_fin]; exact h _ (by omega)

/-- The linear map with given values on the basis. -/
noncomputable def lin {c : ℕ} {M : Type*} [AddCommGroup M] [Module k M] (f : ℕ → M) : Sp k c →ₗ[k] M :=
  (Pi.basisFun k (Fin (c + 1))).constr k fun i => f i

theorem lin_b {c : ℕ} {M : Type*} [AddCommGroup M] [Module k M] (f : ℕ → M) {i : ℕ} (hi : i ≤ c) : lin (k := k) (c := c) f (b k c i) = f i := by
  have : b k c i = Pi.basisFun k (Fin (c + 1)) ⟨i, by omega⟩ := by rw [Pi.basisFun_apply]; exact dite_eq_left _
  rw [this, lin, Module.Basis.constr_basis]

/-- The module of highest weight `c` and dimension `c + 1`. It is simple for `c < p`, but in general not for `c ≥ p`. -/
noncomputable def simp (k : Type*) [Field k] (c : ℕ) : OperatorFamily k (Sp k c) where
  X n := lin fun i => if n ≤ i then ((c - i + n).choose n : k) • b k c (i - n) else 0
  Y n := lin fun i => ((i + n).choose n : k) • b k c (i + n)

theorem simp_X {c i n : ℕ} (hi : i ≤ c) (hn : n ≤ i) : (simp k c).X n (b k c i) = ((c - i + n).choose n : k) • b k c (i - n) := by
  rw [simp]; dsimp only; rw [lin_b _ hi, ite_eq_left hn]

theorem simp_X_of_lt {c i n : ℕ} (hn : i < n) : (simp k c).X n (b k c i) = 0 := by
  rcases le_or_gt i c with hi | hi
  · rw [simp]; dsimp only; rw [lin_b _ hi, ite_eq_right (by omega)]
  · rw [b_of_lt hi, map_zero]

theorem simp_Y {c i : ℕ} (n : ℕ) : (simp k c).Y n (b k c i) = ((i + n).choose n : k) • b k c (i + n) := by
  rcases le_or_gt i c with hi | hi
  · rw [simp]; dsimp only; rw [lin_b _ hi]
  · rw [b_of_lt hi, map_zero, b_of_lt (by omega), smul_zero]

theorem simp_h {c i : ℕ} (hi : i ≤ c) : (simp k c).h (b k c i) = ((c : k) - 2 * i) • b k c i := by
  rw [OperatorFamily.h_apply, simp_Y, map_smul]
  have h1 : ((c - i : ℕ) : k) = c - i := Nat.cast_sub hi
  have e1 : (simp k c).Y 1 ((simp k c).X 1 (b k c i)) = ((i : k) * (c - i + 1)) • b k c i := by
    rcases i with _ | i
    · rw [simp_X_of_lt (by omega)]; simp
    · rw [simp_X hi (by omega), map_smul, simp_Y, Nat.add_sub_cancel, smul_smul]
      congr 1
      simp only [Nat.choose_one_right]; push_cast [h1]; ring
  have e2 : (((i + 1).choose 1 : ℕ) : k) • (simp k c).X 1 (b k c (i + 1)) = (((i : k) + 1) * (c - i)) • b k c i := by
    rcases (by omega : i + 1 ≤ c ∨ i = c) with h | h
    · rw [simp_X h (by omega), Nat.add_sub_cancel, smul_smul]
      have : c - (i + 1) + 1 = c - i := by omega
      rw [this]; congr 1
      simp only [Nat.choose_one_right]; push_cast [h1]; ring
    · rw [b_of_lt (by omega), h]; simp
  rw [e1, e2, ← sub_smul]; congr 1; ring

theorem lev_simp {p q : ℕ} [CharP k p] (hp : p.Prime) (hle : p ≤ q) (c : ℕ) : Lev p q (simp k c) := by
  have lift : ∀ {f g : Sp k c →ₗ[k] Sp k c}, (∀ i ≤ c, f (b k c i) = g (b k c i)) → ∀ v, f v = g v := fun h v => by rw [b_ext h]
  have mulX : ∀ N a m : ℕ, ((N + m).choose m : k) * ((N + m + a).choose a : k) = ((a + m).choose a : k) * ((N + (a + m)).choose (a + m) : k) := by
    intro N a m
    have h := Nat.choose_mul (n := N + (a + m)) (k := a + m) (s := a) (by omega)
    rw [show N + (a + m) - a = N + m by omega, show a + m - a = m by omega] at h
    rw [show N + m + a = N + (a + m) by omega, mul_comm, mul_comm ((a + m).choose a : k)]
    exact_mod_cast congrArg (Nat.cast (R := k)) h.symm
  have pas : ∀ N n : ℕ, ((n : k) + 1) * ((N + n).choose (n + 1) : k) = N * ((N + n).choose n : k) := fun N n => by
    have h := Nat.choose_succ_right_eq (N + n) n
    rw [Nat.add_sub_cancel] at h
    have := congrArg (Nat.cast (R := k)) h
    push_cast at this; linear_combination this
  have pas2 : ∀ N n : ℕ, ((N + n + 1).choose (n + 1) : k) = ((N + n).choose n : k) + ((N + n).choose (n + 1) : k) := fun N n => by
    rw [Nat.choose_succ_succ]; push_cast; rfl
  refine DividedPowerRelations.lev hle ⟨?_, ?_, fun a m => ?_, fun a m => ?_⟩ (fun n => ?_) (fun n => ?_) ?_
  · refine lift (g := LinearMap.id) fun i hi => ?_
    rw [simp_X hi (Nat.zero_le _)]; simp
  · refine lift (g := LinearMap.id) fun i hi => ?_
    rw [simp_Y]; simp
  · refine lift (f := (simp k c).X a ∘ₗ (simp k c).X m) (g := ((a + m).choose a : k) • (simp k c).X (a + m)) fun i hi => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply]
    by_cases hm : m ≤ i
    · rw [simp_X hi hm, map_smul]
      by_cases ha : a + m ≤ i
      · rw [simp_X hi ha, simp_X (by omega) (by omega), smul_smul, smul_smul, show c - (i - m) + a = c - i + m + a by omega,
          mulX, show i - m - a = i - (a + m) by omega]
      · rw [simp_X_of_lt (by omega), simp_X_of_lt (by omega), smul_zero, smul_zero]
    · rw [simp_X_of_lt (by omega), simp_X_of_lt (by omega), map_zero, smul_zero]
  · refine lift (f := (simp k c).Y a ∘ₗ (simp k c).Y m) (g := ((a + m).choose a : k) • (simp k c).Y (a + m)) fun i hi => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, simp_Y, simp_Y, map_smul, simp_Y, smul_smul, smul_smul, mulX,
      show i + m + a = i + (a + m) by omega]
  · refine lift (f := (simp k c).X (n + 1) ∘ₗ (simp k c).Y 1)
      (g := (simp k c).Y 1 ∘ₗ (simp k c).X (n + 1) + (simp k c).h ∘ₗ (simp k c).X n - (n : k) • (simp k c).X n) fun i hi => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [simp_Y, map_smul]
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hN : i + N - i = N := by omega
    by_cases hn : n ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [simp_X hi hn, map_smul, simp_h (by omega), hN, show n + j - n = j by omega]
      have e1 : (simp k (n + j + N)).X (n + 1) (b k _ (n + j + 1)) = ((N + n).choose (n + 1) : k) • b k _ j := by
        rcases N with _ | N
        · rw [b_of_lt (by omega), map_zero, Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [simp_X (by omega) (by omega), show n + j + (N + 1) - (n + j + 1) + (n + 1) = N + 1 + n by omega,
            show n + j + 1 - (n + 1) = j by omega]
      have e2 : (simp k (n + j + N)).Y 1 ((simp k (n + j + N)).X (n + 1) (b k _ (n + j))) =
          ((j : k) * ((N + n + 1).choose (n + 1) : k)) • b k _ j := by
        rcases j with _ | j
        · rw [simp_X_of_lt (by omega)]; simp
        · rw [simp_X (by omega) (by omega), show n + (j + 1) + N - (n + (j + 1)) + (n + 1) = N + n + 1 by omega,
            show n + (j + 1) - (n + 1) = j by omega, map_smul, simp_Y, smul_smul, Nat.choose_one_right]
          congr 1; push_cast; ring
      rw [e1, e2, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      rw [Nat.choose_one_right, pas2]; push_cast
      linear_combination pas N n
    · rw [simp_X_of_lt (by omega : i < n + 1), simp_X_of_lt (by omega : i < n)]
      rcases (by omega : i + 1 < n + 1 ∨ i + 1 = n + 1) with h | h
      · rw [simp_X_of_lt h]; simp
      · omega
  · refine lift (f := (simp k c).X 1 ∘ₗ (simp k c).Y (n + 1))
      (g := (simp k c).Y (n + 1) ∘ₗ (simp k c).X 1 + (simp k c).Y n ∘ₗ (simp k c).h - (n : k) • (simp k c).Y n) fun i hi => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [simp_Y, map_smul, simp_h hi, map_smul, simp_Y]
    have e1 : (simp k c).X 1 (b k c (i + (n + 1))) = ((c : k) - i - n) • b k c (i + n) := by
      rcases (by omega : i + n + 1 ≤ c ∨ c = i + n ∨ c < i + n) with h | h | h
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [simp_X (by omega) (by omega), Nat.choose_one_right, show i + (n + 1) - 1 = i + n by omega,
          show i + n + 1 + M - (i + (n + 1)) + 1 = M + 1 by omega]
        congr 1; push_cast; ring
      · rw [b_of_lt (by omega : c < i + (n + 1)), map_zero, h]; push_cast
        rw [show ((i : k) + n - i - n) = 0 by ring, zero_smul]
      · rw [b_of_lt (by omega : c < i + (n + 1)), b_of_lt h]; simp
    have e2 : (simp k c).Y (n + 1) ((simp k c).X 1 (b k c i)) = (((c : k) - i + 1) * ((i + n).choose (n + 1) : k)) • b k c (i + n) := by
      rcases i with _ | i
      · rw [simp_X_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [simp_X hi (by omega), map_smul, simp_Y, Nat.add_sub_cancel, smul_smul, Nat.choose_one_right,
          show i + 1 + M - (i + 1) + 1 = M + 1 by omega, show i + (n + 1) = i + 1 + n by omega]
        congr 1; push_cast; ring
    rw [e1, e2, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    rw [show i + (n + 1) = i + n + 1 by omega, pas2]
    linear_combination -(pas i n)
  · have hpow : ∀ (n i : ℕ), i ≤ c → ((simp k c).h ^ n) (b k c i) = ((c : k) - 2 * i) ^ n • b k c i := fun n i hi => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, simp_h hi, smul_smul, pow_succ]
    refine lift fun i hi => ?_
    rw [hpow _ _ hi, simp_h hi]
    congr 1
    have : Fact p.Prime := ⟨hp⟩
    have h1 : ∀ x : ZMod p, (ZMod.castHom (dvd_refl p) k x) ^ p = ZMod.castHom (dvd_refl p) k x := fun x => by
      rw [← map_pow, ZMod.pow_card]
    have h2 : ((c : k) - 2 * i) = ZMod.castHom (dvd_refl p) k ((c : ZMod p) - 2 * i) := by
      rw [map_sub, map_mul, map_natCast, map_natCast, map_ofNat]
    rw [h2, h1]

/-- The coordinate of `b j`. -/
def co (k : Type*) [Field k] (c j : ℕ) : Sp k c →ₗ[k] k := if h : j < c + 1 then LinearMap.proj ⟨j, h⟩ else 0

theorem co_b {c i j : ℕ} (hj : j ≤ c) : co k c j (b k c i) = if i = j then 1 else 0 := by
  rw [co, dite_eq_left (by omega)]
  rcases le_or_gt i c with hi | hi
  · rw [b, dite_eq_left (by omega), LinearMap.proj_apply, Pi.single_apply]
    exact if_congr (by rw [Fin.ext_iff]; exact eq_comm) rfl rfl
  · rw [b_of_lt hi, map_zero, ite_eq_right (by omega)]

section slices
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The map `v ⊗ w ↦ φ w • v`. -/
noncomputable def ctr {W : Type*} [AddCommGroup W] [Module k W] (φ : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ LinearMap.lTensor V φ

theorem ctr_tmul {W : Type*} [AddCommGroup W] [Module k W] (φ : W →ₗ[k] k) (v : V) (w : W) : ctr φ (v ⊗ₜ[k] w) = φ w • v := by
  simp [ctr]

theorem eq_sum_b {c : ℕ} (w : Sp k c) : w = ∑ j ∈ Finset.range (c + 1), co k c j w • b k c j := by
  have h : (LinearMap.id : Sp k c →ₗ[k] Sp k c) = ∑ j ∈ Finset.range (c + 1), (co k c j).smulRight (b k c j) := by
    refine b_ext fun i hi => ?_
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i, co_b hi, ite_eq_left rfl, one_smul]
    · intro j hj hji; rw [Finset.mem_range] at hj; rw [co_b (by omega), ite_eq_right (Ne.symm hji), zero_smul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h2 := LinearMap.congr_fun h w
  simpa [LinearMap.sum_apply] using h2

theorem b_ind {c : ℕ} {P : Sp k c → Prop} (h1 : ∀ v w, P v → P w → P (v + w)) (h2 : ∀ (a : k) v, P v → P (a • v))
    (h3 : ∀ i ≤ c, P (b k c i)) (w : Sp k c) : P w := by
  have h0 : P 0 := by simpa using h2 0 _ (h3 0 (Nat.zero_le _))
  rw [eq_sum_b w]
  refine Finset.sum_induction _ P h1 h0 fun j hj => h2 _ _ (h3 j ?_)
  rw [Finset.mem_range] at hj; omega

theorem eq_sum_co {c : ℕ} (t : V ⊗[k] Sp k c) : t = ∑ j ∈ Finset.range (c + 1), ctr (co k c j) t ⊗ₜ[k] b k c j := by
  induction t with
  | add x y hx hy =>
    simp only [map_add, add_tmul, Finset.sum_add_distrib]; rw [← hx, ← hy]
  | tmul v w =>
    conv_lhs => rw [eq_sum_b w, tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ctr_tmul, smul_tmul]

end slices

/-! ### Removing `simp k c` for `c < p - 1` -/

/-- The subspace `Q ⊗ W` of `V ⊗ W`. -/
def tq {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (Q : Submodule k V) : Submodule k (V ⊗[k] W) :=
  LinearMap.range (LinearMap.rTensor W Q.subtype)

section tq
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {Q : Submodule k V}

theorem tmul_mem_tq {v : V} (hv : v ∈ Q) (w : W) : v ⊗ₜ[k] w ∈ tq (W := W) Q := ⟨⟨v, hv⟩ ⊗ₜ w, rfl⟩

theorem tq_ind {P : V ⊗[k] W → Prop} (h1 : ∀ x y, P x → P y → P (x + y)) (h2 : ∀ v ∈ Q, ∀ w, P (v ⊗ₜ w)) : ∀ t ∈ tq (W := W) Q, P t := by
  rintro _ ⟨t, rfl⟩
  induction t with
  | add x y hx hy => rw [map_add]; exact h1 _ _ hx hy
  | tmul v w => exact h2 _ v.2 _

theorem stab_tq {F : OperatorFamily k V} {q : ℕ} (hQ : F.Stab q Q) (G : OperatorFamily k W) : (tens F G).Stab q (tq Q) := by
  intro n hn
  refine tq_ind (P := fun t => (tens F G).X n t ∈ tq Q ∧ (tens F G).Y n t ∈ tq Q)
    (fun x y hx hy => by rw [map_add, map_add]; exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩) fun v hv w => ?_
  rw [tens_X, tens_Y]
  exact ⟨Submodule.sum_mem _ fun z hz => tmul_mem_tq (hQ _ (by rw [Finset.mem_antidiagonal] at hz; omega) v hv).1 _,
    Submodule.sum_mem _ fun z hz => tmul_mem_tq (hQ _ (by rw [Finset.mem_antidiagonal] at hz; omega) v hv).2 _⟩

theorem ctr_mem (φ : W →ₗ[k] k) : ∀ t ∈ tq (W := W) Q, ctr φ t ∈ Q :=
  tq_ind (P := fun t => ctr φ t ∈ Q) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    fun v hv w => by rw [ctr_tmul]; exact Q.smul_mem _ hv

end tq

section trace
variable {V : Type*} [AddCommGroup V] [Module k V] {p : ℕ} [CharP k p]

/-- If a property holds for the values of `T₁` and of `Tₙ`, `n ≥ p`, then it holds for those of `Tₙ`, `n > 0`. -/
theorem div_ind {W : Type*} [AddCommGroup W] [Module k W] {T : ℕ → W →ₗ[k] W}
    (hT : ∀ a b v, T a (T b v) = ((a + b).choose a : k) • T (a + b) v) (N : Submodule k W) (w : W)
    (h1 : ∀ m, T 1 (T m w) ∈ N) (h2 : ∀ n, p ≤ n → T n w ∈ N) (n : ℕ) (hn : n ≠ 0) : T n w ∈ N := by
  rcases le_or_gt p n with h | h
  · exact h2 n h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h3 : T 1 (T m w) = ((m + 1 : ℕ) : k) • T (m + 1) w := by
      rw [hT, add_comm 1 m, Nat.choose_one_right]
    have h4 := h1 m
    rw [h3] at h4
    exact (N.smul_mem_iff (cast_ne_zero_of_lt k p hn h)).1 h4

theorem T_comm {W : Type*} [AddCommGroup W] [Module k W] {T : ℕ → W →ₗ[k] W}
    (hT : ∀ a b v, T a (T b v) = ((a + b).choose a : k) • T (a + b) v) (a b : ℕ) (w : W) : T a (T b w) = T b (T a w) := by
  rw [hT, hT, add_comm b a, ← Nat.choose_symm_add]

/-- The coefficients of the invariant vector. -/
noncomputable def ac (k : Type*) [Field k] (c i : ℕ) : k := (-1) ^ i * ((c.choose i : ℕ) : k)⁻¹

theorem choose_rel (k : Type*) [Field k] {c i : ℕ} (hi : i < c) :
    ((c.choose (i + 1) : ℕ) : k) * (i + 1) = ((c.choose i : ℕ) : k) * (c - i) := by
  have h1 : ((c - i : ℕ) : k) = c - i := Nat.cast_sub hi.le
  have := congrArg (Nat.cast (R := k)) (Nat.choose_succ_right_eq c i)
  push_cast [h1] at this; exact this

theorem ac_rel (hp : p.Prime) {c i : ℕ} (hc : c < p) (hi : i < c) : ac k c (i + 1) * (c - i) + ac k c i * (i + 1) = 0 := by
  have h1 := choose_ne_zero k p hp hc hi.le
  have h2 := choose_ne_zero k p hp hc (Nat.succ_le_of_lt hi)
  have h3 := choose_rel k hi
  have h4 : ((c.choose (i + 1) : ℕ) : k)⁻¹ * (c - i) = ((c.choose i : ℕ) : k)⁻¹ * (i + 1) := by
    rw [inv_mul_eq_iff_eq_mul₀ h2, mul_left_comm, eq_inv_mul_iff_mul_eq₀ h1, h3]
  rw [ac, ac, pow_succ]
  linear_combination (-(-1) ^ i : k) * h4

/-- The invariant vector of `simp k c ⊗ simp k c`. -/
noncomputable def om (k : Type*) [Field k] (c : ℕ) : Sp k c ⊗[k] Sp k c := ∑ i ∈ Finset.range (c + 1), ac k c i • b k c i ⊗ₜ[k] b k c (c - i)

theorem om_inv (hp : p.Prime) {c : ℕ} (hc : c < p) (n : ℕ) (hn : n ≠ 0) :
    (tens (simp k c) (simp k c)).X n (om k c) = 0 ∧ (tens (simp k c) (simp k c)).Y n (om k c) = 0 := by
  have hL := (lev_simp (k := k) hp le_rfl c).dv
  have hD := hL.tens hL
  have hX : (tens (simp k c) (simp k c)).X 1 (om k c) = 0 := by
    have e1 : ∑ i ∈ Finset.range (c + 1), ac k c i • (simp k c).X 1 (b k c i) ⊗ₜ[k] b k c (c - i) =
        ∑ i ∈ Finset.range c, (ac k c (i + 1) * (c - i)) • b k c i ⊗ₜ[k] b k c (c - i - 1) := by
      rw [Finset.sum_range_succ', simp_X_of_lt (by omega), zero_tmul, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [simp_X (by omega) (by omega), Nat.choose_one_right, ← smul_tmul', smul_smul, Nat.add_sub_cancel,
        show c - (i + 1) + 1 = c - i by omega, Nat.cast_sub hi.le, show c - (i + 1) = c - i - 1 by omega]
    have e2 : ∑ i ∈ Finset.range (c + 1), ac k c i • b k c i ⊗ₜ[k] (simp k c).X 1 (b k c (c - i)) =
        ∑ i ∈ Finset.range c, (ac k c i * (i + 1)) • b k c i ⊗ₜ[k] b k c (c - i - 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, simp_X_of_lt (i := 0) (by omega), tmul_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [simp_X (by omega) (by omega), Nat.choose_one_right, tmul_smul, smul_smul, show c - (c - i) + 1 = i + 1 by omega]
      push_cast; rfl
    rw [om, map_sum]
    simp only [map_smul, tens_X_one hL hL, smul_add]
    rw [Finset.sum_add_distrib, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← add_smul, ac_rel hp hc (Finset.mem_range.1 hi), zero_smul]
  have hY : (tens (simp k c) (simp k c)).Y 1 (om k c) = 0 := by
    have e1 : ∑ i ∈ Finset.range (c + 1), ac k c i • (simp k c).Y 1 (b k c i) ⊗ₜ[k] b k c (c - i) =
        ∑ i ∈ Finset.range c, (ac k c i * (i + 1)) • b k c (i + 1) ⊗ₜ[k] b k c (c - i) := by
      rw [Finset.sum_range_succ, simp_Y, b_of_lt (i := c + 1) (by omega), smul_zero, zero_tmul, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [simp_Y, Nat.choose_one_right, ← smul_tmul', smul_smul]; push_cast; rfl
    have e2 : ∑ i ∈ Finset.range (c + 1), ac k c i • b k c i ⊗ₜ[k] (simp k c).Y 1 (b k c (c - i)) =
        ∑ i ∈ Finset.range c, (ac k c (i + 1) * (c - i)) • b k c (i + 1) ⊗ₜ[k] b k c (c - i) := by
      rw [Finset.sum_range_succ', simp_Y, b_of_lt (i := c - 0 + 1) (by omega), smul_zero, tmul_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [simp_Y, Nat.choose_one_right, tmul_smul, smul_smul, show c - (i + 1) + 1 = c - i by omega, Nat.cast_sub hi.le]
    rw [om, map_sum]
    simp only [map_smul, tens_Y_one hL hL, smul_add]
    rw [Finset.sum_add_distrib, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← add_smul, add_comm (ac k c i * _), ac_rel hp hc (Finset.mem_range.1 hi), zero_smul]
  constructor
  · refine div_ind (p := p) hD.X_mul ⊥ _ (fun m => ?_) (fun n hn => ?_) n hn
    · rw [T_comm hD.X_mul, hX, map_zero]; exact zero_mem _
    · rw [Submodule.mem_bot, om, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_smul, tens_X, Finset.sum_eq_zero, smul_zero]
      rintro ⟨x, y⟩ hz
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      rcases lt_or_ge i x with h | h
      · rw [simp_X_of_lt h, zero_tmul]
      · rw [simp_X_of_lt (i := c - i) (by omega), tmul_zero]
  · refine div_ind (p := p) hD.Y_mul ⊥ _ (fun m => ?_) (fun n hn => ?_) n hn
    · rw [T_comm hD.Y_mul, hY, map_zero]; exact zero_mem _
    · rw [Submodule.mem_bot, om, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_smul, tens_Y, Finset.sum_eq_zero, smul_zero]
      rintro ⟨x, y⟩ hz
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      rw [simp_Y, simp_Y]
      rcases lt_or_ge c (i + x) with h | h
      · rw [b_of_lt h, smul_zero, zero_tmul]
      · rw [b_of_lt (i := c - i + y) (by omega), smul_zero, tmul_zero]

/-- The invariant form on `simp k c`. -/
noncomputable def be (k : Type*) [Field k] (c : ℕ) : Sp k c ⊗[k] Sp k c →ₗ[k] k :=
  TensorProduct.lift (lin fun i => ((-1) ^ i * ((c.choose i : ℕ) : k)) • co k c (c - i))

theorem be_b {c i j : ℕ} (hi : i ≤ c) : be k c (b k c i ⊗ₜ b k c j) = if i + j = c then (-1) ^ i * ((c.choose i : ℕ) : k) else 0 := by
  rw [be, TensorProduct.lift.tmul, lin_b _ hi, LinearMap.smul_apply, co_b (by omega), smul_eq_mul]
  by_cases h : i + j = c
  · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

theorem be_om (hp : p.Prime) {c : ℕ} (hc : c < p) : be k c (om k c) = (c : k) + 1 := by
  rw [om, map_sum, Finset.sum_congr rfl (g := fun _ => (1 : k))]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [map_smul, be_b (by omega), ite_eq_left (by omega), ac, smul_eq_mul]
    have h1 := choose_ne_zero k p hp hc (by omega : i ≤ c)
    have h2 : ((-1 : k) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination h2

theorem be_inv (hp : p.Prime) {c : ℕ} (hc : c < p) (n : ℕ) (hn : n ≠ 0) (t : Sp k c ⊗[k] Sp k c) :
    be k c ((tens (simp k c) (simp k c)).X n t) = 0 ∧ be k c ((tens (simp k c) (simp k c)).Y n t) = 0 := by
  have hL := (lev_simp (k := k) hp le_rfl c).dv
  have hD := hL.tens hL
  -- it is enough to consider the basis
  have red : ∀ T : Sp k c ⊗[k] Sp k c →ₗ[k] k, (∀ i ≤ c, ∀ j ≤ c, T (b k c i ⊗ₜ b k c j) = 0) → ∀ t, T t = 0 := by
    intro T h t
    induction t with
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul v w =>
      refine b_ind (P := fun v => T (v ⊗ₜ w) = 0) (fun x y hx hy => by rw [add_tmul, map_add, hx, hy, add_zero])
        (fun a x hx => by rw [← smul_tmul', map_smul, hx, smul_zero]) (fun i hi => ?_) v
      exact b_ind (P := fun w => T (b k c i ⊗ₜ w) = 0) (fun x y hx hy => by rw [tmul_add, map_add, hx, hy, add_zero])
        (fun a x hx => by rw [tmul_smul, map_smul, hx, smul_zero]) (fun j hj => h i hi j hj) w
  have hX : ∀ t, be k c ((tens (simp k c) (simp k c)).X 1 t) = 0 := by
    refine red (be k c ∘ₗ (tens (simp k c) (simp k c)).X 1) fun i hi j hj => ?_
    rw [LinearMap.comp_apply, tens_X_one hL hL, map_add]
    rcases i with _ | i
    · rw [simp_X_of_lt (by omega), zero_tmul, map_zero, zero_add]
      rcases j with _ | j
      · rw [simp_X_of_lt (by omega), tmul_zero, map_zero]
      · rw [simp_X hj (by omega), tmul_smul, map_smul, be_b (by omega), ite_eq_right (by omega), smul_zero]
    · rw [simp_X hi (by omega), ← smul_tmul', map_smul, be_b (by omega), Nat.add_sub_cancel]
      by_cases h : i + j = c
      · rw [simp_X hj (by omega), tmul_smul, map_smul, be_b hi, ite_eq_left h, ite_eq_left (by omega), Nat.choose_one_right,
          Nat.choose_one_right, show c - (i + 1) + 1 = c - i by omega, show c - j + 1 = i + 1 by omega, Nat.cast_sub (by omega),
          smul_eq_mul, smul_eq_mul, pow_succ]
        push_cast
        linear_combination (-(-1) ^ i : k) * choose_rel k (by omega : i < c)
      · rw [ite_eq_right h, smul_zero, zero_add]
        rcases j with _ | j
        · rw [simp_X_of_lt (by omega), tmul_zero, map_zero]
        · rw [simp_X hj (by omega), tmul_smul, map_smul, be_b hi, ite_eq_right (by omega), smul_zero]
  have hY : ∀ t, be k c ((tens (simp k c) (simp k c)).Y 1 t) = 0 := by
    refine red (be k c ∘ₗ (tens (simp k c) (simp k c)).Y 1) fun i hi j hj => ?_
    rw [LinearMap.comp_apply, tens_Y_one hL hL, map_add, simp_Y, simp_Y, ← smul_tmul', tmul_smul, map_smul, map_smul, be_b hi]
    by_cases h : i + (j + 1) = c
    · rw [be_b (by omega), ite_eq_left h, ite_eq_left (by omega), Nat.choose_one_right, Nat.choose_one_right, smul_eq_mul, smul_eq_mul,
        pow_succ]
      have h1 : ((j + 1 : ℕ) : k) = c - i := by rw [← h]; push_cast; ring
      rw [h1]; push_cast
      linear_combination (-(-1) ^ i : k) * choose_rel k (by omega : i < c)
    · rw [ite_eq_right h, smul_zero, add_zero]
      rcases (by omega : i = c ∨ i + 1 ≤ c) with h' | h'
      · rw [b_of_lt (by omega), zero_tmul, map_zero, smul_zero]
      · rw [be_b h', ite_eq_right (by omega), smul_zero]
  constructor
  · refine div_ind (p := p) hD.X_mul (LinearMap.ker (be k c)) t (fun m => hX _) (fun n hn => ?_) n hn
    refine red (be k c ∘ₗ (tens (simp k c) (simp k c)).X n) (fun i hi j hj => ?_) t
    rw [LinearMap.comp_apply, tens_X, map_sum]
    refine Finset.sum_eq_zero ?_
    rintro ⟨x, y⟩ hz
    rw [Finset.mem_antidiagonal] at hz
    dsimp only at hz ⊢
    rcases lt_or_ge i x with h | h
    · rw [simp_X_of_lt h, zero_tmul, map_zero]
    rcases lt_or_ge j y with h' | h'
    · rw [simp_X_of_lt h', tmul_zero, map_zero]
    rw [simp_X hi h, simp_X hj h', ← smul_tmul', tmul_smul, map_smul, map_smul, be_b (by omega), ite_eq_right (by omega), smul_zero,
      smul_zero]
  · refine div_ind (p := p) hD.Y_mul (LinearMap.ker (be k c)) t (fun m => hY _) (fun n hn => ?_) n hn
    refine red (be k c ∘ₗ (tens (simp k c) (simp k c)).Y n) (fun i hi j hj => ?_) t
    rw [LinearMap.comp_apply, tens_Y, map_sum]
    refine Finset.sum_eq_zero ?_
    rintro ⟨x, y⟩ hz
    rw [Finset.mem_antidiagonal] at hz
    dsimp only at hz ⊢
    rw [simp_Y, simp_Y]
    rcases lt_or_ge c (i + x) with h | h
    · rw [b_of_lt h, smul_zero, zero_tmul, map_zero]
    rw [← smul_tmul', tmul_smul, map_smul, map_smul, be_b h, ite_eq_right (by omega), smul_zero, smul_zero]

/-- Tensoring with an invariant vector. -/
theorem hom_ins {U : Type*} [AddCommGroup U] [Module k U] {F : OperatorFamily k V} {G : OperatorFamily k U} (hG : DividedPowerRelations G) {w : U}
    (hw : ∀ n, n ≠ 0 → G.X n w = 0 ∧ G.Y n w = 0) (q : ℕ) :
    F.Hom q (tens F G) ((TensorProduct.mk k V U).flip w) := by
  intro n _ v
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
  rw [tens_X, tens_Y, Finset.sum_eq_single_of_mem _ hmem, Finset.sum_eq_single_of_mem _ hmem,
    hG.X_zero, hG.Y_zero]
  · exact ⟨rfl, rfl⟩
  all_goals
    rintro ⟨x, y⟩ hz hne
    rw [Finset.mem_antidiagonal] at hz
    dsimp only at hz ⊢
    have hy : y ≠ 0 := by rintro rfl; exact hne (by rw [← hz, add_zero])
  · rw [(hw y hy).2, tmul_zero]
  · rw [(hw y hy).1, tmul_zero]

/-- Contracting with an invariant linear form. -/
theorem hom_ctr {U : Type*} [AddCommGroup U] [Module k U] {F : OperatorFamily k V} {G : OperatorFamily k U} (hG : DividedPowerRelations G) {φ : U →ₗ[k] k}
    (hφ : ∀ n, n ≠ 0 → ∀ u, φ (G.X n u) = 0 ∧ φ (G.Y n u) = 0) (q : ℕ) : (tens F G).Hom q F (ctr φ) := by
  refine hom_of_tmul fun n _ v u => ?_
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
  rw [tens_X, tens_Y, map_sum, map_sum, Finset.sum_eq_single_of_mem _ hmem, Finset.sum_eq_single_of_mem _ hmem,
    hG.X_zero, hG.Y_zero, ctr_tmul, ctr_tmul,
    ctr_tmul, map_smul, map_smul]
  · exact ⟨rfl, rfl⟩
  all_goals
    rintro ⟨x, y⟩ hz hne
    rw [Finset.mem_antidiagonal] at hz
    dsimp only at hz ⊢
    have hy : y ≠ 0 := by rintro rfl; exact hne (by rw [← hz, add_zero])
  · rw [ctr_tmul, (hφ y hy u).2, zero_smul]
  · rw [ctr_tmul, (hφ y hy u).1, zero_smul]

/-- **Serre's argument.** If `c + 1 ≠ 0` in `k` then `simp k c` can be removed from a semisimple tensor product. -/
theorem ss_of_tens_simp (hp : p.Prime) {c : ℕ} (hc : c + 1 < p) {q : ℕ} {F : OperatorFamily k V} (hS : (tens F (simp k c)).HasStableComplements q) :
    F.HasStableComplements q := by
  refine OperatorFamily.ss_of_proj fun Q hQ => ?_
  obtain ⟨π, h1, h2, h3⟩ := hS.exists_proj (stab_tq hQ (simp k c))
  have hL := (lev_simp (k := k) hp le_rfl c).dv
  let f1 := (TensorProduct.mk k V (Sp k c ⊗[k] Sp k c)).flip (om k c)
  let f2 := (TensorProduct.assoc k V (Sp k c) (Sp k c)).symm.toLinearMap
  let f3 := LinearMap.rTensor (Sp k c) π
  let f4 := (TensorProduct.assoc k V (Sp k c) (Sp k c)).toLinearMap
  let f5 : V ⊗[k] (Sp k c ⊗[k] Sp k c) →ₗ[k] V := ctr (be k c)
  have hf : F.Hom q F (f5 ∘ₗ f4 ∘ₗ f3 ∘ₗ f2 ∘ₗ f1) :=
    Hom.comp (hom_ctr (hL.tens hL) (be_inv hp (by omega)) q) (Hom.comp (hom_assoc q F _ _) (Hom.comp (Hom.rTensor h1 _)
      (Hom.comp (Hom.symm _ (hom_assoc q F _ _)) (hom_ins (hL.tens hL) (om_inv hp (by omega)) q))))
  have hmem : ∀ t, f5 (f4 (f3 t)) ∈ Q := by
    intro t
    induction t with
    | add x y hx hy => rw [map_add, map_add, map_add]; exact add_mem hx hy
    | tmul z l =>
      refine tq_ind (Q := Q) (P := fun y => f5 (f4 (y ⊗ₜ l)) ∈ Q) (fun x y hx hy => ?_) (fun v hv w => ?_) _ (h2 z)
      · rw [add_tmul, map_add, map_add]; exact add_mem hx hy
      · change ctr (be k c) (v ⊗ₜ[k] (w ⊗ₜ[k] l)) ∈ Q
        rw [ctr_tmul]; exact Q.smul_mem _ hv
  have hid : ∀ q ∈ Q, ∀ w, f5 (f4 (f3 (f2 (q ⊗ₜ w)))) = be k c w • q := by
    intro q hq w
    induction w with
    | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, map_add, hx, hy, map_add, add_smul]
    | tmul l l' =>
      change ctr (be k c) (TensorProduct.assoc k V _ _ (π (q ⊗ₜ l) ⊗ₜ l')) = _
      rw [h3 _ (tmul_mem_tq hq l), TensorProduct.assoc_tmul, ctr_tmul]
  have hc0 : ((c : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (by omega : c + 1 ≠ 0) hc
  refine ⟨((c : k) + 1)⁻¹ • (f5 ∘ₗ f4 ∘ₗ f3 ∘ₗ f2 ∘ₗ f1), fun n hn v => ?_, fun v => Q.smul_mem _ (hmem _), fun v hv => ?_⟩
  · simp only [LinearMap.smul_apply, map_smul]
    exact ⟨congrArg _ (hf n hn v).1, congrArg _ (hf n hn v).2⟩
  · change ((c : k) + 1)⁻¹ • f5 (f4 (f3 (f2 (v ⊗ₜ om k c)))) = v
    rw [hid v hv, be_om hp (by omega), smul_smul, inv_mul_cancel₀ hc0, one_smul]

end trace

/-! ### Removing `simp k (p - 1)` -/

section steinberg
variable {V : Type*} [AddCommGroup V] [Module k V] {p : ℕ} [CharP k p]

/-- The vectors on which the first Frobenius kernel acts trivially. -/
def triv (F : OperatorFamily k V) : Submodule k V := LinearMap.ker (F.X 1) ⊓ LinearMap.ker (F.Y 1)

theorem stab_triv (hp : p.Prime) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p q F) : F.Stab q (triv F) := by
  intro n hn v hv
  have hx : F.X 1 v = 0 := hv.1
  have hy : F.Y 1 v = 0 := hv.2
  have hh : F.h v = 0 := by rw [OperatorFamily.h_apply, hx, hy, map_zero, map_zero, sub_zero]
  have hpos := hp.pos
  rcases n with _ | n
  · rw [hF.X_zero, hF.Y_zero]; exact ⟨hv, hv⟩
  have hX : ((n : k) • F.X n v) = 0 := by
    by_cases h : p ∣ n
    · rw [(CharP.cast_eq_zero_iff k p n).2 h, zero_smul]
    · rw [← Nat.div_add_mod n p, hF.X_split hp _ _ (Nat.mod_lt _ hpos), hF.X_eq_zero (fun h' => h (Nat.dvd_of_mod_eq_zero h'))
        (Nat.mod_lt _ hpos) (by rw [hF.X_comm, hx, map_zero]), smul_zero]
  have hY : ((n : k) • F.Y n v) = 0 := by
    by_cases h : p ∣ n
    · rw [(CharP.cast_eq_zero_iff k p n).2 h, zero_smul]
    · rw [← Nat.div_add_mod n p, hF.Y_split hp _ _ (Nat.mod_lt _ hpos), hF.Y_eq_zero (fun h' => h (Nat.dvd_of_mod_eq_zero h'))
        (Nat.mod_lt _ hpos) (by rw [hF.Y_comm, hy, map_zero]), smul_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change F.X 1 (F.X (n + 1) v) = 0; rw [hF.X_comm, hx, map_zero]
  · change F.Y 1 (F.X (n + 1) v) = 0
    have h := hF.relX n hn v
    rw [hy, map_zero, hF.h_X, hh, map_zero, zero_add] at h
    have h2 : F.Y 1 (F.X (n + 1) v) = -((n : k) • F.X n v) := by
      rw [← sub_eq_zero] at h ⊢
      rw [← neg_eq_zero, ← h]; module
    rw [h2, hX, neg_zero]
  · change F.X 1 (F.Y (n + 1) v) = 0
    rw [hF.relY n hn, hx, hh, map_zero, map_zero, hY]; simp
  · change F.Y 1 (F.Y (n + 1) v) = 0; rw [hF.Y_comm, hy, map_zero]

/-- If the tensor product with `simp k (p - 1)` is semisimple then `X₁` and `Y₁` act trivially. -/
theorem triv_eq_top (hp : p.Prime) (hp2 : p ≠ 2) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p q F) (hS : (tens F (simp k (p - 1))).HasStableComplements q) :
    triv F = ⊤ := by
  by_contra hne
  have hpos := hp.pos
  have h2p := hp.two_le
  have hle := hF.le
  have hL := lev_simp (k := k) hp hF.le (p - 1)
  have hR := hF.tens hp hL
  have hZ := stab_triv hp hF
  have hZ' := stab_tq hZ (simp k (p - 1))
  obtain ⟨π, h1, h2, h3⟩ := hS.exists_proj hZ'
  have hp1 : ((p - 1 : ℕ) : k) = -1 := by
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero]; simp
  -- the weight of a highest weight vector modulo `triv F` is zero
  have key : ∀ i < p, ∀ e ∉ triv F, F.X 1 e ∈ triv F → F.h e - (i : k) • e ∈ triv F → i = 0 := by
    intro i hi e he hxe hhe
    by_contra hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hj0 : ((j : k) + 1) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt k p (Nat.succ_ne_zero j) hi
    set R := tens F (simp k (p - 1)) with hRdef
    let u := e ⊗ₜ[k] b k (p - 1) 0
    have hx : R.X 1 u ∈ tq (W := Sp k (p - 1)) (triv F) := by
      rw [hRdef, tens_X_one hF.dv hL.dv, simp_X_of_lt (by omega), tmul_zero, add_zero]; exact tmul_mem_tq hxe _
    have hh : R.h u - (j : k) • u ∈ tq (W := Sp k (p - 1)) (triv F) := by
      have : R.h u - (j : k) • u = (F.h e - ((j + 1 : ℕ) : k) • e) ⊗ₜ[k] b k (p - 1) 0 := by
        rw [hRdef, tens_h hF.dv hL.dv, simp_h (by omega), hp1, sub_tmul, tmul_smul, ← smul_tmul']
        push_cast; module
      rw [this]; exact tmul_mem_tq hhe _
    have hr : R.X 1 (R.Y (j + 1) u) ∈ tq (W := Sp k (p - 1)) (triv F) := by
      have : R.X 1 (R.Y (j + 1) u) = R.Y (j + 1) (R.X 1 u) + R.Y j (R.h u - (j : k) • u) := by
        rw [hR.relY j (by omega), map_sub, map_smul]; abel
      rw [this]; exact add_mem (hZ' _ (by omega) _ hx).2 (hZ' _ (by omega) _ hh).2
    let s := ((j : k) + 1)⁻¹ • R.Y j u
    have hs : R.Y 1 s = R.Y (j + 1) u := by
      rw [map_smul, hR.Y_one_Y, smul_smul, inv_mul_cancel₀ hj0, one_smul]
    have h4 : R.X 1 (R.Y 1 (s - π s)) = 0 := by
      rw [map_sub, map_sub, ← (h1 _ (by omega) _).2, ← (h1 _ (by omega) _).1, hs, h3 _ hr, sub_self]
    have h5 := hR.ker_inf_range hp hS _ h4
    rw [map_sub, ← (h1 _ (by omega) _).2, hs, sub_eq_zero] at h5
    have h6 : R.Y (j + 1) u ∈ tq (W := Sp k (p - 1)) (triv F) := h5 ▸ h2 _
    have h7 := ctr_mem (co k (p - 1) (j + 1)) _ h6
    rw [hRdef, tens_Y, map_sum, Finset.sum_eq_single (0, j + 1)] at h7
    · rw [ctr_tmul, simp_Y, hF.Y_zero, map_smul, co_b (by omega)] at h7
      simp only [zero_add, Nat.choose_self, Nat.cast_one, ite_true, smul_eq_mul, mul_one, one_smul] at h7
      exact he h7
    · rintro ⟨x, y⟩ hz hne
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      rw [ctr_tmul, simp_Y, map_smul, co_b (by omega), ite_eq_right, smul_zero, zero_smul]
      intro h; exact hne (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · intro h; simp at h
  obtain ⟨i, hi, e, he, hxe, hhe⟩ := hF.exists_hwv_mod hp _ hZ hne
  obtain rfl := key i hi e he hxe hhe
  rw [Nat.cast_zero, zero_smul, sub_zero] at hhe
  have hx0 : ∀ v ∈ triv F, F.X 1 v = 0 := fun v hv => hv.1
  have hy0 : ∀ v ∈ triv F, F.Y 1 v = 0 := fun v hv => hv.2
  -- `Y₁ e` has weight `p - 2`
  have hye : F.Y 1 e ∈ triv F := by
    by_contra h
    have h8 : F.X 1 (F.Y 1 e) = F.h e := by
      rw [OperatorFamily.h_apply F e, hy0 _ hxe, sub_zero]
    have h9 := key (p - 2) (by omega) _ h (h8 ▸ hhe) (by
      rw [hF.h_Y, hy0 _ hhe, zero_sub, ← neg_add', ← add_smul, Nat.cast_sub h2p, CharP.cast_eq_zero k p]
      simp)
    omega
  have hh0 : F.h e = 0 := by rw [OperatorFamily.h_apply, hx0 _ hye, hy0 _ hxe, sub_zero]
  have h20 : (2 : k) ≠ 0 := by
    have := cast_ne_zero_of_lt k p (n := 2) (by omega) (by omega)
    exact_mod_cast this
  have h11 : ∀ v ∈ triv F, F.h v = 0 := fun v hv => by rw [OperatorFamily.h_apply, hx0 v hv, hy0 v hv, map_zero, map_zero, sub_zero]
  refine he ⟨?_, ?_⟩
  · have h := hF.h_X 1 e
    rw [h11 _ hxe, hh0, map_zero, zero_add, Nat.cast_one, mul_one] at h
    exact (smul_eq_zero.1 h.symm).resolve_left h20
  · have h := hF.h_Y 1 e
    rw [h11 _ hye, hh0, map_zero, zero_sub, Nat.cast_one, mul_one, eq_comm, neg_eq_zero] at h
    exact (smul_eq_zero.1 h).resolve_left h20

end steinberg

end SL2Family
