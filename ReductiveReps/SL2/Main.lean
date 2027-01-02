/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.TensorSemisimple

/-!
# Semisimple tensor products for `SL₂`: the induction

* `Good p r F`: the relations hold for `F`, for its highest weight families, for their highest weight families, and so on, `r` times;
* `ss_of_ss_tens`: **if `p` is odd and the tensor product of two good families is semisimple, and the second is nonzero, then the
  first is semisimple**.

Let `E`, `C` be the families. A highest weight family `C'` of `C`, of weight `c`, gives an embedding of `C' ⊗ simp k c` in `C`. We remove
`simp k c` and obtain that `E ⊗ C'` is semisimple, where `X_m = 0` on `C'` if `p ∤ m`. The highest weight families of `E ⊗ C'` contain
the tensor products of those of `E` with `C'`, and we use induction.
-/

open TensorProduct

namespace SL2Family

universe v

variable {k : Type*} [Field k]

/-- The relations hold `r` times, for a Frobenius kernel of height `r`. -/
def Good (p : ℕ) : ℕ → ∀ (V : Type v) [AddCommGroup V] [Module k V], OperatorFamily k V → Prop
  | 0, _, _, _, F => DividedPowerRelations F
  | r + 1, _, _, _, F => Lev p (p * p ^ r) F ∧ ∀ c < p, Good p r _ (F.shift p c)

theorem Good.dv {p : ℕ} : ∀ {r : ℕ} {V : Type v} [AddCommGroup V] [Module k V] {F : OperatorFamily k V}, Good p r V F → DividedPowerRelations F
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, h => h.1.dv

section
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {p : ℕ} [CharP k p]

theorem Lev.dv_shift (hp : p.Prime) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p (p * q) F) (hX : ∀ n, p * q ≤ n → F.X n = 0 ∧ F.Y n = 0)
    {c : ℕ} (hc : c < p) : DividedPowerRelations (F.shift p c) := by
  have hx : ∀ n (v : F.hw p c), ((F.shift p c).X n v : V) = F.X (p * n) v := fun n v => by
    rcases lt_or_ge n q with h | h
    · exact hF.coe_shift_X hp c h v
    · refine coe_rest (fun w _ => ?_) v
      rw [(hX _ (Nat.mul_le_mul_left p h)).1]; exact zero_mem _
  have hy : ∀ n (v : F.hw p c), ((F.shift p c).Y n v : V) = F.Y (p * n) v := fun n v => by
    rcases lt_or_ge n q with h | h
    · exact hF.coe_shift_Y hp hc h v
    · refine coe_rest (fun w _ => ?_) v
      rw [(hX _ (Nat.mul_le_mul_left p h)).2]; exact zero_mem _
  refine ⟨fun v => Subtype.ext ?_, fun v => Subtype.ext ?_, fun a b v => Subtype.ext ?_, fun a b v => Subtype.ext ?_⟩
  · rw [hx, mul_zero, hF.X_zero]
  · rw [hy, mul_zero, hF.Y_zero]
  · rw [hx, hx, hF.X_mul, ← mul_add, choose_mul_mul k p hp, Submodule.coe_smul, hx]
  · rw [hy, hy, hF.Y_mul, ← mul_add, choose_mul_mul k p hp, Submodule.coe_smul, hy]

/-- If `X₁` and `Y₁` are trivial on the first factor, `simp k c` can be removed from a semisimple tensor product. -/
theorem ss_of_tens_simp_of_triv (hp : p.Prime) {q c : ℕ} (hc : c < p) {F : OperatorFamily k V} (hF : Lev p q F) (ht : triv F = ⊤)
    (hS : (tens F (simp k c)).HasStableComplements q) : F.HasStableComplements q := by
  have hpos := hp.pos
  have hx : ∀ v, F.X 1 v = 0 := fun v => (ht ▸ Submodule.mem_top : v ∈ triv F).1
  have hy : ∀ v, F.Y 1 v = 0 := fun v => (ht ▸ Submodule.mem_top : v ∈ triv F).2
  have hL := lev_simp (k := k) hp hF.le c
  have hX : ∀ n, ¬ p ∣ n → ∀ v, F.X n v = 0 := fun n h v => by
    rw [← Nat.div_add_mod n p, hF.X_split hp _ _ (Nat.mod_lt _ hpos)]
    exact hF.X_eq_zero (fun h' => h (Nat.dvd_of_mod_eq_zero h')) (Nat.mod_lt _ hpos) (hx _)
  have hY : ∀ n, ¬ p ∣ n → ∀ v, F.Y n v = 0 := fun n h v => by
    rw [← Nat.div_add_mod n p, hF.Y_split hp _ _ (Nat.mod_lt _ hpos)]
    exact hF.Y_eq_zero (fun h' => h (Nat.dvd_of_mod_eq_zero h')) (Nat.mod_lt _ hpos) (hy _)
  have hlow : ∀ m, m ≠ 0 → p ∣ m → ∀ w, (simp k c).X m w = 0 ∧ (simp k c).Y m w = 0 := fun m h0 hm => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hm
    refine b_ind (fun v w hv hw => by rw [map_add, map_add, hv.1, hv.2, hw.1, hw.2, add_zero]; exact ⟨rfl, rfl⟩)
      (fun a v hv => by rw [map_smul, map_smul, hv.1, hv.2, smul_zero]; exact ⟨rfl, rfl⟩) fun i hi => ?_
    exact ⟨simp_X_of_lt (by omega), by rw [simp_Y, b_of_lt (by omega), smul_zero]⟩
  -- for `p ∣ n` the operators act on the first factor only
  have hT : ∀ n, p ∣ n → ∀ v w, (tens F (simp k c)).X n (v ⊗ₜ w) = F.X n v ⊗ₜ w ∧ (tens F (simp k c)).Y n (v ⊗ₜ w) = F.Y n v ⊗ₜ w := by
    intro n hn v w
    have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
    rw [tens_X, tens_Y, Finset.sum_eq_single_of_mem _ hmem, Finset.sum_eq_single_of_mem _ hmem,
      hL.X_zero, hL.Y_zero]
    · exact ⟨rfl, rfl⟩
    all_goals
      rintro ⟨x, y⟩ hz hne
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      have hy0 : y ≠ 0 := by rintro rfl; exact hne (by rw [← hz, add_zero])
      by_cases hxp : p ∣ x
    · rw [(hlow y hy0 ((Nat.dvd_add_right hxp).1 (hz ▸ hn)) w).2, tmul_zero]
    · rw [hY x hxp, zero_tmul]
    · rw [(hlow y hy0 ((Nat.dvd_add_right hxp).1 (hz ▸ hn)) w).1, tmul_zero]
    · rw [hX x hxp, zero_tmul]
  have hC : ∀ n, p ∣ n → ∀ t, ctr (co k c 0) ((tens F (simp k c)).X n t) = F.X n (ctr (co k c 0) t) ∧
      ctr (co k c 0) ((tens F (simp k c)).Y n t) = F.Y n (ctr (co k c 0) t) := by
    intro n hn t
    induction t with
    | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
    | tmul v w => rw [(hT n hn v w).1, (hT n hn v w).2, ctr_tmul, ctr_tmul, ctr_tmul, map_smul, map_smul]; exact ⟨rfl, rfl⟩
  refine OperatorFamily.ss_of_proj fun Q hQ => ?_
  obtain ⟨π, h1, h2, h3⟩ := hS.exists_proj (stab_tq hQ (simp k c))
  refine ⟨ctr (co k c 0) ∘ₗ π ∘ₗ (TensorProduct.mk k V (Sp k c)).flip (b k c 0), fun n hnq v => ?_, fun v => ctr_mem _ _ (h2 _), fun v hv => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    by_cases hn : p ∣ n
    · rw [← (hT n hn v _).1, ← (hT n hn v _).2, (h1 _ hnq _).1, (h1 _ hnq _).2, (hC n hn _).1, (hC n hn _).2]; exact ⟨rfl, rfl⟩
    · rw [hX n hn, hY n hn, hX n hn, hY n hn, zero_tmul, map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [h3 _ (tmul_mem_tq hv _), ctr_tmul, co_b (Nat.zero_le _), ite_eq_left rfl, one_smul]

theorem ss_of_tens_simp' (hp : p.Prime) (hp2 : p ≠ 2) {q c : ℕ} (hc : c < p) {F : OperatorFamily k V} (hF : Lev p q F)
    (hS : (tens F (simp k c)).HasStableComplements q) : F.HasStableComplements q := by
  rcases (by omega : c + 1 < p ∨ c = p - 1) with h | rfl
  · exact ss_of_tens_simp hp h hS
  · exact ss_of_tens_simp_of_triv hp hc hF (triv_eq_top hp hp2 hF hS) hS

/-! ### The embedding of `hw ⊗ simp` -/

theorem Lev.X_Y_gen {q : ℕ} {F : OperatorFamily k V} (hF : Lev p q F) {c : ℕ} (hcp : c < p) {v : V} (h1 : F.X 1 v = 0) (h2 : F.h v = (c : k) • v) :
    ∀ r < p, ∀ i, r ≤ i → i ≤ c → F.X r (F.Y i v) = ((c - i + r).choose r : k) • F.Y (i - r) v := by
  intro r
  induction r with
  | zero => intro _ i _ _; rw [hF.X_zero]; simp
  | succ r ih =>
    intro hr i hi hic
    have h0 : ((r : k) + 1) ≠ 0 := by
      have := cast_ne_zero_of_lt k p (Nat.succ_ne_zero r) hr
      push_cast at this; exact this
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hic
    have h := hF.X_one_X r (F.Y (j + 1) v)
    rw [hF.X_one_Y h1 h2 j (by have := hF.le; omega), map_smul, ih (by omega) j (by omega) (by omega), smul_smul] at h
    refine smul_right_injective V h0 ?_
    dsimp only
    rw [← h, smul_smul, show j + 1 + M - j + r = M + 1 + r by omega, show j + 1 + M - (j + 1) + (r + 1) = M + 1 + r by omega,
      show j + 1 - (r + 1) = j - r by omega]
    congr 1
    have h3 := congrArg (Nat.cast (R := k)) (Nat.choose_succ_right_eq (M + 1 + r) r)
    rw [Nat.add_sub_cancel] at h3
    push_cast at h3 ⊢
    linear_combination -h3

/-- The map `v ⊗ b i ↦ Yᵢ v`. -/
noncomputable def ev (F : OperatorFamily k V) (p c : ℕ) : F.hw p c ⊗[k] Sp k c →ₗ[k] V :=
  TensorProduct.lift (LinearMap.flip (lin fun i => F.Y i ∘ₗ (F.hw p c).subtype))

theorem ev_b (F : OperatorFamily k V) (p c : ℕ) (v : F.hw p c) {i : ℕ} (hi : i ≤ c) : ev F p c (v ⊗ₜ b k c i) = F.Y i v := by
  rw [ev, TensorProduct.lift.tmul, LinearMap.flip_apply, lin_b _ hi]; rfl

theorem hom_ev (hp : p.Prime) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p (p * q) F) {c : ℕ} (hc : c < p) :
    (tens (flat p (F.shift p c)) (simp k c)).Hom (p * q) F (ev F p c) := by
  have hpos := hp.pos
  refine hom_of_tmul fun n hn v w => ?_
  refine b_ind (P := fun w => ev F p c ((tens (flat p (F.shift p c)) (simp k c)).X n (v ⊗ₜ w)) = F.X n (ev F p c (v ⊗ₜ w)) ∧
    ev F p c ((tens (flat p (F.shift p c)) (simp k c)).Y n (v ⊗ₜ w)) = F.Y n (ev F p c (v ⊗ₜ w)))
    (fun x y hx hy => by simp only [tmul_add, map_add, hx.1, hx.2, hy.1, hy.2, and_self])
    (fun a x hx => by simp only [tmul_smul, map_smul, hx.1, hx.2, and_self]) (fun i hi => ?_) w
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < p ∧ n = p * m + r := ⟨n / p, n % p, Nat.mod_lt _ hpos, (Nat.div_add_mod n p).symm⟩
  have hmq : p * m < p * q := by omega
  have hm := Nat.lt_of_mul_lt_mul_left hmq
  rw [ev_b F p c v hi]
  constructor
  · rw [tens_X, Finset.sum_eq_single (p * m, r)]
    · dsimp only
      rw [flat_X_mul hp, hF.X_split hp _ _ hr, hF.X_mul_p_Y hp v.2.1 v.2.2.1 m hmq i (by omega), ← hF.coe_shift_X hp _ hm]
      have hv' := ((F.shift p c).X m v).2
      by_cases h : r ≤ i
      · rw [simp_X hi h, tmul_smul, map_smul, ev_b _ _ _ _ (by omega), hF.X_Y_gen hc hv'.1 hv'.2.1 r hr i h hi]
      · rw [simp_X_of_lt (by omega), tmul_zero, map_zero, hF.X_Y_eq_zero hv'.1 hv'.2.1 i r (by omega) hr]
    · rintro ⟨x, y⟩ hz hne
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      by_cases hx : p ∣ x
      · obtain ⟨m', rfl⟩ := hx
        have hm : m' < m := by
          by_contra h
          have h1 : p * m ≤ p * m' := Nat.mul_le_mul_left p (by omega)
          rcases (by omega : m = m' ∨ m + 1 ≤ m') with h2 | h2
          · subst h2; exact hne (Prod.ext rfl (by dsimp only; omega))
          · have := Nat.mul_le_mul_left p h2; rw [mul_add] at this; omega
        have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hm)
        rw [Nat.succ_eq_add_one, mul_add] at this
        rw [simp_X_of_lt (by omega), tmul_zero]
      · rw [flat_X_of_not_dvd _ hx]; simp
    · intro h; exact (h (Finset.mem_antidiagonal.2 (by rfl))).elim
  · rw [tens_Y, Finset.sum_eq_single (p * m, r)]
    · dsimp only
      rw [flat_Y_mul hp, hF.Y_split hp _ _ hr, hF.Y_comm (p * m) i, ← hF.coe_shift_Y hp hc hm, hF.Y_mul, simp_Y, tmul_smul, map_smul]
      have hv' := ((F.shift p c).Y m v).2
      rw [add_comm r i]
      by_cases h : i + r ≤ c
      · rw [ev_b _ _ _ _ h, ← Nat.choose_symm_add, Nat.choose_symm_add]
      · rw [b_of_lt (by omega), tmul_zero, map_zero, smul_zero]
        rcases lt_or_ge (i + r) p with h' | h'
        · rw [hv'.2.2 _ (by omega) h', smul_zero]
        · rw [(CharP.cast_eq_zero_iff k p _).2 (add_comm r i ▸ Nat.Prime.dvd_choose_add hp hr (by omega : i < p) (by omega)), zero_smul]
    · rintro ⟨x, y⟩ hz hne
      rw [Finset.mem_antidiagonal] at hz
      dsimp only at hz ⊢
      by_cases hx : p ∣ x
      · obtain ⟨m', rfl⟩ := hx
        have hm : m' < m := by
          by_contra h
          have h1 : p * m ≤ p * m' := Nat.mul_le_mul_left p (by omega)
          rcases (by omega : m = m' ∨ m + 1 ≤ m') with h2 | h2
          · subst h2; exact hne (Prod.ext rfl (by dsimp only; omega))
          · have := Nat.mul_le_mul_left p h2; rw [mul_add] at this; omega
        have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hm)
        rw [Nat.succ_eq_add_one, mul_add] at this
        rw [simp_Y, b_of_lt (by omega), smul_zero, tmul_zero]
      · rw [flat_Y_of_not_dvd _ hx]; simp
    · intro h; exact (h (Finset.mem_antidiagonal.2 (by rfl))).elim

theorem ev_injective (hp : p.Prime) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p q F) {c : ℕ} (hc : c < p) : Function.Injective (ev F p c) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let w : ℕ → F.hw p c := fun j => ctr (co k c j) t
  have ht' : ev F p c t = ∑ j ∈ Finset.range (c + 1), F.Y j (w j) := by
    conv_lhs => rw [eq_sum_co t, map_sum]
    exact Finset.sum_congr rfl fun j hj => ev_b _ _ _ _ (by rw [Finset.mem_range] at hj; omega)
  let v : ℕ → ℕ → V := fun c' i => if c' = c ∧ i ≤ c then w i else 0
  have hsum : ∑ z ∈ Finset.range p ×ˢ Finset.range p, F.Y z.2 (v z.1 z.2) = ev F p c t := by
    rw [ht', Finset.sum_product, Finset.sum_eq_single c]
    · dsimp only
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : c + 1 ≤ p))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [show v c j = w j from ite_eq_left ⟨rfl, by omega⟩]
      · intro j _ hj
        rw [Finset.mem_range] at hj
        rw [show v c j = 0 from ite_eq_right (by omega), map_zero]
    · intro c' _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show v c' j = 0 from ite_eq_right fun h => hne h.1, map_zero]
    · intro h; exact absurd (Finset.mem_range.2 hc) h
  have h := hF.mem_of_gen_mem hp ⊥ (by intro u hu; simp_all) v (fun c' _ i => by
      by_cases h : c' = c ∧ i ≤ c
      · rw [show v c' i = w i from ite_eq_left h, h.1]; exact (w i).2
      · rw [show v c' i = 0 from ite_eq_right h]; exact zero_mem _)
    (fun c' i h => ite_eq_right (by omega)) (by rw [hsum, ht]; exact zero_mem _) c hc
  rw [eq_sum_co t]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' := h j (by omega)
  rw [show v c j = w j from ite_eq_left ⟨rfl, by omega⟩, Submodule.mem_bot] at hj'
  have : ctr (co k c j) t = 0 := Subtype.ext hj'
  rw [this, zero_tmul]

/-! ### Tensor products with a flat family -/

section flat
variable (hp : p.Prime) {q : ℕ} {F : OperatorFamily k V} (hF : Lev p (p * q) F) {G : OperatorFamily k W} (hG : DividedPowerRelations G)
include hp

theorem tens_flat_low (hG : DividedPowerRelations G) {n : ℕ} (hn : n < p) (v : V) (w : W) :
    (tens F (flat p G)).X n (v ⊗ₜ w) = F.X n v ⊗ₜ w ∧ (tens F (flat p G)).Y n (v ⊗ₜ w) = F.Y n v ⊗ₜ w := by
  have hL := lev_flat hp le_rfl hG
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
  rw [tens_X, tens_Y, Finset.sum_eq_single_of_mem _ hmem, Finset.sum_eq_single_of_mem _ hmem,
    hL.X_zero, hL.Y_zero]
  · exact ⟨rfl, rfl⟩
  all_goals
    rintro ⟨x, y⟩ hz hne
    rw [Finset.mem_antidiagonal] at hz
    dsimp only at hz ⊢
    have hy0 : y ≠ 0 := by rintro rfl; exact hne (by rw [← hz, add_zero])
    have hy : ¬ p ∣ y := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) h; omega
  · rw [flat_Y_of_not_dvd _ hy, LinearMap.zero_apply, tmul_zero]
  · rw [flat_X_of_not_dvd _ hy, LinearMap.zero_apply, tmul_zero]

omit [CharP k p] in
theorem tens_flat_mul (n : ℕ) (v : V) (w : W) :
    (tens F (flat p G)).X (p * n) (v ⊗ₜ w) = ∑ z ∈ Finset.antidiagonal n, F.X (p * z.1) v ⊗ₜ[k] G.X z.2 w ∧
    (tens F (flat p G)).Y (p * n) (v ⊗ₜ w) = ∑ z ∈ Finset.antidiagonal n, F.Y (p * z.1) v ⊗ₜ[k] G.Y z.2 w := by
  have hpos := hp.pos
  have key : ∀ (T : ℕ → V →ₗ[k] V) (S S' : ℕ → W →ₗ[k] W), (∀ n, S (p * n) = S' n) → (∀ n, ¬ p ∣ n → S n = 0) →
      ∑ z ∈ Finset.antidiagonal (p * n), T z.1 v ⊗ₜ[k] S z.2 w = ∑ z ∈ Finset.antidiagonal n, T (p * z.1) v ⊗ₜ[k] S' z.2 w := by
    intro T S S' h1 h2
    refine (Finset.sum_of_injOn (fun z => (p * z.1, p * z.2)) ?_ ?_ ?_ (fun z _ => by dsimp only; rw [h1])).symm
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hpos h.1) (Nat.eq_of_mul_eq_mul_left hpos h.2)
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.mem_antidiagonal] at h ⊢
      rw [← mul_add, h]
    · rintro ⟨x, y⟩ h h'
      rw [Finset.mem_antidiagonal] at h
      dsimp only at h ⊢
      by_cases hy : p ∣ y
      · obtain ⟨y, rfl⟩ := hy
        obtain ⟨x, rfl⟩ : p ∣ x := (Nat.dvd_add_left ⟨y, rfl⟩).1 (h ▸ ⟨n, rfl⟩)
        refine absurd ⟨(x, y), ?_, rfl⟩ h'
        simp only [Finset.mem_coe, Finset.mem_antidiagonal]
        exact Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_add, h])
      · rw [h2 y hy, LinearMap.zero_apply, tmul_zero]
  rw [tens_X, tens_Y]
  exact ⟨key _ _ _ (flat_X_mul hp G) (fun _ => flat_X_of_not_dvd G), key _ _ _ (flat_Y_mul hp G) (fun _ => flat_Y_of_not_dvd G)⟩

include hG

omit hF in
theorem tmul_mem_hw {c : ℕ} {v : V} (hv : v ∈ F.hw p c) (w : W) : v ⊗ₜ[k] w ∈ (tens F (flat p G)).hw p c := by
  have h1 := hp.one_lt
  refine ⟨?_, ?_, fun i hi hi' => ?_⟩
  · rw [(tens_flat_low hp hG h1 v w).1, hv.1, zero_tmul]
  · rw [OperatorFamily.h_apply, (tens_flat_low hp hG h1 v w).1, (tens_flat_low hp hG h1 v w).2, (tens_flat_low hp hG h1 _ w).1,
      (tens_flat_low hp hG h1 _ w).2, ← sub_tmul, ← OperatorFamily.h_apply, hv.2.1, smul_tmul']
  · rw [(tens_flat_low hp hG hi' v w).2, hv.2.2 i hi hi', zero_tmul]

include hF

/-- The highest weight families of `F ⊗ flat G` contain those of `F`, tensored with `G`. -/
theorem ss_shift_tens (hS : (tens F (flat p G)).HasStableComplements (p * q)) {c : ℕ} (hc : c < p) : (tens (F.shift p c) G).HasStableComplements q := by
  have hE := hF.tens hp (lev_flat hp hF.le hG)
  have hmem : ∀ t : F.hw p c ⊗[k] W, LinearMap.rTensor W (F.hw p c).subtype t ∈ (tens F (flat p G)).hw p c := by
    intro t
    induction t with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul v w => exact tmul_mem_hw hp hG v.2 w
  refine (hE.ss_shift hp hS hc).pull ((LinearMap.rTensor W (F.hw p c).subtype).codRestrict _ hmem) ?_ ?_
  · refine hom_of_tmul fun n hn v w => ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hE.coe_shift_X hp _ hn]
      change LinearMap.rTensor W _ _ = (tens F (flat p G)).X (p * n) (v.1 ⊗ₜ w)
      rw [(tens_flat_mul hp n _ _).1, tens_X, map_sum]
      exact Finset.sum_congr rfl fun z hz => by
        rw [Finset.mem_antidiagonal] at hz
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, hF.coe_shift_X hp _ (by omega)]
    · rw [hE.coe_shift_Y hp hc hn]
      change LinearMap.rTensor W _ _ = (tens F (flat p G)).Y (p * n) (v.1 ⊗ₜ w)
      rw [(tens_flat_mul hp n _ _).2, tens_Y, map_sum]
      exact Finset.sum_congr rfl fun z hz => by
        rw [Finset.mem_antidiagonal] at hz
        rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, hF.coe_shift_Y hp hc (by omega)]
  · intro x y h
    exact Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _) (congrArg Subtype.val h)

theorem gen_eq_top_of_tens [Nontrivial W] (hS : (tens F (flat p G)).HasStableComplements (p * q)) : F.gen p (F.hw p) = ⊤ := by
  have hE := hF.tens hp (lev_flat hp hF.le hG)
  have h1p := hp.one_lt
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hw
  have hlow : ∀ n < p, ∀ t, ctr φ ((tens F (flat p G)).X n t) = F.X n (ctr φ t) ∧ ctr φ ((tens F (flat p G)).Y n t) = F.Y n (ctr φ t) := by
    intro n hn t
    induction t with
    | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
    | tmul v w =>
      rw [(tens_flat_low hp hG hn v w).1, (tens_flat_low hp hG hn v w).2, ctr_tmul, ctr_tmul, ctr_tmul, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
  have hhw : ∀ c, ∀ t ∈ (tens F (flat p G)).hw p c, ctr φ t ∈ F.hw p c := fun c t ht => by
    refine ⟨by rw [← (hlow 1 h1p t).1, ht.1, map_zero], ?_, fun i hi hi' => by rw [← (hlow i hi' t).2, ht.2.2 i hi hi', map_zero]⟩
    rw [OperatorFamily.h_apply, ← (hlow 1 h1p t).1, ← (hlow 1 h1p t).2, ← (hlow 1 h1p _).1, ← (hlow 1 h1p _).2, ← map_sub, ← OperatorFamily.h_apply,
      ht.2.1, map_smul]
  have hle : (tens F (flat p G)).gen p ((tens F (flat p G)).hw p) ≤ (F.gen p (F.hw p)).comap (ctr φ) :=
    OperatorFamily.gen_le fun c hc i hi t ht => by
      rw [Submodule.mem_comap, (hlow i (by omega) t).2]; exact OperatorFamily.mem_gen hc hi (hhw c t ht)
  rw [hE.span_eq_top hp hS] at hle
  rw [eq_top_iff]
  intro v _
  have h := hle (Submodule.mem_top (x := v ⊗ₜ[k] w))
  rw [Submodule.mem_comap, ctr_tmul] at h
  exact (Submodule.smul_mem_iff _ hφ).1 h

end flat

end

/-- **The theorem for operators.** Let `p` be odd, and let `E ⊗ C` be semisimple with `C` nonzero. Then `E` is semisimple. -/
theorem ss_of_ss_tens {p : ℕ} [CharP k p] (hp : p.Prime) (hp2 : p ≠ 2) : ∀ (r : ℕ) (V W : Type v) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Nontrivial W] (E : OperatorFamily k V) (C : OperatorFamily k W), Good p r V E → Good p r W C →
    (tens E C).HasStableComplements (p ^ r) → E.HasStableComplements (p ^ r) := by
  intro r
  induction r with
  | zero =>
    intro V W _ _ _ _ _ E C hE _ _ U _
    obtain ⟨U', hU'⟩ := exists_isCompl U
    refine ⟨U', fun n hn v hv => ?_, hU'⟩
    obtain rfl : n = 0 := by simpa using hn
    rw [hE.X_zero, hE.Y_zero]; exact ⟨hv, hv⟩
  | succ r ih =>
    intro V W _ _ _ _ _ E C hE hC hS
    rw [pow_succ'] at hS ⊢
    obtain ⟨hE, hE'⟩ := hE
    obtain ⟨hC, hC'⟩ := hC
    obtain ⟨c, hc, v, -, hv0, hv⟩ := hC.exists_hw hp ⊤ (fun _ _ _ _ => ⟨trivial, trivial⟩) top_ne_bot
    have : Nontrivial (C.hw p c) := ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hD := (hC' c hc).dv
    -- `E ⊗ C'` is semisimple
    have h1 : (tens E (flat p (C.shift p c))).HasStableComplements (p * p ^ r) := by
      refine ss_of_tens_simp' hp hp2 hc (hE.tens hp (lev_flat hp hE.le hD)) ?_
      refine hS.pull (LinearMap.lTensor V (ev C p c) ∘ₗ (TensorProduct.assoc k V _ _).toLinearMap)
        (Hom.comp (Hom.lTensor (hom_ev hp hC hc) E) (hom_assoc _ _ _ _)) ?_
      rw [LinearMap.coe_comp]
      exact (Module.Flat.lTensor_preserves_injective_linearMap _ (ev_injective hp hC hc)).comp (LinearEquiv.injective _)
    refine hE.ss_of_shift hp (gen_eq_top_of_tens hp hE hD h1) fun c' hc' => ?_
    exact ih _ _ (E.shift p c') (C.shift p c) (hE' c' hc') (hC' c hc) (ss_shift_tens hp hE hD h1 hc')

end SL2Family
