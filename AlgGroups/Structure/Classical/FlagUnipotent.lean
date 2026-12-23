/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.FlagParabolics

/-!
# The unipotent radical `U_λ` of the flag parabolic of `Sp°`, `SO_{2n}`, `SO_{2n+1}`

For the cocharacter `λ_m` (weights `ν ∈ {-1,0,1}`, `V = U ⊕ W ⊕ U*`; `FlagParabolics.lean`):

* `IsBlockUni ν g`: `g_ab = 0` if `ν a < ν b`, `g_ab = δ_ab` if `ν a = ν b`. Such `g` acts by
  `g(u,w,x) = (u + Bw + Dx, w + Ax, x)` (`mulVec_decomp`), with `Ablk`, `Bblk`, `Dblk` the blocks.
* **(a) Point description.** `soD_unipotent_iff`, `soB_unipotent_iff`: a `k`-point `x` of `SO` kills
  the dynamic unipotent ideal iff `ptMat x` is block unitriangular and `UEqs`: `x(Bw) + b_W(w,Ax) = 0`
  (`w ∈ W`, `x ∈ U*`) and `x(Dx) + q_W(Ax) = 0` (`x ∈ U*`), where `x(u)` is the pairing
  `polar q x u`.  (The equations are `presQ_iff_uEqs`,
  valid in every characteristic.)
  `soD_exists_unipotent`, `soB_exists_unipotent`: conversely every block unitriangular `g ∈ GL`
  satisfying `UEqs` is the matrix of a point (`ptMat_injective`: of exactly one). For `Sp°`,
  `sp_unipotent_iff`/`sp_exists_unipotent` give the isometry form.
* **(b) The curve `t ↦ (tA, tB, t²D)`** is `1 + t N₁ + t² N₂`, `N_c = lvlPart c g`
  (`curve_mulVec`; `curve_one_eq`: at `t = 1` it is `g`). It stays in the group
  (`exists_curve`, conjugation by `diag(t^ν)`; `soD_isCurveIn`, `soB_isCurveIn`, `sp_isCurveIn`), and
  therefore in the identity component (`killsIdeal_glPoint_of_blockUni`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj
open ClassicalForms QuadraticMap Polynomial

universe u
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AlgebraicGeometry
namespace GroupScheme
namespace FlagUnipotent

open FlagParabolics

section Generic

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] (ν : κ → ℤ)

/-- The projection of `v` onto the weight space of weight `c`. -/
def lproj (c : ℤ) (v : κ → k) : κ → k := fun a => if ν a = c then v a else 0

/-- Block unitriangular matrices for the weights `ν`: `g_ab = 0` if `ν a < ν b` and
`g_ab = δ_ab` if `ν a = ν b`. (This is `U_λ(k)` inside `GL_n(k)`.) -/
structure IsBlockUni (g : Matrix κ κ k) : Prop where
  zero : ∀ a b, ν a < ν b → g a b = 0
  one : ∀ a b, ν a = ν b → g a b = if a = b then 1 else 0

variable {ν}

lemma lproj_mem (c : ℤ) (v : κ → k) : lproj ν c v ∈ levelEq k ν c := by
  rw [mem_levelEq]; intro a ha; simp [lproj, ha]

lemma lproj_of_mem {c : ℤ} {v : κ → k} (hv : v ∈ levelEq k ν c) : lproj ν c v = v := by
  ext a; by_cases h : ν a = c
  · simp [lproj, h]
  · simp [lproj, h, (mem_levelEq).1 hv a h]

lemma lproj_add (c : ℤ) (u v : κ → k) : lproj ν c (u + v) = lproj ν c u + lproj ν c v := by
  ext a; by_cases h : ν a = c <;> simp [lproj, h]

lemma lproj_zero (c : ℤ) : lproj ν c (0 : κ → k) = 0 := by
  ext a; simp [lproj]

lemma lproj_lproj_ne {c c' : ℤ} (h : c ≠ c') (v : κ → k) : lproj ν c (lproj ν c' v) = 0 := by
  ext a; by_cases h1 : ν a = c
  · have : ν a ≠ c' := fun e => h (h1.symm.trans e)
    simp [lproj, h1, this, h]
  · simp [lproj, h1]

lemma lproj_eq_zero_of {c : ℤ} (hν : ∀ a, ν a ≠ c) (v : κ → k) : lproj ν c v = 0 := by
  ext a; simp [lproj, hν a]

lemma sum_lproj (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (v : κ → k) :
    lproj ν 1 v + lproj ν 0 v + lproj ν (-1) v = v := by
  ext a
  have := hr a
  have h : ν a = -1 ∨ ν a = 0 ∨ ν a = 1 := by omega
  rcases h with h | h | h <;> simp [lproj, h]

variable (g : Matrix κ κ k)

lemma mulVec_levelEq_lt (hg : IsBlockUni ν g) {c : ℤ} {u : κ → k} (hu : u ∈ levelEq k ν c)
    (a : κ) (ha : ν a < c) : g.mulVec u a = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ν b = c
  · rw [hg.zero a b (by omega), zero_mul]
  · rw [(mem_levelEq).1 hu b hb, mul_zero]

lemma mulVec_levelEq_eq (hg : IsBlockUni ν g) {c : ℤ} {u : κ → k} (hu : u ∈ levelEq k ν c)
    (a : κ) (ha : ν a = c) : g.mulVec u a = u a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · rw [hg.one a a rfl]; simp
  · intro b _ hba
    by_cases hb : ν b = c
    · rw [hg.one a b (by omega), ite_eq_right_iff.2 (fun h => absurd h.symm hba), zero_mul]
    · rw [(mem_levelEq).1 hu b hb, mul_zero]
  · simp

/-- The block `A : U* → W` of an element of `U_λ`. The blocks are `A : U* → W`, `B : W → U`, `D : U* → U`
(`g (u,w,x) = (u + Bw + Dx, w + Ax, x)`). -/
def Ablk (x : κ → k) : κ → k := lproj ν 0 (g.mulVec x)
/-- The block `B : W → U` of an element of `U_λ`. -/
def Bblk (w : κ → k) : κ → k := lproj ν 1 (g.mulVec w)
/-- The block `D : U* → U` of an element of `U_λ`. -/
def Dblk (x : κ → k) : κ → k := lproj ν 1 (g.mulVec x)

lemma mulVec_L1 (hg : IsBlockUni ν g) {u : κ → k} (hu : u ∈ levelEq k ν 1)
    (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) : g.mulVec u = u := by
  ext a
  have := hr a
  by_cases h : ν a = 1
  · exact mulVec_levelEq_eq g hg hu a h
  · rw [mulVec_levelEq_lt g hg hu a (by omega), (mem_levelEq).1 hu a h]

lemma mulVec_L0 (hg : IsBlockUni ν g) {w : κ → k} (hw : w ∈ levelEq k ν 0)
    (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) : g.mulVec w = w + Bblk (ν := ν) g w := by
  ext a
  have := hr a
  have h : ν a = -1 ∨ ν a = 0 ∨ ν a = 1 := by omega
  rcases h with h | h | h
  · rw [mulVec_levelEq_lt g hg hw a (by omega)]
    simp [lproj, h, Bblk, (mem_levelEq).1 hw a (by omega)]
  · rw [mulVec_levelEq_eq g hg hw a h]; simp [lproj, h, Bblk]
  · simp [lproj, h, Bblk, (mem_levelEq).1 hw a (by omega)]

lemma mulVec_Lm1 (hg : IsBlockUni ν g) {x : κ → k} (hx : x ∈ levelEq k ν (-1))
    (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) :
    g.mulVec x = x + Ablk (ν := ν) g x + Dblk (ν := ν) g x := by
  ext a
  have := hr a
  have h : ν a = -1 ∨ ν a = 0 ∨ ν a = 1 := by omega
  rcases h with h | h | h
  · rw [mulVec_levelEq_eq g hg hx a h]; simp [lproj, h, Ablk, Dblk]
  · simp [lproj, h, Ablk, Dblk, (mem_levelEq).1 hx a (by omega)]
  · simp [lproj, h, Ablk, Dblk, (mem_levelEq).1 hx a (by omega)]

lemma mulVec_decomp (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hg : IsBlockUni ν g) (v : κ → k) :
    g.mulVec v = v + Ablk (ν := ν) g (lproj ν (-1) v) + Bblk (ν := ν) g (lproj ν 0 v) +
      Dblk (ν := ν) g (lproj ν (-1) v) := by
  have hs := sum_lproj hr v
  have h3 : g.mulVec v = g.mulVec (lproj ν 1 v) + g.mulVec (lproj ν 0 v) +
      g.mulVec (lproj ν (-1) v) := by
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, hs]
  rw [h3, mulVec_L1 g hg (lproj_mem 1 v) hr, mulVec_L0 g hg (lproj_mem 0 v) hr,
    mulVec_Lm1 g hg (lproj_mem (-1) v) hr]
  calc _ = (lproj ν 1 v + lproj ν 0 v + lproj ν (-1) v) + Ablk (ν := ν) g (lproj ν (-1) v) +
        Bblk (ν := ν) g (lproj ν 0 v) + Dblk (ν := ν) g (lproj ν (-1) v) := by abel
    _ = _ := by rw [hs]

lemma Ablk_mem (x : κ → k) : Ablk (ν := ν) g x ∈ levelEq k ν 0 := lproj_mem _ _
lemma Bblk_mem (x : κ → k) : Bblk (ν := ν) g x ∈ levelEq k ν 1 := lproj_mem _ _
lemma Dblk_mem (x : κ → k) : Dblk (ν := ν) g x ∈ levelEq k ν 1 := lproj_mem _ _

lemma lproj_of_mem_ne {c c' : ℤ} {v : κ → k} (hv : v ∈ levelEq k ν c) (h : c ≠ c') :
    lproj ν c' v = 0 := by
  rw [← lproj_of_mem hv]; exact lproj_lproj_ne (Ne.symm h) _

end Generic

section Quad

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}

/-- Compatibility of a quadratic form `q` with the weight grading: the weight spaces of weight
`±1` are totally singular, and weight spaces `a`, `b` are orthogonal unless `a + b = 0`. -/
def Graded (ν : κ → ℤ) (q : QuadraticForm k (κ → k)) : Prop :=
  (∀ c, c ≠ 0 → ∀ v ∈ levelEq k ν c, q v = 0) ∧
    ∀ a b, a + b ≠ 0 → ∀ x ∈ levelEq k ν a, ∀ y ∈ levelEq k ν b, polar q x y = 0

variable {q : QuadraticForm k (κ → k)}

lemma q_three (hG : Graded ν q) {a b c : κ → k} (ha : a ∈ levelEq k ν 1) (hb : b ∈ levelEq k ν 0)
    (hc : c ∈ levelEq k ν (-1)) : q (a + b + c) = q b + polar q a c := by
  rw [QuadraticMap.map_add q (a + b) c, QuadraticMap.map_add q a b, QuadraticMap.polar_add_left,
    hG.1 1 (by norm_num) a ha, hG.1 (-1) (by norm_num) c hc, hG.2 1 0 (by norm_num) a ha b hb,
    hG.2 0 (-1) (by norm_num) b hb c hc]
  ring

lemma q_decomp (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) (v : κ → k) :
    q v = q (lproj ν 0 v) + polar q (lproj ν 1 v) (lproj ν (-1) v) := by
  conv_lhs => rw [← sum_lproj hr v]
  exact q_three hG (lproj_mem 1 v) (lproj_mem 0 v) (lproj_mem (-1) v)

variable (q) in
/-- The equations for `(A,B,D)` to give an isometry: `x(Bw) + b_W(w,Ax) = 0` for `w ∈ W`,
`x ∈ U*`, and `x(Dx) + q_W(Ax) = 0` for `x ∈ U*`. (The paper writes them as `x(Bw) = b_W(w,Ax)`
and `x(Dx) = q_W(Ax)`, which is correct up to the sign convention for `B` and `D`.) -/
def UEqs (g : Matrix κ κ k) : Prop :=
  (∀ w ∈ levelEq k ν 0, ∀ x ∈ levelEq k ν (-1),
      polar q x (Bblk (ν := ν) g w) + polar q w (Ablk (ν := ν) g x) = 0) ∧
    ∀ x ∈ levelEq k ν (-1), polar q x (Dblk (ν := ν) g x) + q (Ablk (ν := ν) g x) = 0

lemma q_mulVec_sub (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) {g : Matrix κ κ k}
    (hg : IsBlockUni ν g) {u w x : κ → k} (hu : u ∈ levelEq k ν 1) (hw : w ∈ levelEq k ν 0)
    (hx : x ∈ levelEq k ν (-1)) :
    q (g.mulVec (u + w + x)) = q (u + w + x) +
      ((polar q x (Bblk (ν := ν) g w) + polar q w (Ablk (ν := ν) g x)) +
        (polar q x (Dblk (ν := ν) g x) + q (Ablk (ν := ν) g x))) := by
  have e : g.mulVec (u + w + x) = (u + Bblk (ν := ν) g w + Dblk (ν := ν) g x) +
      (w + Ablk (ν := ν) g x) + x := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, mulVec_L1 g hg hu hr, mulVec_L0 g hg hw hr,
      mulVec_Lm1 g hg hx hr]
    abel
  rw [e, q_three hG (add_mem (add_mem hu (Bblk_mem g w)) (Dblk_mem g x))
      (add_mem hw (Ablk_mem g x)) hx, q_three hG hu hw hx,
    QuadraticMap.map_add q w (Ablk (ν := ν) g x),
    QuadraticMap.polar_add_left, QuadraticMap.polar_add_left]
  have c1 := QuadraticMap.polar_comm q x (Bblk (ν := ν) g w)
  have c2 := QuadraticMap.polar_comm q x (Dblk (ν := ν) g x)
  rw [← c1, ← c2]
  ring

/-- **`U_λ` as equations.** A block unitriangular matrix preserves `q` iff its blocks `(A,B,D)`
satisfy the equations `UEqs`. -/
theorem presQ_iff_uEqs (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hG : Graded ν q) {g : Matrix κ κ k}
    (hg : IsBlockUni ν g) :
    (∀ v, q (g.mulVec v) = q v) ↔ UEqs q (ν := ν) g := by
  constructor
  · intro h
    have key : ∀ w ∈ levelEq k ν 0, ∀ x ∈ levelEq k ν (-1),
        (polar q x (Bblk (ν := ν) g w) + polar q w (Ablk (ν := ν) g x)) +
          (polar q x (Dblk (ν := ν) g x) + q (Ablk (ν := ν) g x)) = 0 := by
      intro w hw x hx
      have := q_mulVec_sub hr hG hg (zero_mem _) hw hx
      rw [zero_add, h] at this
      linear_combination -this
    have h2 : ∀ x ∈ levelEq k ν (-1), polar q x (Dblk (ν := ν) g x) + q (Ablk (ν := ν) g x) = 0 := by
      intro x hx
      have := key 0 (zero_mem _) x hx
      have hB : Bblk (ν := ν) g (0 : κ → k) = 0 := by simp [Bblk, lproj_zero]
      rw [hB] at this
      simpa using this
    refine ⟨fun w hw x hx => ?_, h2⟩
    have := key w hw x hx
    rw [h2 x hx] at this
    simpa using this
  · rintro ⟨h1, h2⟩ v
    have hs := sum_lproj hr v
    have := q_mulVec_sub hr hG hg (lproj_mem 1 v) (lproj_mem 0 v) (lproj_mem (-1) v)
    rw [hs, h1 _ (lproj_mem 0 v) _ (lproj_mem (-1) v), h2 _ (lproj_mem (-1) v)] at this
    simpa using this

end Quad

section Curve

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}

/-- The part of `g` of level `c`: entries `g_ab` with `ν a - ν b = c`. For a block unitriangular
`g = (A,B,D)`, `lvlPart 1 g` carries `A` and `B` and `lvlPart 2 g` carries `D`. -/
def lvlPart (ν : κ → ℤ) (c : ℤ) (g : Matrix κ κ k) : Matrix κ κ k :=
  Matrix.of fun a b => if ν a - ν b = c then g a b else 0

lemma blockUni_entry (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {g : Matrix κ κ k} (hg : IsBlockUni ν g)
    (a b : κ) : g a b = (1 : Matrix κ κ k) a b + lvlPart ν 1 g a b + lvlPart ν 2 g a b := by
  have h1 := hr a
  have h2 := hr b
  simp only [Matrix.one_apply, lvlPart, Matrix.of_apply]
  rcases lt_trichotomy (ν a) (ν b) with h | h | h
  · have hab : a ≠ b := fun e => by subst e; omega
    rw [hg.zero a b h, if_neg hab, if_neg (by omega), if_neg (by omega)]; simp
  · rw [hg.one a b h]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg (by omega), if_neg (by omega)]; simp [hab]
  · have hab : a ≠ b := fun e => by subst e; omega
    rw [if_neg hab]
    split_ifs <;> first | omega | simp

lemma blockUni_curve_entry (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {g : Matrix κ κ k}
    (hg : IsBlockUni ν g) {t : k} (ht : t ≠ 0) (a b : κ) :
    ((1 : Matrix κ κ k) + t • lvlPart ν 1 g + t ^ 2 • lvlPart ν 2 g) a b =
      t ^ (ν a - ν b) * g a b := by
  have h1 := hr a
  have h2 := hr b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, lvlPart, Matrix.of_apply,
    smul_eq_mul]
  rcases lt_trichotomy (ν a) (ν b) with h | h | h
  · have hab : a ≠ b := fun e => by subst e; omega
    rw [hg.zero a b h, if_neg hab, if_neg (by omega), if_neg (by omega)]; simp
  · rw [hg.one a b h, if_neg (show ¬ (ν a - ν b = 1) by omega),
      if_neg (show ¬ (ν a - ν b = 2) by omega), show ν a - ν b = 0 by omega]
    simp
  · have hab : a ≠ b := fun e => by subst e; omega
    rw [if_neg hab]
    by_cases hd1 : ν a - ν b = 1
    · rw [if_pos hd1, if_neg (by omega), hd1]; simp
    · have hd2 : ν a - ν b = 2 := by omega
      rw [if_neg hd1, if_pos hd2, hd2]; simp

variable (S : Subgroup (Matrix.GeneralLinearGroup κ k))

/-- **The curve `t ↦ (tA, tB, t²D)`.** If `g ∈ S` is block unitriangular and `S` contains the
diagonal matrices `diag(t^{ν a})` for `t ≠ 0` (i.e. the image of `λ`), then `1 + t N₁ + t² N₂`,
where `N_c = lvlPart c g`, lies in `S` for all `t ∈ k`; at `t = 1` it is `g`. -/
lemma exists_curve (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) {g : Matrix.GeneralLinearGroup κ k}
    (hgS : g ∈ S) (hg : IsBlockUni ν (g : Matrix κ κ k))
    (hd : ∀ t : k, t ≠ 0 → ∃ d ∈ S, (d : Matrix κ κ k) = Matrix.diagonal fun a => t ^ ν a)
    (t : k) :
    ∃ h ∈ S, (h : Matrix κ κ k) =
      1 + t • lvlPart ν 1 (g : Matrix κ κ k) + t ^ 2 • lvlPart ν 2 (g : Matrix κ κ k) := by
  by_cases ht : t = 0
  · subst ht
    exact ⟨1, S.one_mem, by simp⟩
  · obtain ⟨d, hdS, hd'⟩ := hd t ht
    obtain ⟨h, hhd⟩ : ∃ h : Matrix.GeneralLinearGroup κ k, h = d * g * d⁻¹ := ⟨_, rfl⟩
    refine ⟨h, hhd ▸ S.mul_mem (S.mul_mem hdS hgS) (S.inv_mem hdS), ?_⟩
    have hh : h * d = d * g := by rw [hhd]; simp [mul_assoc]
    have hh' := congrArg (fun z : Matrix.GeneralLinearGroup κ k => (z : Matrix κ κ k)) hh
    simp only [Units.val_mul] at hh'
    rw [hd'] at hh'
    ext a b
    rw [blockUni_curve_entry hr hg ht a b]
    have e := congr_fun (congr_fun hh' a) b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    rw [zpow_sub₀ ht]
    have hb : t ^ ν b ≠ 0 := zpow_ne_zero _ ht
    field_simp
    simpa [mul_comm] using e

end Curve

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] {κ : Type} [Fintype κ] [DecidableEq κ]
  {ν : κ → ℤ} (S : Subgroup (Matrix.GeneralLinearGroup κ k))

/-- A block unitriangular element of `S` (with the diagonal torus of `λ` in `S`) lies in the
identity component of `S`: the curve `t ↦ (tA, tB, t²D)` joins it to `1`. -/
theorem killsIdeal_glPoint_of_blockUni (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1)
    {g : Matrix.GeneralLinearGroup κ k} (hgS : g ∈ S) (hg : IsBlockUni ν (g : Matrix κ κ k))
    (hd : ∀ t : k, t ≠ 0 → ∃ d ∈ S, (d : Matrix κ κ k) = Matrix.diagonal fun a => t ^ ν a) :
    KillsIdeal k (GLHopf k κ) (matrixIdentityIdeal k κ S) (GLHopf.glPoint g) := by
  have hc : IsCurveIn S (Orth.polyCurve (lvlPart ν 1 (g : Matrix κ κ k))
      (lvlPart ν 2 (g : Matrix κ κ k))) :=
    Orth.isCurveIn_polyCurve _ _ (exists_curve S hr hgS hg hd)
  intro f hf
  have h0 := curveMap_eq_zero_of_mem_matrixIdentityIdeal hc hf
  have hg1 : (g : Matrix κ κ k) = (Orth.polyCurve (lvlPart ν 1 (g : Matrix κ κ k))
      (lvlPart ν 2 (g : Matrix κ κ k))).map (Polynomial.eval 1) := by
    rw [Orth.polyCurve_map]
    ext a b
    simpa using blockUni_entry hr hg a b
  have := eval_curveMap (hu := hc.isUnit_det) 1 g hg1 f
  rw [h0] at this
  exact (by simpa using this.symm : ((GLHopf.pointsEquiv k k κ).symm g).ofConv f = 0)

lemma exists_pt_of_kills (J : Ideal (GLHopf k κ)) (y : WithConv (GLHopf k κ →ₐ[k] k))
    (h : KillsIdeal k (GLHopf k κ) J y) :
    ∃ x : WithConv ((GLHopf k κ ⧸ J) →ₐ[k] k), liftPt J x = y := by
  refine ⟨WithConv.toConv (Ideal.Quotient.liftₐ J y.ofConv h), ?_⟩
  change WithConv.toConv _ = _
  ext f
  rfl

/-- Existence of the point of `GL_n / J°` with a given block unitriangular matrix `g ∈ S`. -/
theorem exists_pt_of_blockUni (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1)
    {g : Matrix.GeneralLinearGroup κ k} (hgS : g ∈ S) (hg : IsBlockUni ν (g : Matrix κ κ k))
    (hd : ∀ t : k, t ≠ 0 → ∃ d ∈ S, (d : Matrix κ κ k) = Matrix.diagonal fun a => t ^ ν a) :
    ∃ x : WithConv ((GLHopf k κ ⧸ matrixIdentityIdeal k κ S) →ₐ[k] k),
      ptMat _ x = (g : Matrix κ κ k) := by
  obtain ⟨x, hx⟩ := exists_pt_of_kills _ _ (killsIdeal_glPoint_of_blockUni S hr hgS hg hd)
  refine ⟨x, ?_⟩
  ext a b
  have := congrArg (fun z : WithConv (GLHopf k κ →ₐ[k] k) => z.ofConv (glX k κ a b)) hx
  simpa [liftPt, ptMat, Orth.glPoint_ofConv_glX] using this

end Points

section Diag

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The invertible diagonal matrix `diag f`. -/
def diagGL (f : κ → k) (hf : ∀ a, f a ≠ 0) : Matrix.GeneralLinearGroup κ k :=
  ⟨Matrix.diagonal f, Matrix.diagonal fun a => (f a)⁻¹,
    by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := κ) (α := k)
      exact mul_inv_cancel₀ (hf _),
    by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := κ) (α := k)
      exact inv_mul_cancel₀ (hf _)⟩

lemma diagGL_mulVec (f : κ → k) (hf : ∀ a, f a ≠ 0) (v : κ → k) :
    (diagGL f hf : Matrix κ κ k).mulVec v = fun a => f a * v a := by
  ext a; simp [diagGL, Matrix.mulVec_diagonal]

lemma zpow_pair {t : k} (ht : t ≠ 0) {a b : ℤ} (e : a + b = 0) : t ^ a * t ^ b = 1 := by
  rw [← zpow_add₀ ht, e, zpow_zero]

end Diag

section Forms

variable {k : Type u} [Field k] (n m : ℕ)

lemma term_zero_D {a b : ℤ} (hab : a + b ≠ 0) {x y : Fin n ⊕ Fin n → k}
    (hx : x ∈ levelEq k (flagNuD n m) a) (hy : y ∈ levelEq k (flagNuD n m) b) (i : Fin n) :
    x (Sum.inl i) * y (Sum.inr i) = 0 := by
  by_contra h
  rw [mul_eq_zero, not_or] at h
  have h1 : flagNuD n m (Sum.inl i) = a := by
    by_contra hh; exact h.1 ((mem_levelEq).1 hx _ hh)
  have h2 : flagNuD n m (Sum.inr i) = b := by
    by_contra hh; exact h.2 ((mem_levelEq).1 hy _ hh)
  rw [flagNuD_inl] at h1
  rw [flagNuD_inr] at h2
  omega

theorem graded_D : Graded (flagNuD n m) (qD (Fin n) k) := by
  refine ⟨fun c hc v hv => ?_, fun a b hab x hx y hy => ?_⟩
  · rw [qD_apply]
    exact Finset.sum_eq_zero fun i _ => term_zero_D n m (by omega) hv hv i
  · rw [polar_qD]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [term_zero_D n m hab hx hy i, term_zero_D n m (by omega) hy hx i, add_zero]

lemma restrict_some {c : ℤ} {v : Option (Fin n ⊕ Fin n) → k} (hv : v ∈ levelEq k (flagNuB n m) c) :
    (fun s => v (some s)) ∈ levelEq k (flagNuD n m) c :=
  fun s hs => (mem_levelEq).1 hv (some s) (by simpa using hs)

theorem graded_B : Graded (flagNuB n m) (qB (Fin n) k) := by
  refine ⟨fun c hc v hv => ?_, fun a b hab x hx y hy => ?_⟩
  · rw [qB_apply_eq_qD, (mem_levelEq).1 hv none (by simp; omega), (graded_D n m).1 c hc _
      (restrict_some n m hv)]
    simp
  · rw [polar_qB]
    have hxn : x none * y none = 0 := by
      by_contra h
      rw [mul_eq_zero, not_or] at h
      have h1 : (0 : ℤ) = a := by
        by_contra hh; exact h.1 ((mem_levelEq).1 hx none (by simpa using hh))
      have h2 : (0 : ℤ) = b := by
        by_contra hh; exact h.2 ((mem_levelEq).1 hy none (by simpa using hh))
      omega
    have hs : ∑ i, (x (some (Sum.inl i)) * y (some (Sum.inr i)) +
        y (some (Sum.inl i)) * x (some (Sum.inr i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [term_zero_D n m hab (restrict_some n m hx) (restrict_some n m hy) i,
        term_zero_D n m (by omega) (restrict_some n m hy) (restrict_some n m hx) i, add_zero]
    rw [hs, mul_assoc, hxn]; simp

end Forms

section Bridge2

variable {k : Type u} [Field k] [IsAlgClosed k] {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ}
  {w : κ → (Fin r → ℤ)} (y : Fin r → ℤ) (ν : κ → ℤ)
  (hν : ∀ i, ν i = ∑ l, y l * w i l) (J : Ideal (GLHopf k κ)) [J.IsHopfIdeal k]
  (hJ : J ≤ wtTorusIdeal.{u} k w) (x : WithConv ((GLHopf k κ ⧸ J) →ₐ[k] k))

include hν hJ

/-- `U_λ(G)(k)` for `G = GL_n / J ⊇ T`: the matrix of `x` is block unitriangular. -/
theorem unipotent_iff_blockUni :
    KillsIdeal k (GLHopf k κ ⧸ J)
        (dynamicUnipotentIdeal k (GLHopf k κ ⧸ J) (cocharOfWeightsWt y ν hν J hJ)) x ↔
      IsBlockUni ν (ptMat J x) :=
  (killsIdeal_dynamicUnipotentIdeal_wt_iff y ν hν J hJ x).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.zero, h.one⟩⟩

end Bridge2

section SOD

variable {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}

lemma diag_mem_oGroup_D (t : k) (ht : t ≠ 0) :
    ∃ d ∈ oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k),
      (d : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) =
        Matrix.diagonal fun a => t ^ flagNuD n m a := by
  refine ⟨diagGL _ (fun a => zpow_ne_zero _ ht), ?_, rfl⟩
  rw [Orth.mem_oGroup_iff]
  intro v
  rw [diagGL_mulVec, qD_apply, qD_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := zpow_pair ht (a := flagNuD n m (Sum.inl i)) (b := flagNuD n m (Sum.inr i))
    (by simp)
  linear_combination (v (Sum.inl i) * v (Sum.inr i)) * this

lemma diag_mem_oGroup_B (t : k) (ht : t ≠ 0) :
    ∃ d ∈ oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k),
      (d : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) =
        Matrix.diagonal fun a => t ^ flagNuB n m a := by
  refine ⟨diagGL _ (fun a => zpow_ne_zero _ ht), ?_, rfl⟩
  rw [Orth.mem_oGroup_iff]
  intro v
  rw [diagGL_mulVec, qB_apply, qB_apply]
  have h0 : (t ^ flagNuB n m none) = 1 := by simp
  rw [h0]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ => ?_
  have := zpow_pair ht (a := flagNuB n m (some (Sum.inl i))) (b := flagNuB n m (some (Sum.inr i)))
    (by simp)
  linear_combination (v (some (Sum.inl i)) * v (some (Sum.inr i))) * this

lemma diag_mem_spGroup (t : k) (ht : t ≠ 0) :
    ∃ d ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k),
      (d : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) =
        Matrix.diagonal fun a => t ^ flagNuD n m a := by
  refine ⟨diagGL _ (fun a => zpow_ne_zero _ ht), ?_, rfl⟩
  rw [spGroup, mem_invariantGroup_iff]
  intro vs
  simp only [diagGL_mulVec, ClassicalForms.ωStd_apply_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := zpow_pair ht (a := flagNuD n m (Sum.inl i)) (b := flagNuD n m (Sum.inr i))
    (by simp)

  linear_combination (vs 0 (Sum.inr i) * vs 1 (Sum.inl i) - vs 0 (Sum.inl i) * vs 1 (Sum.inr i)) * this

end SOD

section CurveVec

variable {k : Type*} [Field k] {κ : Type} [Fintype κ] [DecidableEq κ] {ν : κ → ℤ}

lemma lvlPart_one_mulVec (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) (v : κ → k) :
    (lvlPart ν 1 g).mulVec v =
      Ablk (ν := ν) g (lproj ν (-1) v) + Bblk (ν := ν) g (lproj ν 0 v) := by
  ext a
  have ha := hr a
  have e1 : ∀ c : ℤ, (g.mulVec (lproj ν c v)) a = ∑ b, if ν b = c then g a b * v b else 0 := by
    intro c
    simp only [Matrix.mulVec, dotProduct, lproj]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  simp only [Ablk, Bblk, lproj, Pi.add_apply, e1]
  simp only [Matrix.mulVec, dotProduct, lvlPart, Matrix.of_apply]
  have h : ν a = -1 ∨ ν a = 0 ∨ ν a = 1 := by omega
  rcases h with h | h | h
  · simp only [h]
    simp only [show ¬ ((-1 : ℤ) = 0) by norm_num, show ¬ ((-1 : ℤ) = 1) by norm_num, if_false, add_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := hr b
    rw [if_neg (by omega)]; simp
  · simp only [h, if_true, show ¬ ((0 : ℤ) = 1) by norm_num, if_false, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hr b
    by_cases hb : ν b = -1
    · rw [if_pos (by omega), if_pos hb]
    · rw [if_neg (by omega), if_neg hb]; simp
  · simp only [h, if_true, show ¬ ((1 : ℤ) = 0) by norm_num, if_false, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hr b
    by_cases hb : ν b = 0
    · rw [if_pos (by omega), if_pos hb]
    · rw [if_neg (by omega), if_neg hb]; simp

lemma lvlPart_two_mulVec (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) (v : κ → k) :
    (lvlPart ν 2 g).mulVec v = Dblk (ν := ν) g (lproj ν (-1) v) := by
  ext a
  have ha := hr a
  simp only [Dblk, lproj, Matrix.mulVec, dotProduct, lvlPart, Matrix.of_apply]
  by_cases h : ν a = 1
  · simp only [h, if_true]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hr b
    by_cases hb : ν b = -1
    · rw [if_pos (by omega), if_pos hb]
    · rw [if_neg (by omega), if_neg hb]; simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := hr b
    rw [if_neg (by omega)]; simp

/-- **The curve `t ↦ (tA, tB, t²D)` acting on `V = U ⊕ W ⊕ U*`.** -/
theorem curve_mulVec (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (g : Matrix κ κ k) (t : k) (v : κ → k) :
    ((1 : Matrix κ κ k) + t • lvlPart ν 1 g + t ^ 2 • lvlPart ν 2 g).mulVec v =
      v + t • (Ablk (ν := ν) g (lproj ν (-1) v) + Bblk (ν := ν) g (lproj ν 0 v)) +
        t ^ 2 • Dblk (ν := ν) g (lproj ν (-1) v) := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, lvlPart_one_mulVec hr, lvlPart_two_mulVec hr]

/-- At `t = 1` the curve is `g` (so the curve joins `1` to `g`). -/
lemma curve_one_eq {g : Matrix κ κ k} (hr : ∀ a, -1 ≤ ν a ∧ ν a ≤ 1) (hg : IsBlockUni ν g) :
    (1 : Matrix κ κ k) + (1 : k) • lvlPart ν 1 g + (1 : k) ^ 2 • lvlPart ν 2 g = g := by
  ext a b
  simpa using (blockUni_entry hr hg a b).symm

end CurveVec

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}

/-- A point of `GL_n / J` is determined by its matrix. -/
lemma ptMat_injective {κ : Type} [Fintype κ] [DecidableEq κ] (J : Ideal (GLHopf k κ))
    {x x' : WithConv ((GLHopf k κ ⧸ J) →ₐ[k] k)} (h : ptMat J x = ptMat J x') : x = x' := by
  have h1 : (liftPt J x).ofConv = (liftPt J x').ofConv := by
    apply glHopf_algHom_ext k κ
    intro i j
    simpa [liftPt, ptMat] using congr_fun (congr_fun h i) j
  have h2 : x.ofConv = x'.ofConv := by
    apply AlgHom.ext
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact AlgHom.congr_fun h1 f
  exact congrArg WithConv.toConv h2

/-! #### Type `D` -/

/-- **`U_λ(SO_{2n})(k)`**: a `k`-point of `SO_{2n}` lies in the unipotent radical
of `P_λ` iff its matrix is block unitriangular, `g(u,w,x) = (u + Bw + Dx, w + Ax, x)`, and the
blocks satisfy `x(Bw) + b_W(w,Ax) = 0`, `x(Dx) + q_W(Ax) = 0` (`UEqs`). -/
theorem soD_unipotent_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicUnipotentIdeal k _ (soDFlagCochar k n m)) x ↔
      IsBlockUni (flagNuD n m) (ptMat _ x) ∧
        UEqs (qD (Fin n) k) (ν := flagNuD n m) (ptMat _ x) := by
  have hiff := unipotent_iff_blockUni (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (Orth.orthWeightsD_inl n) (Orth.orthWeightsD_inr n)) _
    (Orth.soIdeal_qD_le_wtTorusIdeal.{u} k n) x
  refine ⟨fun h => ?_, fun h => hiff.2 h.1⟩
  have hb := hiff.1 h
  refine ⟨hb, ?_⟩
  have hO := Orth.mem_oGroup_of_kills_D k (ptGL _ x)
    (by rw [glPoint_ptGL]; exact killsIdeal_liftPt _ _)
  refine (presQ_iff_uEqs (flagNuD_range n m) (graded_D n m) hb).1 fun v => ?_
  have := (Orth.mem_oGroup_iff _ _).1 hO v
  rwa [ptGL_coe] at this

/-- Every block unitriangular isometry `g = (A,B,D)` of `q_D` (equivalently, satisfying the
equations) is the matrix of a unique point of `U_λ(SO_{2n})`. -/
theorem soD_exists_unipotent (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hg : IsBlockUni (flagNuD n m) (g : Matrix _ _ k))
    (hE : UEqs (qD (Fin n) k) (ν := flagNuD n m) (g : Matrix _ _ k)) :
    ∃ x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)) →ₐ[k] k),
      KillsIdeal k _ (dynamicUnipotentIdeal k _ (soDFlagCochar k n m)) x ∧
        ptMat _ x = (g : Matrix _ _ k) := by
  have gO : g ∈ oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k) :=
    (Orth.mem_oGroup_iff _ _).2 ((presQ_iff_uEqs (flagNuD_range n m) (graded_D n m) hg).2 hE)
  obtain ⟨x, hx⟩ := exists_pt_of_blockUni (oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k))
    (flagNuD_range n m) gO hg (fun t ht => diag_mem_oGroup_D (n := n) (m := m) t ht)
  exact ⟨x, (soD_unipotent_iff x).2 ⟨hx ▸ hg, hx ▸ hE⟩, hx⟩

/-- **The curve in `SO_{2n}`**: for `g ∈ O(q_D)` block unitriangular, `t ↦ (tA, tB, t²D)`
(i.e. `1 + t N₁ + t² N₂`) is a curve in `O(q_D)` through `1`, hence (`curveMap_eq_zero_of_mem_soIdeal`)
in `SO_{2n}`; `curve_mulVec` gives its action and `curve_one_eq` that at `t = 1` it is `g`. -/
theorem soD_isCurveIn (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hgO : g ∈ oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k))
    (hg : IsBlockUni (flagNuD n m) (g : Matrix _ _ k)) :
    IsCurveIn (oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k))
      (Orth.polyCurve (lvlPart (flagNuD n m) 1 (g : Matrix _ _ k))
        (lvlPart (flagNuD n m) 2 (g : Matrix _ _ k))) :=
  Orth.isCurveIn_polyCurve _ _
    (exists_curve _ (flagNuD_range n m) hgO hg (fun t ht => diag_mem_oGroup_D (n := n) (m := m) t ht))

/-! #### Type `B` -/

/-- **`U_λ(SO_{2n+1})(k)`**: as `soD_unipotent_iff`, with `q_B`. -/
theorem soB_unipotent_iff
    (x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicUnipotentIdeal k _ (soBFlagCochar k n m)) x ↔
      IsBlockUni (flagNuB n m) (ptMat _ x) ∧
        UEqs (qB (Fin n) k) (ν := flagNuB n m) (ptMat _ x) := by
  have hiff := unipotent_iff_blockUni (flagWt n m) (flagNuB n m)
    (flagNuB_eq_sum n m _ (Orth.orthWeightsB_none n) (fun _ => Orth.orthWeightsB_some n _)
      (fun _ => Orth.orthWeightsB_some n _)) _
    (Orth.soIdeal_qB_le_wtTorusIdeal.{u} k n) x
  refine ⟨fun h => ?_, fun h => hiff.2 h.1⟩
  have hb := hiff.1 h
  refine ⟨hb, ?_⟩
  have hO := Orth.mem_oGroup_of_kills_B k (ptGL _ x)
    (by rw [glPoint_ptGL]; exact killsIdeal_liftPt _ _)
  refine (presQ_iff_uEqs (flagNuB_range n m) (graded_B n m) hb).1 fun v => ?_
  have := (Orth.mem_oGroup_iff _ _).1 hO v
  rwa [ptGL_coe] at this

theorem soB_exists_unipotent (g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k)
    (hg : IsBlockUni (flagNuB n m) (g : Matrix _ _ k))
    (hE : UEqs (qB (Fin n) k) (ν := flagNuB n m) (g : Matrix _ _ k)) :
    ∃ x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
        soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) →ₐ[k] k),
      KillsIdeal k _ (dynamicUnipotentIdeal k _ (soBFlagCochar k n m)) x ∧
        ptMat _ x = (g : Matrix _ _ k) := by
  have gO : g ∈ oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) :=
    (Orth.mem_oGroup_iff _ _).2 ((presQ_iff_uEqs (flagNuB_range n m) (graded_B n m) hg).2 hE)
  obtain ⟨x, hx⟩ := exists_pt_of_blockUni (oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
    (flagNuB_range n m) gO hg (fun t ht => diag_mem_oGroup_B (n := n) (m := m) t ht)
  exact ⟨x, (soB_unipotent_iff x).2 ⟨hx ▸ hg, hx ▸ hE⟩, hx⟩

theorem soB_isCurveIn (g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k)
    (hgO : g ∈ oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
    (hg : IsBlockUni (flagNuB n m) (g : Matrix _ _ k)) :
    IsCurveIn (oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
      (Orth.polyCurve (lvlPart (flagNuB n m) 1 (g : Matrix _ _ k))
        (lvlPart (flagNuB n m) 2 (g : Matrix _ _ k))) :=
  Orth.isCurveIn_polyCurve _ _
    (exists_curve _ (flagNuB_range n m) hgO hg (fun t ht => diag_mem_oGroup_B (n := n) (m := m) t ht))

/-! #### Type `C` (isometry form only) -/

/-- **`U_λ(Sp_{2n}°)(k)`**: block unitriangular symplectic matrices. -/
theorem sp_unipotent_iff
    (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) :
    KillsIdeal k _ (dynamicUnipotentIdeal k _ (spFlagCochar k n m)) x ↔
      IsBlockUni (flagNuD n m) (ptMat _ x) ∧
        ∀ v w : Fin n ⊕ Fin n → k,
          ωStd (Fin n) k ((ptMat _ x).mulVec v) ((ptMat _ x).mulVec w) = ωStd (Fin n) k v w := by
  have hiff := unipotent_iff_blockUni (flagWt n m) (flagNuD n m)
    (flagNuD_eq_sum n m _ (spWeights_inl n) (spWeights_inr n)) _
    (spConnIdeal_le_spTorusIdeal.{u} k n) x
  refine ⟨fun h => ⟨hiff.1 h, fun v w => ?_⟩, fun h => hiff.2 h.1⟩
  have := spGroup_apply _ (sp_ptGL_mem x) v w
  rwa [ptGL_coe] at this

theorem sp_exists_unipotent (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hg : IsBlockUni (flagNuD n m) (g : Matrix _ _ k))
    (hω : ∀ v w : Fin n ⊕ Fin n → k,
      ωStd (Fin n) k ((g : Matrix _ _ k).mulVec v) ((g : Matrix _ _ k).mulVec w) = ωStd (Fin n) k v w) :
    ∃ x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k),
      KillsIdeal k _ (dynamicUnipotentIdeal k _ (spFlagCochar k n m)) x ∧
        ptMat _ x = (g : Matrix _ _ k) := by
  have gS : g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k) := by
    rw [spGroup, mem_invariantGroup_iff]
    intro vs
    exact hω (vs 0) (vs 1)
  obtain ⟨x, hx⟩ := exists_pt_of_blockUni (spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k))
    (flagNuD_range n m) gS hg (fun t ht => diag_mem_spGroup (n := n) (m := m) t ht)
  exact ⟨x, (sp_unipotent_iff x).2 ⟨hx ▸ hg, hx ▸ hω⟩, hx⟩

theorem sp_isCurveIn (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hgS : g ∈ spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k))
    (hg : IsBlockUni (flagNuD n m) (g : Matrix _ _ k)) :
    IsCurveIn (spGroup k (Fin n ⊕ Fin n) (ωStd (Fin n) k))
      (Orth.polyCurve (lvlPart (flagNuD n m) 1 (g : Matrix _ _ k))
        (lvlPart (flagNuD n m) 2 (g : Matrix _ _ k))) :=
  Orth.isCurveIn_polyCurve _ _
    (exists_curve _ (flagNuD_range n m) hgS hg (fun t ht => diag_mem_spGroup (n := n) (m := m) t ht))

end Main

end FlagUnipotent
end GroupScheme
end AlgebraicGeometry
