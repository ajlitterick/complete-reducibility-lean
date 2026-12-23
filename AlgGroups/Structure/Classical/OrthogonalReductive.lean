/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalRoots
import AlgGroups.Structure.MatrixGroup.Reductive

/-!
# `SO_{2n}` and `SO_{2n+1}` are reductive

For `SO = soIdeal q` (the identity component of the reduced group `O(q)`), the natural module
`k^m` is an irreducible `SO(k)`-module in the cases below, hence semisimple, so
`isReductive_of_semisimple_natural` applies:

* `isReductive_soD`: `SO_{2n}`, `n ≥ 2`, any characteristic;
* `isReductive_soB`: `SO_{2n+1}`, `n ≥ 1`, characteristic `≠ 2`.

Irreducibility: a stable subspace `W` is stable under the diagonal torus (distinct weights), hence
spanned by coordinate vectors (`single_mem_of_sep`); the root curves then move any `e_b ∈ W` to
every `e_a`.
-/

universe u

open Matrix Polynomial QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms

namespace AlgebraicGeometry.GroupScheme.Orth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

/-- `W ≤ k^n` is stable under the `k`-points of `SO(q)`. -/
def SOStable (q : QuadraticForm k (n → k)) (W : Submodule k (n → k)) : Prop :=
  ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) (soIdeal k n q) g →
    ∀ w ∈ W, (pointMatrix g).mulVec w ∈ W

variable {q : QuadraticForm k (n → k)} {W : Submodule k (n → k)}

/-- Points of a polynomial curve in `O(q)` through `1` preserve a `SO(q)`-stable subspace. -/
lemma SOStable.curve (hW : SOStable q W) {A B : Matrix n n k}
    (h : IsCurveIn (oGroup k n q) (polyCurve A B)) (t : k) {w : n → k} (hw : w ∈ W) :
    (1 + t • A + t ^ 2 • B).mulVec w ∈ W := by
  obtain ⟨g, -, hgt⟩ := h.mem t
  rw [polyCurve_map] at hgt
  have hgt' : (g : Matrix n n k) = (polyCurve A B).map (Polynomial.eval t) := by
    rw [polyCurve_map]; exact hgt
  have hkill : KillsIdeal k (GLHopf k n) (soIdeal k n q) ((GLHopf.pointsEquiv k k n).symm g) :=
    fun f hf => by
      rw [← eval_curveMap (hu := h.isUnit_det) t g hgt' f, curveMap_eq_zero_of_mem_soIdeal h hf]
      simp
  have hM : pointMatrix ((GLHopf.pointsEquiv k k n).symm g) = 1 + t • A + t ^ 2 • B := by
    rw [← hgt]
    ext i j
    have := congrArg (fun g : Matrix.GeneralLinearGroup n k => (g : Matrix n n k) i j)
      (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k k n) g)
    exact this
  have := hW _ hkill w hw
  rwa [hM] at this

/-- Points of a diagonal torus contained in `SO(q)` preserve a `SO(q)`-stable subspace. -/
lemma SOStable.diag (hW : SOStable q W) {r : ℕ} (w : n → (Fin r → ℤ))
    (hle : soIdeal k n q ≤ wtTorusIdeal.{u} k w)
    (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) {v : n → k} (hv : v ∈ W) :
    (fun a => φ (AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k)) * v a) ∈ W := by
  let ψ : WithConv (GLHopf k n →ₐ[k] k) := WithConv.toConv (φ.comp (wtBialgHom.{u} k w).toAlgHom)
  have hkill : KillsIdeal k (GLHopf k n) (soIdeal k n q) ψ := fun f hf => by
    have := (mem_wtTorusIdeal k w f).1 (hle hf)
    change φ (wtBialgHom.{u} k w f) = 0
    rw [this, map_zero]
  have hM : pointMatrix ψ =
      Matrix.diagonal fun a => φ (AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k)) := by
    ext a b
    change φ (wtBialgHom.{u} k w (glX k n a b)) = _
    rw [wtBialgHom_glX']
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have := hW ψ hkill v hv
  rw [hM] at this
  convert this using 1
  funext a
  rw [Matrix.mulVec_diagonal]

end Generic

section Chars

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

/-- The character `x ↦ s ^ (x i)` of the lattice `ℤ^r`. -/
noncomputable def chiMon (s : kˣ) (i : Fin r) : Multiplicative (DiagM.{u} r) →* k where
  toFun x := ((s ^ ((Multiplicative.toAdd x).down i) : kˣ) : k)
  map_one' := by simp
  map_mul' x y := by simp [_root_.zpow_add]

/-- The algebra character of `k[ℤ^r]` given by `chiMon`. -/
noncomputable def chiChar (s : kˣ) (i : Fin r) : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (DiagM.{u} r) (chiMon s i)

omit [IsAlgClosed k] in
lemma chiChar_single (s : kˣ) (i : Fin r) (x : DiagM.{u} r) :
    chiChar s i (AddMonoidAlgebra.single x (1 : k)) = ((s ^ (x.down i) : kˣ) : k) := by
  simp [chiChar, chiMon, AddMonoidAlgebra.lift_single]

omit [IsAlgClosed k] in
lemma exists_unit_zpow_ne_one [Infinite k] {z : ℤ} (hz : z ≠ 0) : ∃ s : kˣ, s ^ z ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := Int.eq_nat_or_neg z
  have hN0 : N ≠ 0 := by rintro rfl; apply hz; rcases hN with h | h <;> simp [h]
  have h1 : ∀ x : k, x ≠ 0 → x ^ N = 1 := by
    intro x hx
    have h3 := congrArg (fun u : kˣ => (u : k)) (h (Units.mk0 x hx))
    have h2 : x ^ z = 1 := by simpa using h3
    rcases hN with h4 | h4
    · rw [h4] at h2; simpa using h2
    · rw [h4, _root_.zpow_neg, inv_eq_one] at h2; simpa using h2
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hp : (Polynomial.X ^ (m + 2) - Polynomial.X : k[X]) = 0 := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have := h1 x hx
      rw [hm] at this
      simp only [eval_sub, eval_pow, eval_X, eval_zero]
      rw [pow_succ, this]; ring
  have := congrArg (fun p : k[X] => p.coeff (m + 2)) hp
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at this

omit [IsAlgClosed k] [Fintype n] [DecidableEq n] in
lemma exists_char_sep (w : n → (Fin r → ℤ)) [Infinite k] {a b : n} (hab : w a ≠ w b) :
    ∃ φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k,
      φ (AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k)) ≠
        φ (AddMonoidAlgebra.single (wtVec.{u} w b) (1 : k)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  obtain ⟨s, hs⟩ := exists_unit_zpow_ne_one (k := k) (sub_ne_zero.2 hi)
  refine ⟨chiChar s i, ?_⟩
  simp only [chiChar_single, wtVec]
  intro h
  apply hs
  have h' : s ^ (w a i) = s ^ (w b i) := Units.ext h
  rw [_root_.zpow_sub, h', mul_inv_cancel]

end Chars

section Coord

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {W : Submodule k (n → k)}

/-- A subspace stable under diagonal operators separating the coordinates contains the coordinate
components of each of its vectors. -/
lemma single_mem_of_sep
    (hsep : ∀ a b, a ≠ b → ∃ d : n → k, (∀ v ∈ W, (fun x => d x * v x) ∈ W) ∧ d a ≠ d b)
    {v : n → k} (hv : v ∈ W) (a : n) : (Pi.single a (v a) : n → k) ∈ W := by
  choose! d hd using hsep
  have key : ∀ s : Finset n, a ∉ s →
      (fun x => (∏ b ∈ s, (d a b x - d a b b)) * v x) ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hv
    | insert b s hbs ih =>
      intro has
      have hab : b ≠ a := fun e => has (by simp [e])
      have has' : a ∉ s := fun e => has (Finset.mem_insert_of_mem e)
      have h1 := (hd a b hab.symm).1 _ (ih has')
      have h2 := W.sub_mem h1 (W.smul_mem (d a b b) (ih has'))
      convert h2 using 1
      funext x
      simp only [Finset.prod_insert hbs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hk := key (Finset.univ.erase a) (by simp)
  set Λ : k := ∏ b ∈ Finset.univ.erase a, (d a b a - d a b b) with hΛ
  have hΛ0 : Λ ≠ 0 := by
    rw [hΛ, Finset.prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.2 (hd a b (Finset.ne_of_mem_erase hb).symm).2
  have : (Λ⁻¹ • fun x => (∏ b ∈ Finset.univ.erase a, (d a b x - d a b b)) * v x) =
      Pi.single a (v a) := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [Λ, hΛ0]
    · have : (∏ b ∈ Finset.univ.erase a, (d a b x - d a b b)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩) (sub_self _)
      simp [this, hx]
  rw [← this]
  exact W.smul_mem _ hk

omit [Fintype n] in
lemma single_one_mem {a : n} {c : k} (hc : c ≠ 0) (h : (Pi.single a c : n → k) ∈ W) :
    (Pi.single a (1 : k) : n → k) ∈ W := by
  have := W.smul_mem c⁻¹ h
  convert this using 1
  funext x
  by_cases hx : x = a
  · subst hx; simp [hc]
  · simp [hx]

/-- Irreducibility from coordinate separation and transitivity. -/
lemma eq_top_of_sep_reach
    (hsep : ∀ a b, a ≠ b → ∃ d : n → k, (∀ v ∈ W, (fun x => d x * v x) ∈ W) ∧ d a ≠ d b)
    (hreach : ∀ a b, (Pi.single a (1 : k) : n → k) ∈ W → (Pi.single b (1 : k) : n → k) ∈ W)
    (hne : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hne
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have h1 := single_one_mem ha (single_mem_of_sep hsep hv a)
  rw [Submodule.eq_top_iff']
  intro u
  rw [← Finset.univ_sum_single u]
  refine W.sum_mem fun b _ => ?_
  exact single_one_mem' (hreach a b h1) (u b)
where
  single_one_mem' {b : n} (h : (Pi.single b (1 : k) : n → k) ∈ W) (c : k) :
      (Pi.single b c : n → k) ∈ W := by
    have := W.smul_mem c h
    convert this using 1
    funext x
    by_cases hx : x = b
    · subst hx; simp
    · simp [hx]

end Coord

section Final

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
  {q : QuadraticForm k (n → k)}

lemma sep_of_weights {W : Submodule k (n → k)} (hW : SOStable q W) {r : ℕ} (w : n → (Fin r → ℤ))
    (hle : soIdeal k n q ≤ wtTorusIdeal.{u} k w) (hinj : Function.Injective w) :
    ∀ a b, a ≠ b → ∃ d : n → k, (∀ v ∈ W, (fun x => d x * v x) ∈ W) ∧ d a ≠ d b := by
  intro a b hab
  obtain ⟨φ, hφ⟩ := exists_char_sep (k := k) w (fun e => hab (hinj e))
  exact ⟨fun x => φ (AddMonoidAlgebra.single (wtVec.{u} w x) (1 : k)),
    fun v hv => hW.diag w hle φ hv, hφ⟩

/-- If every nonzero `SO`-stable subspace is everything, the natural module is semisimple. -/
lemma semisimple_of_irred
    (hirr : ∀ W : Submodule k (n → k), SOStable q W → W ≠ ⊥ → W = ⊤) :
    ∀ W : Submodule k (n → k), SOStable q W → ∃ W' : Submodule k (n → k), IsCompl W W' ∧
      SOStable q W' := by
  intro W hW
  by_cases h : W = ⊥
  · refine ⟨⊤, h ▸ isCompl_bot_top, fun g _ w _ => Submodule.mem_top⟩
  · refine ⟨⊥, hirr W hW h ▸ isCompl_top_bot, fun g _ w hw => ?_⟩
    rw [Submodule.mem_bot] at hw
    simp [hw]

instance isDomain_quotient_soIdeal :
    IsDomain (GLHopf k n ⧸ soIdeal k n q) := by
  have : (soIdeal k n q).IsPrime := by unfold soIdeal; exact RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

end Final

section D

variable {k : Type u} [Field k] [IsAlgClosed k]

lemma orthWeightsD_injective (n : ℕ) : Function.Injective (orthWeightsD n) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j
  · have := congrFun h i
    simp [ClassicalRoots.eps, Pi.single_apply] at this
    simp [this]
  · have := congrFun h i
    simp [ClassicalRoots.eps, Pi.single_apply] at this
    split_ifs at this; simp_all
  · have := congrFun h i
    simp [ClassicalRoots.eps, Pi.single_apply] at this
    split_ifs at this
  · have := congrFun h i
    simp [ClassicalRoots.eps, Pi.single_apply] at this
    simp [this]

variable {n : ℕ} {W : Submodule k ((Fin n ⊕ Fin n) → k)}

lemma stepD (hW : SOStable (qD (Fin n) k) W) {a b : Fin n ⊕ Fin n} (hab : a ≠ b)
    (hab' : a ≠ b.swap) (hb : (Pi.single b (1 : k) : (Fin n ⊕ Fin n) → k) ∈ W) :
    (Pi.single a (1 : k) : (Fin n ⊕ Fin n) → k) ∈ W := by
  have h := hW.curve (isCurveIn_oGroup_rootD hab) 1 hb
  rw [mulVec_rootD_curve] at h
  have hsw : a.swap ≠ b := by
    rintro e; apply hab'; rw [← e, Sum.swap_swap]
  rw [Pi.single_eq_of_ne hsw] at h
  have := W.sub_mem h hb
  simpa using this

lemma reachD (hn : 2 ≤ n) (hW : SOStable (qD (Fin n) k) W) (a b : Fin n ⊕ Fin n)
    (hb : (Pi.single b (1 : k) : (Fin n ⊕ Fin n) → k) ∈ W) :
    (Pi.single a (1 : k) : (Fin n ⊕ Fin n) → k) ∈ W := by
  by_cases hab : a = b
  · rw [hab]; exact hb
  by_cases hab' : a = b.swap
  · obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin n ⊕ Fin n, c ≠ b ∧ c ≠ b.swap := by
      rcases b with i | i
      · obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin n) (by rw [Fintype.card_fin]; omega) i
        exact ⟨Sum.inl j, by simpa using hj, by simp⟩
      · obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin n) (by rw [Fintype.card_fin]; omega) i
        exact ⟨Sum.inl j, by simp, by simpa using hj⟩
    have hc := stepD hW hc1 hc2 hb
    refine stepD hW (a := a) (b := c) ?_ ?_ hc
    · rw [hab']; exact hc2.symm
    · rw [hab']; intro e; exact hc1 (Sum.swap_injective e).symm
  · exact stepD hW hab hab' hb

theorem soStable_eq_top_D (hn : 2 ≤ n) (hW : SOStable (qD (Fin n) k) W) (hne : W ≠ ⊥) :
    W = ⊤ :=
  eq_top_of_sep_reach (sep_of_weights hW (orthWeightsD n) (soIdeal_qD_le_wtTorusIdeal k n)
    (orthWeightsD_injective n)) (fun _ b ha => reachD hn hW b _ ha) hne

end D

section B

variable {k : Type u} [Field k] [IsAlgClosed k]

lemma orthWeightsB_injective (n : ℕ) : Function.Injective (orthWeightsB n) := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have := orthWeightsD_swap n b
    have h0 : orthWeightsD n b = 0 := h.symm
    have h1 := congrFun h0 (match b with | Sum.inl i => i | Sum.inr i => i)
    rcases b with i | i <;> simp [ClassicalRoots.eps] at h1
  · have h0 : orthWeightsD n a = 0 := h
    have h1 := congrFun h0 (match a with | Sum.inl i => i | Sum.inr i => i)
    rcases a with i | i <;> simp [ClassicalRoots.eps] at h1
  · exact congrArg some (orthWeightsD_injective n h)

variable {n : ℕ} {W : Submodule k (Option (Fin n ⊕ Fin n) → k)}

lemma stepB_none (h2 : (2 : k) ≠ 0) (hW : SOStable (qB (Fin n) k) W) (b : Fin n ⊕ Fin n)
    (hb : (Pi.single (some b) (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈ W) :
    (Pi.single none (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈ W := by
  have h1 := hW.curve (isCurveIn_oGroup_rootBs b.swap) 1 hb
  have h2' := hW.curve (isCurveIn_oGroup_rootBs b.swap) (-1) hb
  rw [mulVec_rootBs_curve] at h1 h2'
  have := W.sub_mem h1 h2'
  refine single_one_mem (c := 2) h2 ?_
  convert this using 1
  funext x
  rcases x with _ | x
  · simp
    norm_num
  · simp [Pi.single_apply]

lemma stepB_some (h2 : (2 : k) ≠ 0) (hW : SOStable (qB (Fin n) k) W) (c : Fin n ⊕ Fin n)
    (h0 : (Pi.single none (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈ W) :
    (Pi.single (some c) (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈ W := by
  have h1 := hW.curve (isCurveIn_oGroup_rootBs c) 1 h0
  rw [mulVec_rootBs_curve] at h1
  have := W.sub_mem h1 h0
  refine single_one_mem (c := -2) (by simpa using h2) ?_
  convert this using 1
  funext x
  rcases x with _ | x
  · simp
  · simp [Pi.single_apply]

theorem soStable_eq_top_B (h2 : (2 : k) ≠ 0) (hW : SOStable (qB (Fin n) k) W) (hne : W ≠ ⊥) :
    W = ⊤ := by
  refine eq_top_of_sep_reach (sep_of_weights hW (orthWeightsB n) (soIdeal_qB_le_wtTorusIdeal k n)
    (orthWeightsB_injective n)) (fun a b ha => ?_) hne
  have h0 : (Pi.single none (1 : k) : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    rcases a with _ | a
    · exact ha
    · exact stepB_none h2 hW a ha
  rcases b with _ | b
  · exact h0
  · exact stepB_some h2 hW b h0

end B

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **`SO_{2n}` is reductive** (`n ≥ 2`, any characteristic). -/
theorem isReductive_soD (n : ℕ) (hn : 2 ≤ n) :
    IsReductive k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸
      soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))) :=
  isReductive_of_semisimple_natural (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))
    (semisimple_of_irred fun _ hW hne => soStable_eq_top_D hn hW hne)

/-- **`SO_{2n+1}` is reductive** in characteristic `≠ 2` (`n ≥ 0`: for `n = 0` it is trivial). -/
theorem isReductive_soB (n : ℕ) (h2 : (2 : k) ≠ 0) :
    IsReductive k (Spec[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
      soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))) :=
  isReductive_of_semisimple_natural (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
    (semisimple_of_irred fun _ hW hne => soStable_eq_top_B h2 hW hne)

/-- `isReductive_soD`, stated for `soD` of `OrthogonalRoots`. -/
theorem isReductive_soD' (n : ℕ) (hn : 2 ≤ n) :
    IsReductive k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ soD.{u} k n)) :=
  isReductive_soD n hn

/-- `isReductive_soB`, stated for `soB` of `OrthogonalRoots`. -/
theorem isReductive_soB' (n : ℕ) (h2 : (2 : k) ≠ 0) :
    IsReductive k (Spec[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB.{u} k n)) :=
  isReductive_soB n h2

end Main

end AlgebraicGeometry.GroupScheme.Orth
