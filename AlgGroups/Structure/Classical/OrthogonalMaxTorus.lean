/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalRoots
import AlgGroups.Structure.MatrixGroup.MaxTorus

/-!
# The diagonal torus of `SO_{2n}` and `SO_{2n+1}` is a maximal torus

For `A = k[SO(q)] = GLHopf k n ⧸ soIdeal q` with `q = qD` or `qB` (any characteristic, including
`qB` in characteristic 2), the image of `wtTorusIdeal (orthWeights{D,B} n)` is a maximal torus
ideal (`isMaxTorusIdeal_torusIdealD`, `isMaxTorusIdeal_torusIdealB`).

Proof, via the criterion `isMaxTorusIdeal_map_wtTorusIdeal`:
* a point of `SO` kills `oIdeal`, hence lies in `O(q)` (`mem_oGroup_of_kills_D`, `mem_oGroup_of_kills_B`);
* the weights are pairwise distinct, so some torus point separates any two indices, and a point
  commuting with `T(k)` is diagonal (`diag_of_commute`);
* a diagonal point of `O(q_D)` has `g_{ii} g_{i'i'} = 1`, so lies in `T(k)`; a diagonal point of
  `O(q_B)` has in addition `g_{00}² = 1` (the `c² = 1` argument), so is `t · f` with `t ∈ T(k)` and
  `f² = 1`.
-/

universe u

open Matrix AlgebraicGeometry GroupScheme ClassicalForms

namespace AlgebraicGeometry.GroupScheme.Orth

section Generic

variable (k : Type u) [Field k] [IsAlgClosed k] {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [IsAlgClosed k] in
lemma glPoint_ofConv_glX (h : Matrix.GeneralLinearGroup ι k) (a b : ι) :
    (GLHopf.glPoint h).ofConv (glX k ι a b) = (h : Matrix ι ι k) a b := by
  have := pointsEquiv_apply_entry (k := k) (GLHopf.glPoint h) a b
  rw [GLHopf.pointsEquiv_glPoint] at this
  exact this.symm

/-- The `a`-th coordinate of `X v`, as an element of `GLHopf`. -/
noncomputable def linForm (a : ι) (v : ι → k) : GLHopf k ι :=
  ∑ b, algebraMap k (GLHopf k ι) (v b) * glX k ι a b

omit [IsAlgClosed k] in
lemma ofConv_linForm (h : Matrix.GeneralLinearGroup ι k) (a : ι) (v : ι → k) :
    (GLHopf.glPoint h).ofConv (linForm k a v) = ((h : Matrix ι ι k).mulVec v) a := by
  simp only [linForm, map_sum, map_mul, glPoint_ofConv_glX, AlgHom.commutes, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

omit [IsAlgClosed k] in
/-- Generic: if `q(g v) - q(v)` is a polynomial `P v` in the entries of `g`, a point killing the
vanishing ideal of `O(q)` lies in `O(q)`. -/
lemma mem_oGroup_of_kills_oIdeal (q : QuadraticForm k (ι → k)) (P : (ι → k) → GLHopf k ι)
    (hP : ∀ (h : Matrix.GeneralLinearGroup ι k) (v : ι → k),
      (GLHopf.glPoint h).ofConv (P v) = q ((h : Matrix ι ι k).mulVec v) - q v)
    (g : Matrix.GeneralLinearGroup ι k)
    (hg : KillsIdeal k (GLHopf k ι) (oIdeal k ι q) (GLHopf.glPoint g)) :
    g ∈ oGroup k ι q := by
  rw [Orth.mem_oGroup_iff]
  intro v
  have hmem : P v ∈ oIdeal k ι q := by
    change P v ∈ vanishingIdeal k _ _
    rw [mem_vanishingIdeal_iff]
    rintro p ⟨h, hh, rfl⟩
    have h1 := hP h v
    have h2 := (Orth.mem_oGroup_iff q h).1 hh v
    change (GLHopf.glPoint h).ofConv (P v) = 0
    rw [h1, h2, sub_self]
  have := hg _ hmem
  rw [hP, sub_eq_zero] at this
  exact this

lemma killsIdeal_oIdeal_of_soIdeal (q : QuadraticForm k (ι → k)) (g : Matrix.GeneralLinearGroup ι k)
    (hg : KillsIdeal k (GLHopf k ι) (soIdeal k ι q) (GLHopf.glPoint g)) :
    KillsIdeal k (GLHopf k ι) (oIdeal k ι q) (GLHopf.glPoint g) :=
  fun x hx => hg x (matrixGroupIdeal_le_matrixIdentityIdeal k ι (oGroup k ι q) hx)

/-- The character `x ↦ ∏ i, (u i)^(x i)` of `ℤ^r`, as a `k`-algebra map `k[ℤ^r] → k`. -/
noncomputable def diagChar (u : Fin r → kˣ) :
    AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (DiagM.{u} r)
    { toFun := fun x => ((∏ i, u i ^ (Additive.ofMul x).down i : kˣ) : k)
      map_one' := by
        change (((∏ i, u i ^ (0 : ℤ) : kˣ)) : k) = 1
        simp
      map_mul' := fun x y => by
        change ((∏ i, u i ^ ((Additive.ofMul x).down i + (Additive.ofMul y).down i) : kˣ) : k) = _
        rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        simp only [_root_.zpow_add] }

omit [IsAlgClosed k] in
lemma diagChar_single (u : Fin r → kˣ) (x : DiagM.{u} r) :
    diagChar k u (AddMonoidAlgebra.single x (1 : k)) = ((∏ i, u i ^ x.down i : kˣ) : k) := by
  simp [diagChar]
  rfl

/-- A point of the diagonal torus with prescribed character. -/
lemma exists_torusPoint (w : ι → (Fin r → ℤ)) (u : Fin r → kˣ) :
    ∃ t : Matrix.GeneralLinearGroup ι k,
      KillsIdeal k (GLHopf k ι) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) ∧
      ∀ a b, (t : Matrix ι ι k) a b =
        if a = b then ((∏ i, u i ^ w a i : kˣ) : k) else 0 := by
  let ψ : GLHopf k ι →ₐ[k] k := (diagChar k u).comp (wtBialgHom.{u} k w).toAlgHom
  let t := GLHopf.pointsEquiv k k ι (WithConv.toConv ψ)
  have hψ : GLHopf.glPoint t = WithConv.toConv ψ := by simp [GLHopf.glPoint, t]
  refine ⟨t, ?_, fun a b => ?_⟩
  · rw [hψ]
    intro x hx
    change diagChar k u (wtBialgHom.{u} k w x) = 0
    rw [(mem_wtTorusIdeal k w x).1 hx, map_zero]
  · rw [pointsEquiv_apply_entry]
    change diagChar k u (wtBialgHom.{u} k w (glX k _ a b)) = _
    rw [wtBialgHom_glX']
    split_ifs
    · exact diagChar_single k u _
    · exact map_zero _

/-- A nonzero integer vector is nontrivial on some character of `ℤ^r`. -/
lemma exists_units_prod_ne_one (v : Fin r → ℤ) (hv : v ≠ 0) :
    ∃ u : Fin r → kˣ, (∏ i, u i ^ v i : kˣ) ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  set M := (v i).natAbs with hM
  have hM0 : M ≠ 0 := Int.natAbs_ne_zero.2 hi
  obtain ⟨x, hx⟩ : ∃ x : k, (Polynomial.X * (Polynomial.X ^ M - 1) : Polynomial k).eval x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (Polynomial.X * (Polynomial.X ^ M - 1) : Polynomial k) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
        (f := fun x : k => x) Function.injective_id h)
    have := congrArg (fun p : Polynomial k => p.coeff (M + 1)) h0
    simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one, hM0] at this
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_one] at hx
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hx
  have hxM : x ^ M - 1 ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨Function.update 1 i (Units.mk0 x hx0), ?_⟩
  rw [Finset.prod_eq_single i]
  · simp only [Function.update_self]
    intro h
    apply hxM
    have h2 : (Units.mk0 x hx0) ^ M = 1 := by
      rcases Int.natAbs_eq (v i) with h3 | h3
      · rw [h3] at h
        simpa [hM] using h
      · rw [h3] at h
        simp only [_root_.zpow_neg, zpow_natCast, inv_eq_one] at h
        simpa [hM] using h
    have := congrArg Units.val h2
    simp at this
    rw [this, sub_self]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

omit [IsAlgClosed k] [Fintype ι] in
lemma eq_diagonal_of_off (M : Matrix ι ι k) (hoff : ∀ a b, a ≠ b → M a b = 0) :
    M = Matrix.diagonal (fun a => M a a) := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · rw [hoff a b h, Matrix.diagonal_apply_ne _ h]

/-- **A point commuting with the torus is diagonal**, if the weights are pairwise distinct. -/
lemma diag_of_commute (w : ι → (Fin r → ℤ)) (hw : ∀ a b, a ≠ b → w a ≠ w b)
    (g : Matrix.GeneralLinearGroup ι k)
    (hc : ∀ t : Matrix.GeneralLinearGroup ι k,
      KillsIdeal k (GLHopf k ι) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) → t * g = g * t) :
    ∀ i j, i ≠ j → (g : Matrix ι ι k) i j = 0 := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ := exists_units_prod_ne_one k (w i - w j) (sub_ne_zero.2 (hw i j hij))
  obtain ⟨t, htk, hent⟩ := exists_torusPoint k w u
  have h1 := congrArg (fun m : Matrix.GeneralLinearGroup ι k => (m : Matrix ι ι k) i j) (hc t htk)
  simp only [Units.val_mul, Matrix.mul_apply] at h1
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j, hent, hent, ite_eq_left rfl, ite_eq_left rfl] at h1
  · have h2 : (((∏ i', u i' ^ w i i' : kˣ) : k) - ((∏ i', u i' ^ w j i' : kˣ) : k)) *
        (g : Matrix ι ι k) i j = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · apply hu
      have h4 : (∏ i', u i' ^ w i i' : kˣ) = ∏ i', u i' ^ w j i' :=
        Units.ext (sub_eq_zero.1 h3)
      have h5 : (∏ i', u i' ^ (w i - w j) i' : kˣ) =
          (∏ i', u i' ^ w i i') / ∏ i', u i' ^ w j i' := by
        simp only [Pi.sub_apply, _root_.zpow_sub, div_eq_mul_inv]
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [h5, h4, div_self']
    · exact hne h3
  · intro b _ hb
    rw [hent, ite_eq_right hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [hent, ite_eq_right hb.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Generic

section Specific

variable (k : Type u) [Field k] [IsAlgClosed k]

lemma orthWeightsD_injective (n : ℕ) : Function.Injective (orthWeightsD n) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [orthWeightsD_inl, orthWeightsD_inr] at h
  · by_contra hij
    have hij' : i ≠ j := fun e => hij (by rw [e])
    have := congrFun h i
    simp [ClassicalRoots.eps, hij'] at this
  · have := congrFun h i
    by_cases hij : i = j
    · subst hij
      simp [ClassicalRoots.eps] at this
    · simp [ClassicalRoots.eps, hij] at this
  · have := congrFun h i
    by_cases hij : i = j
    · subst hij
      simp [ClassicalRoots.eps] at this
    · simp [ClassicalRoots.eps, hij] at this
  · by_contra hij
    have hij' : i ≠ j := fun e => hij (by rw [e])
    have := congrFun h i
    simp [ClassicalRoots.eps, hij'] at this

lemma orthWeightsB_ne (n : ℕ) (a b : Option (Fin n ⊕ Fin n)) (hab : a ≠ b) :
    orthWeightsB n a ≠ orthWeightsB n b := by
  intro h
  apply hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso
    rcases b with j | j <;>
      simpa [ClassicalRoots.eps] using congrFun h j
  · exfalso
    rcases a with j | j <;>
      simpa [ClassicalRoots.eps] using congrFun h j
  · rw [orthWeightsD_injective n h]

lemma mem_oGroup_of_kills_D {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hg : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))
      (GLHopf.glPoint g)) :
    g ∈ oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k) := by
  refine mem_oGroup_of_kills_oIdeal k _
    (fun v => ∑ i, linForm k (Sum.inl i) v * linForm k (Sum.inr i) v -
      algebraMap k _ (qD (Fin n) k v)) (fun h v => ?_) g
    (killsIdeal_oIdeal_of_soIdeal k _ g hg)
  simp only [map_sub, map_sum, map_mul, ofConv_linForm, AlgHom.commutes, qD_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

lemma mem_oGroup_of_kills_B {n : ℕ} (g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k)
    (hg : KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n)))
      (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) (GLHopf.glPoint g)) :
    g ∈ oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) := by
  refine mem_oGroup_of_kills_oIdeal k _
    (fun v => linForm k none v ^ 2 +
      ∑ i, linForm k (some (Sum.inl i)) v * linForm k (some (Sum.inr i)) v -
      algebraMap k _ (qB (Fin n) k v)) (fun h v => ?_) g
    (killsIdeal_oIdeal_of_soIdeal k _ g hg)
  simp only [map_sub, map_add, map_pow, map_sum, map_mul, ofConv_linForm, AlgHom.commutes,
    qB_apply, Algebra.algebraMap_self, RingHom.id_apply]

omit [IsAlgClosed k] in
lemma diag_pair_D {l : Type} [Fintype l] [DecidableEq l]
    (g : Matrix.GeneralLinearGroup (l ⊕ l) k) (hg : g ∈ oGroup k (l ⊕ l) (qD l k))
    (hoff : ∀ a b, a ≠ b → (g : Matrix (l ⊕ l) (l ⊕ l) k) a b = 0) (i : l) :
    (g : Matrix (l ⊕ l) (l ⊕ l) k) (Sum.inl i) (Sum.inl i) *
      (g : Matrix (l ⊕ l) (l ⊕ l) k) (Sum.inr i) (Sum.inr i) = 1 := by
  have h := (mem_oGroup_iff (k := k) (qD l k) g).1 hg
    (Pi.single (Sum.inl i) 1 + Pi.single (Sum.inr i) 1)
  rw [mulVec_of_diag _ hoff, qD_apply, qD_apply] at h
  simpa [Pi.single_apply] using h

omit [IsAlgClosed k] in
lemma diag_none_B {l : Type} [Fintype l] [DecidableEq l]
    (g : Matrix.GeneralLinearGroup (Option (l ⊕ l)) k) (hg : g ∈ oGroup k (Option (l ⊕ l)) (qB l k))
    (hoff : ∀ a b, a ≠ b → (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) a b = 0) :
    (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) none none ^ 2 = 1 := by
  have h := (mem_oGroup_iff (k := k) (qB l k) g).1 hg (Pi.single none 1)
  rw [mulVec_of_diag _ hoff, qB_apply, qB_apply] at h
  simpa [Pi.single_apply] using h

omit [IsAlgClosed k] in
lemma diag_pair_B {l : Type} [Fintype l] [DecidableEq l]
    (g : Matrix.GeneralLinearGroup (Option (l ⊕ l)) k) (hg : g ∈ oGroup k (Option (l ⊕ l)) (qB l k))
    (hoff : ∀ a b, a ≠ b → (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) a b = 0) (i : l) :
    (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inl i)) (some (Sum.inl i)) *
      (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inr i)) (some (Sum.inr i)) = 1 := by
  have h := (mem_oGroup_iff (k := k) (qB l k) g).1 hg
    (Pi.single (some (Sum.inl i)) 1 + Pi.single (some (Sum.inr i)) 1)
  rw [mulVec_of_diag _ hoff, qB_apply, qB_apply] at h
  simpa [Pi.single_apply] using h

omit [IsAlgClosed k] in
lemma prod_eps {n : ℕ} (u : Fin n → kˣ) (i : Fin n) :
    (∏ j, u j ^ ClassicalRoots.eps i j : kˣ) = u i := by
  rw [Finset.prod_eq_single i]
  · simp [ClassicalRoots.eps]
  · intro j _ hj
    simp [ClassicalRoots.eps, hj]
  · simp

omit [IsAlgClosed k] in
lemma prod_orthD {n : ℕ} (u : Fin n → kˣ) (a : Fin n ⊕ Fin n) :
    (∏ j, u j ^ orthWeightsD n a j : kˣ) = Sum.elim u (fun i => (u i)⁻¹) a := by
  rcases a with i | i
  · simpa using prod_eps k u i
  · simp only [orthWeightsD_inr, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib,
      Sum.elim_inr]
    rw [prod_eps k]

/-- The diagonal points of `SO_{2n}` lie in the torus. -/
theorem hfin_D (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k,
      KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))
        (GLHopf.glPoint g) →
      (∀ i j, i ≠ j → (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) i j = 0) →
      ∃ t : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k,
        KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (wtTorusIdeal.{u} k (orthWeightsD n))
          (GLHopf.glPoint t) ∧ (t⁻¹ * g) ^ m = 1 := by
  refine ⟨1, one_pos, fun g hg hoff => ?_⟩
  have hgO := mem_oGroup_of_kills_D k g hg
  have hpair := diag_pair_D k g hgO hoff
  let u : Fin n → kˣ := fun i => Units.mk0 _ (left_ne_zero_of_mul_eq_one (hpair i))
  obtain ⟨t, htk, hent⟩ := exists_torusPoint k (orthWeightsD n) u
  have htg : t = g := by
    apply Units.ext
    ext a b
    rw [hent]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, prod_orthD k]
      rcases a with i | i
      · rfl
      · simp only [Sum.elim_inr, Units.val_inv_eq_inv_val]
        exact (eq_inv_of_mul_eq_one_right (hpair i)).symm
    · rw [ite_eq_right hab, hoff a b hab]
  exact ⟨t, htk, by rw [htg]; simp⟩

/-- The diagonal matrix `diag(c, 1, …, 1)` (`c = g_{00}`), as an element of `GL`, for `c² = 1`. -/
def flipNone {α : Type} [Fintype α] [DecidableEq α] (c : k) (hc : c * c = 1) :
    Matrix.GeneralLinearGroup (Option α) k where
  val := Matrix.diagonal fun a => if a = none then c else 1
  inv := Matrix.diagonal fun a => if a = none then c else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a
    split_ifs <;> simp [hc]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a
    split_ifs <;> simp [hc]

/-- **The `c² = 1` argument.** A diagonal point of `SO_{2n+1}` is `t · f` with `t ∈ T(k)` and
`f² = 1`, in every characteristic. -/
theorem hfin_B (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k,
      KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n)))
        (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)) (GLHopf.glPoint g) →
      (∀ i j, i ≠ j → (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) i j = 0) →
      ∃ t : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k,
        KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n)))
          (wtTorusIdeal.{u} k (orthWeightsB n)) (GLHopf.glPoint t) ∧ (t⁻¹ * g) ^ m = 1 := by
  refine ⟨2, two_pos, fun g hg hoff => ?_⟩
  have hgO := mem_oGroup_of_kills_B k g hg
  have hpair := diag_pair_B k g hgO hoff
  have hnone := diag_none_B k g hgO hoff
  let u : Fin n → kˣ := fun i => Units.mk0 _ (left_ne_zero_of_mul_eq_one (hpair i))
  obtain ⟨t, htk, hent⟩ := exists_torusPoint k (orthWeightsB n) u
  have hc : (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) none none * (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) none none = 1 := by
    rw [← sq]; exact hnone
  let f := flipNone (α := Fin n ⊕ Fin n) k ((g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) none none) hc
  have htd : ∀ b : Fin n ⊕ Fin n, (t : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) (some b) (some b) =
      (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) (some b) (some b) := by
    intro b
    rw [hent, ite_eq_left rfl]
    change ((∏ j, u j ^ orthWeightsD n b j : kˣ) : k) = _
    rw [prod_orthD k]
    rcases b with i | i
    · rfl
    · simp only [Sum.elim_inr, Units.val_inv_eq_inv_val]
      exact (eq_inv_of_mul_eq_one_right (hpair i)).symm
  have htn : (t : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) none none = 1 := by
    rw [hent, ite_eq_left rfl]
    change ((∏ j, u j ^ (0 : Fin n → ℤ) j : kˣ) : k) = 1
    simp
  have hgtf : g = t * f := by
    apply Units.ext
    rw [Units.val_mul, eq_diagonal_of_off k (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) hoff,
      eq_diagonal_of_off k (t : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) (fun a b hab => by rw [hent, ite_eq_right hab])]
    change _ = _ * Matrix.diagonal fun a => if a = none then _ else 1
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext a
    rcases a with _ | b
    · simp [htn]
    · simp [htd]
  refine ⟨t, htk, ?_⟩
  have : t⁻¹ * g = f := by rw [hgtf, inv_mul_cancel_left]
  rw [this, sq]
  apply Units.ext
  change Matrix.diagonal _ * Matrix.diagonal _ = (1 : Matrix _ _ k)
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a
  split_ifs <;> simp [hc]

theorem hcent_D (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (hc : ∀ t : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k,
      KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (wtTorusIdeal.{u} k (orthWeightsD n))
        (GLHopf.glPoint t) → t * g = g * t) :
    ∀ i j, i ≠ j → (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k) i j = 0 :=
  diag_of_commute k _ (fun _ _ hab h => hab (orthWeightsD_injective n h)) g hc

theorem hcent_B (n : ℕ) (g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k)
    (hc : ∀ t : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k,
      KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n))) (wtTorusIdeal.{u} k (orthWeightsB n))
        (GLHopf.glPoint t) → t * g = g * t) :
    ∀ i j, i ≠ j → (g : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k) i j = 0 :=
  diag_of_commute k _ (orthWeightsB_ne n) g hc

/-- **The diagonal torus of `SO_{2n}` is a maximal torus** (any characteristic). -/
theorem isMaxTorusIdeal_torusIdealD (n : ℕ) :
    IsMaxTorusIdeal k (GLHopf k (Fin n ⊕ Fin n) ⧸ soD k n) (torusIdealD k n) :=
  isMaxTorusIdeal_map_wtTorusIdeal (closure_orthWeightsD n) _ (soIdeal_qD_le_wtTorusIdeal k n)
    (fun g _ hc => hcent_D k n g hc) (hfin_D k n)

/-- **The diagonal torus of `SO_{2n+1}` is a maximal torus** (any characteristic, including 2). -/
theorem isMaxTorusIdeal_torusIdealB (n : ℕ) :
    IsMaxTorusIdeal k (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB k n) (torusIdealB k n) :=
  isMaxTorusIdeal_map_wtTorusIdeal (closure_orthWeightsB n) _ (soIdeal_qB_le_wtTorusIdeal k n)
    (fun g _ hc => hcent_B k n g hc) (hfin_B k n)

end Specific

end AlgebraicGeometry.GroupScheme.Orth
