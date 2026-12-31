/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Orthogonal
import AlgGroups.Structure.MatrixGroup.RootSpaces

/-!
# The roots of `SO_{2n}` and `SO_{2n+1}`, in every characteristic

For `G = SO(V, q) = O(V, q)°` with `q = q_D` (on `k^{2n}`) or `q = q_B` (on `k^{1+2n}`) and the diagonal
torus `T` of weights `orthWeightsD`, `orthWeightsB`, we compute `rootSet`.

* **Upper bound** (`inLieOf_swap_qD`, `inLieOf_swap_qB`): the differentiation of `q(g e_c) = q(e_c)`
  gives `b_q(X e_c, e_c) = 0`, i.e. `X_{c', c} = 0` for every `X ∈ Lie G`. This removes the weights
  `±2 ε_i` and works in every characteristic (for `q_B`, the term `2 x_0 y_0` plays no role).
* **Lower bound**: the tangent vector of each root curve of `Orthogonal.lean` lies in `Lie SO`
  (curves lie in the identity component), and has an entry of weight `α` equal to `1`.
* `rootSet_qD_iff`, `rootSet_qB_iff`: `α ∈ rootSet ↔ ψ α ∈ Φ_D` (resp. `Φ_B`) for `ψ = wtPsi`;
  `image_rootSet_qD`, `image_rootSet_qB`: the form `φ '' rootSet = PhiD n` (resp. `PhiB n`) used
  by `isOfDynkinType_D_of_rootSet`, `isOfDynkinType_B_of_rootSet`.
-/

universe u

open Matrix QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms ClassicalRoots

namespace AlgebraicGeometry.GroupScheme.Orth

section Upper

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type u} [Field k] [IsAlgClosed k]

/-- `Lie SO(V, q) ≤ Lie O(V, q)`: a matrix killing `soIdeal` kills `oIdeal`. -/
lemma inLieOf_oIdeal_of_soIdeal {q : QuadraticForm k (n → k)} {M : Matrix n n k}
    (h : InLieOf (soIdeal k n q) M) : InLieOf (oIdeal k n q) M :=
  fun _ hf => h _ (matrixGroupIdeal_le_matrixIdentityIdeal k n (oGroup k n q) hf)

/-- The tangent vector of a curve in `O(V, q)` through `1` lies in `Lie SO(V, q)`. -/
lemma inLieOf_soIdeal_polyCurve {q : QuadraticForm k (n → k)} (A B : Matrix n n k)
    (h : IsCurveIn (oGroup k n q) (polyCurve A B)) : InLieOf (soIdeal k n q) A := by
  have := inLieOf_curve_identity h
  rwa [polyCurve_deriv] at this

omit [IsAlgClosed k] in
/-- The Lie upper bound in matrix form. -/
lemma lieUpper {S : Subgroup (Matrix.GeneralLinearGroup n k)} (P : MvPolynomial (n × n) k)
    (hP : ∀ g ∈ S, MvPolynomial.eval (fun q : n × n => (g : Matrix n n k) q.1 q.2) P = 0)
    {M : Matrix n n k} (hM : InLieOf (matrixGroupIdeal k n S) M) :
    ∑ q : n × n, MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2)
      (MvPolynomial.pderiv q P) * M q.1 q.2 = 0 := by
  have := lie_upper_bound S P hP (PointDerivation.glOfMatrix M) hM
  rwa [PointDerivation.glToMatrix_glOfMatrix] at this

omit [IsAlgClosed k] in
/-- The derivative sum of a product of two coordinates. -/
lemma derivSum_mul_X (M : Matrix n n k) (a b : n × n) :
    ∑ q : n × n, MvPolynomial.eval (fun r : n × n => (1 : Matrix n n k) r.1 r.2)
      (MvPolynomial.pderiv q (MvPolynomial.X a * MvPolynomial.X b)) * M q.1 q.2 =
      (1 : Matrix n n k) a.1 a.2 * M b.1 b.2 + (1 : Matrix n n k) b.1 b.2 * M a.1 a.2 := by
  simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
    MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  simp [Finset.sum_ite_eq]

end Upper

section UpperD

variable {l : Type} [Fintype l] [DecidableEq l] {k : Type u} [Field k] [IsAlgClosed k]

/-- The column polynomial `q_D(g e_c)`. -/
noncomputable def colPolyD (c : l ⊕ l) : MvPolynomial ((l ⊕ l) × (l ⊕ l)) k :=
  ∑ i, MvPolynomial.X (Sum.inl i, c) * MvPolynomial.X (Sum.inr i, c)

omit [IsAlgClosed k] in
lemma inLieOf_swap_qD {M : Matrix (l ⊕ l) (l ⊕ l) k}
    (hM : InLieOf (oIdeal k (l ⊕ l) (qD l k)) M) (c : l ⊕ l) : M c.swap c = 0 := by
  have h := lieUpper (S := oGroup k (l ⊕ l) (qD l k)) (colPolyD c) (fun g hg => by
    have := (mem_oGroup_iff _ g).1 hg (Pi.single c 1)
    rw [qD_single] at this
    simpa [colPolyD, qD_apply, Matrix.mulVec_single_one] using this) hM
  have h2 : ∑ q : (l ⊕ l) × (l ⊕ l), MvPolynomial.eval
      (fun r : (l ⊕ l) × (l ⊕ l) => (1 : Matrix (l ⊕ l) (l ⊕ l) k) r.1 r.2)
      (MvPolynomial.pderiv q (colPolyD (k := k) c)) * M q.1 q.2 =
      ∑ i, ((1 : Matrix (l ⊕ l) (l ⊕ l) k) (Sum.inl i) c * M (Sum.inr i) c +
        (1 : Matrix (l ⊕ l) (l ⊕ l) k) (Sum.inr i) c * M (Sum.inl i) c) := by
    simp only [colPolyD, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => derivSum_mul_X M _ _
  rw [h2] at h
  rcases c with j | j
  · simpa [Matrix.one_apply, Finset.sum_add_distrib] using h
  · simpa [Matrix.one_apply, Finset.sum_add_distrib] using h

end UpperD

section UpperB

variable {l : Type} [Fintype l] [DecidableEq l] {k : Type u} [Field k] [IsAlgClosed k]

/-- The column polynomial `q_B(g e_{c})`, for a column `some c`. -/
noncomputable def colPolyB (c : l ⊕ l) : MvPolynomial (Option (l ⊕ l) × Option (l ⊕ l)) k :=
  MvPolynomial.X (none, some c) * MvPolynomial.X (none, some c) +
    ∑ i, MvPolynomial.X (some (Sum.inl i), some c) * MvPolynomial.X (some (Sum.inr i), some c)

omit [IsAlgClosed k] in
/-- **Upper bound for `B_n`** (all characteristics): `X_{c', c} = 0` on `Lie O(q_B)`. -/
lemma inLieOf_swap_qB {M : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k}
    (hM : InLieOf (oIdeal k (Option (l ⊕ l)) (qB l k)) M) (c : l ⊕ l) :
    M (some c.swap) (some c) = 0 := by
  have h := lieUpper (S := oGroup k (Option (l ⊕ l)) (qB l k)) (colPolyB c) (fun g hg => by
    have := (mem_oGroup_iff _ g).1 hg (Pi.single (some c) 1)
    have h0 : qB l k (Pi.single (some c) (1 : k)) = 0 := by
      rw [qB_apply_eq_qD]
      have e : (fun a => (Pi.single (some c) (1 : k) : Option (l ⊕ l) → k) (some a)) =
          Pi.single c 1 := by
        funext a; simp [Pi.single_apply]
      rw [e, qD_single]; simp
    rw [h0] at this
    simpa [colPolyB, qB_apply, Matrix.mulVec_single_one, pow_two] using this) hM
  have h2 : ∑ q : Option (l ⊕ l) × Option (l ⊕ l), MvPolynomial.eval
      (fun r : Option (l ⊕ l) × Option (l ⊕ l) => (1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) r.1 r.2)
      (MvPolynomial.pderiv q (colPolyB (k := k) c)) * M q.1 q.2 =
      ((1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) none (some c) * M none (some c) +
        (1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) none (some c) * M none (some c)) +
      ∑ i, ((1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inl i)) (some c) *
          M (some (Sum.inr i)) (some c) +
        (1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inr i)) (some c) *
          M (some (Sum.inl i)) (some c)) := by
    have e1 := derivSum_mul_X M (none, some c) (none, some c)
    have e2 : ∑ q : Option (l ⊕ l) × Option (l ⊕ l), MvPolynomial.eval
        (fun r : Option (l ⊕ l) × Option (l ⊕ l) =>
          (1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) r.1 r.2)
        (MvPolynomial.pderiv q (∑ i, MvPolynomial.X (some (Sum.inl i), some c) *
          MvPolynomial.X (some (Sum.inr i), some c) :
            MvPolynomial (Option (l ⊕ l) × Option (l ⊕ l)) k)) * M q.1 q.2 =
        ∑ i, ((1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inl i)) (some c) *
          M (some (Sum.inr i)) (some c) +
        (1 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) (some (Sum.inr i)) (some c) *
          M (some (Sum.inl i)) (some c)) := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => derivSum_mul_X M _ _
    simp only [colPolyB, map_add, add_mul, Finset.sum_add_distrib]
    rw [e1, e2, Finset.sum_add_distrib]
  rw [h2] at h
  rcases c with j | j
  · simpa [Matrix.one_apply, Finset.sum_add_distrib] using h
  · simpa [Matrix.one_apply, Finset.sum_add_distrib] using h

end UpperB

section Combinatorics

variable {n : ℕ}

lemma isSign_one : IsSign (1 : ℤ) := Or.inl rfl
lemma isSign_neg_one : IsSign (-1 : ℤ) := Or.inr rfl

lemma ne_zero_of_mem_PhiD {v : Fin n → ℤ} (h : v ∈ PhiD n) : v ≠ 0 := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := mem_PhiD.1 h
  intro h0
  have := congrFun h0 i
  rcases hs with rfl | rfl <;> simp [eps, hij.symm] at this

/-- The weights of the natural even-dimensional orthogonal representation are distinct. -/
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

/-- Differences of weights `w_a - w_b` with `a ≠ b`, `a ≠ b'` are long roots. -/
lemma orthWeightsD_sub_mem_PhiD {a b : Fin n ⊕ Fin n}
    (hne : orthWeightsD n a ≠ orthWeightsD n b) (hs : a ≠ b.swap) :
    orthWeightsD n a - orthWeightsD n b ∈ PhiD n := by
  rw [mem_PhiD]
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := fun h => hne (by rw [h])
    exact ⟨i, j, hij, 1, -1, isSign_one, isSign_neg_one, by simp [sub_eq_add_neg]⟩
  · have hij : i ≠ j := fun h => hs (by rw [h]; rfl)
    exact ⟨i, j, hij, 1, 1, isSign_one, isSign_one, by simp [sub_eq_add_neg]⟩
  · have hij : i ≠ j := fun h => hs (by rw [h]; rfl)
    exact ⟨i, j, hij, -1, -1, isSign_neg_one, isSign_neg_one, by simp [sub_eq_add_neg]⟩
  · have hij : i ≠ j := fun h => hne (by rw [h])
    exact ⟨i, j, hij, -1, 1, isSign_neg_one, isSign_one, by simp [sub_eq_add_neg]⟩

lemma isShort_orthWeightsD (c : Fin n ⊕ Fin n) : IsShort (orthWeightsD n c) := by
  rcases c with i | i
  · exact ⟨i, 1, isSign_one, by simp⟩
  · exact ⟨i, -1, isSign_neg_one, by simp⟩

lemma isShort_neg_orthWeightsD (c : Fin n ⊕ Fin n) : IsShort (-orthWeightsD n c) := by
  rw [← orthWeightsD_swap]; exact isShort_orthWeightsD _

lemma signIdx_ne_swap {s t : ℤ} {i j : Fin n} (h : i ≠ j) : signIdx s i ≠ (signIdx t j).swap := by
  unfold signIdx
  split_ifs <;> simp [h]

/-- Every long root is `w_a - w_b` with `a ≠ b` and `a ≠ b'`. -/
lemma exists_long' {α : Fin n → ℤ} (hα : α ∈ PhiD n) :
    ∃ a b : Fin n ⊕ Fin n, a ≠ b ∧ a ≠ b.swap ∧ orthWeightsD n a - orthWeightsD n b = α := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := mem_PhiD.1 hα
  have ht' : IsSign (-t) := by rcases ht with rfl | rfl <;> simp [IsSign]
  refine ⟨signIdx s i, signIdx (-t) j, signIdx_ne _ _ hij, signIdx_ne_swap hij, ?_⟩
  rw [orthWeightsD_signIdx hs, orthWeightsD_signIdx ht']
  simp

end Combinatorics

section MainD

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

/-- The ideal of `SO_{2n}` in `GLHopf`. -/
noncomputable abbrev soD : Ideal (GLHopf k (Fin n ⊕ Fin n)) :=
  soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)

/-- The image of the diagonal torus in `k[SO_{2n}]`. -/
noncomputable abbrev torusIdealD : Ideal (GLHopf k (Fin n ⊕ Fin n) ⧸ soD k n) :=
  (wtTorusIdeal.{u} k (orthWeightsD n)).map (Ideal.Quotient.mk (soD k n))

/-- `X(T) ≃ ℤ^n` for `SO_{2n}`, with `χ_{inl i} ↦ ε_i`. -/
noncomputable def charEquivD : CharLattice k (torusIdealD k n) ≃+ (Fin n → ℤ) :=
  (wtPsi (closure_orthWeightsD n) (soD k n) (soIdeal_qD_le_wtTorusIdeal k n)).trans
    AddEquiv.ulift

variable {k n}

lemma charEquivD_eq_zero_iff (α : CharLattice k (torusIdealD k n)) :
    charEquivD k n α = 0 ↔ α = 0 := map_eq_zero_iff _ (charEquivD k n).injective

/-- **Roots of `SO_{2n}`, every characteristic.** -/
theorem rootSet_qD_iff (α : CharLattice k (torusIdealD k n)) :
    α ∈ rootSet (torusIdealD k n) (isTorusIdeal_map_orthTorusD k n).isTorus ↔
      charEquivD k n α ∈ PhiD n := by
  have hw := closure_orthWeightsD n
  have hJ := soIdeal_qD_le_wtTorusIdeal k n
  have e0 : ∀ α, charEquivD k n α = (wtPsi hw (soD k n) hJ α).down := fun _ => rfl
  rw [mem_rootSet_wt_iff_psi hw (soD k n) hJ α]
  constructor
  · rintro ⟨h0, M, hM, i, j, hij, hne⟩
    have hsw : i ≠ j.swap := fun h => by
      subst h; exact hne (inLieOf_swap_qD (inLieOf_oIdeal_of_soIdeal hM) j)
    have e : charEquivD k n α = orthWeightsD n i - orthWeightsD n j := by
      rw [e0]; exact congrArg ULift.down hij
    have hne' : orthWeightsD n i ≠ orthWeightsD n j := fun h => h0 (by
      apply ULift.ext
      show (wtPsi hw (soD k n) hJ α).down = 0
      rw [← e0, e, h, sub_self])
    rw [e]; exact orthWeightsD_sub_mem_PhiD hne' hsw
  · intro h
    have h0 : charEquivD k n α ≠ 0 := ne_zero_of_mem_PhiD h
    obtain ⟨a, b, hab, hab', hwt⟩ := exists_long' h
    have hn : ¬ (b.swap = a ∧ a.swap = b) := fun h => hab' h.1.symm
    refine ⟨fun h' => h0 (by rw [e0, h']; rfl), rootD a b,
      inLieOf_soIdeal_polyCurve _ _ (isCurveIn_oGroup_rootD hab), a, b, ?_, ?_⟩
    · apply ULift.ext
      show (wtPsi hw (soD k n) hJ α).down = _ - _
      rw [← e0, ← hwt]; rfl
    · simp [rootD, hn]

theorem image_rootSet_qD :
    charEquivD k n '' rootSet (torusIdealD k n) (isTorusIdeal_map_orthTorusD k n).isTorus =
      (PhiD n : Set (Fin n → ℤ)) := by
  ext β
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact (rootSet_qD_iff α).1 hα
  · intro hβ
    refine ⟨(charEquivD k n).symm β, (rootSet_qD_iff _).2 ?_, by simp⟩
    rw [AddEquiv.apply_symm_apply]; exact Finset.mem_coe.1 hβ

end MainD

section MainB

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

/-- The ideal of `SO_{2n+1}` in `GLHopf`. -/
noncomputable abbrev soB : Ideal (GLHopf k (Option (Fin n ⊕ Fin n))) :=
  soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)

/-- The image of the diagonal torus in `k[SO_{2n+1}]`. -/
noncomputable abbrev torusIdealB : Ideal (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB k n) :=
  (wtTorusIdeal.{u} k (orthWeightsB n)).map (Ideal.Quotient.mk (soB k n))

/-- `X(T) ≃ ℤ^n` for `SO_{2n+1}`, with `χ_{some (inl i)} ↦ ε_i`, `χ_none ↦ 0`. -/
noncomputable def charEquivB : CharLattice k (torusIdealB k n) ≃+ (Fin n → ℤ) :=
  (wtPsi (closure_orthWeightsB n) (soB k n) (soIdeal_qB_le_wtTorusIdeal k n)).trans
    AddEquiv.ulift

variable {k n}

/-- **Roots of `SO_{2n+1}`, every characteristic** (including the short roots when `p = 2`). -/
theorem rootSet_qB_iff (α : CharLattice k (torusIdealB k n)) :
    α ∈ rootSet (torusIdealB k n) (isTorusIdeal_map_orthTorusB k n).isTorus ↔
      charEquivB k n α ∈ PhiB n := by
  have hw := closure_orthWeightsB n
  have hJ := soIdeal_qB_le_wtTorusIdeal k n
  have e0 : ∀ α, charEquivB k n α = (wtPsi hw (soB k n) hJ α).down := fun _ => rfl
  rw [mem_rootSet_wt_iff_psi hw (soB k n) hJ α]
  constructor
  · rintro ⟨h0, M, hM, i, j, hij, hne⟩
    have e : charEquivB k n α = orthWeightsB n i - orthWeightsB n j := by
      rw [e0]; exact congrArg ULift.down hij
    have hz : charEquivB k n α ≠ 0 := fun h => h0 (by
      apply ULift.ext
      show (wtPsi hw (soB k n) hJ α).down = 0
      rw [← e0]; exact h)
    rcases i with _ | a <;> rcases j with _ | b
    · exact absurd (by rw [e]; simp) hz
    · rw [e]; simp only [orthWeightsB_none, orthWeightsB_some, zero_sub]
      exact mem_PhiB.2 (Or.inr (isShort_neg_orthWeightsD b))
    · rw [e]; simp only [orthWeightsB_none, orthWeightsB_some, sub_zero]
      exact mem_PhiB.2 (Or.inr (isShort_orthWeightsD a))
    · have hsw : a ≠ b.swap := fun h => by
        subst h; exact hne (inLieOf_swap_qB (inLieOf_oIdeal_of_soIdeal hM) b)
      have hne' : orthWeightsD n a ≠ orthWeightsD n b := fun h => hz (by
        rw [e]; simp [orthWeightsB, h])
      rw [e]
      exact mem_PhiB.2 (Or.inl (mem_PhiD.1 (orthWeightsD_sub_mem_PhiD hne' hsw)))
  · intro h
    have h0 : charEquivB k n α ≠ 0 := by
      rcases mem_PhiB.1 h with hl | ⟨i, s, hs, hv⟩
      · exact ne_zero_of_mem_PhiD (mem_PhiD.2 hl)
      · rw [hv]; intro h'
        have := congrFun h' i
        rcases hs with rfl | rfl <;> simp [eps] at this
    refine ⟨fun h' => h0 (by rw [e0, h']; rfl), ?_⟩
    rcases mem_PhiB.1 h with hl | ⟨i, s, hs, hv⟩
    · obtain ⟨a, b, hab, hab', hwt⟩ := exists_long' (mem_PhiD.2 hl)
      have hn : ¬ (b.swap = a ∧ a.swap = b) := fun h => hab' h.1.symm
      refine ⟨rootBl a b, inLieOf_soIdeal_polyCurve _ _ (isCurveIn_oGroup_rootBl hab),
        some a, some b, ?_, ?_⟩
      · apply ULift.ext
        show (wtPsi hw (soB k n) hJ α).down = _ - _
        rw [← e0, ← hwt]; simp [wtVec, orthWeightsB]
      · simp [rootBl, hn]
    · have hc : orthWeightsD n (signIdx s i) = charEquivB k n α := by
        rw [orthWeightsD_signIdx hs, hv]
      refine ⟨rootBsN (signIdx s i),
        inLieOf_soIdeal_polyCurve _ _ (isCurveIn_oGroup_rootBs (signIdx s i)),
        none, some (signIdx s i).swap, ?_, ?_⟩
      · apply ULift.ext
        show (wtPsi hw (soB k n) hJ α).down = _ - _
        rw [← e0, ← hc]; simp [wtVec, orthWeightsB, orthWeightsD_swap]
      · simp [rootBsN]

theorem image_rootSet_qB :
    charEquivB k n '' rootSet (torusIdealB k n) (isTorusIdeal_map_orthTorusB k n).isTorus =
      (PhiB n : Set (Fin n → ℤ)) := by
  ext β
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact (rootSet_qB_iff α).1 hα
  · intro hβ
    refine ⟨(charEquivB k n).symm β, (rootSet_qB_iff _).2 ?_, by simp⟩
    rw [AddEquiv.apply_symm_apply]; exact Finset.mem_coe.1 hβ

end MainB

end AlgebraicGeometry.GroupScheme.Orth
