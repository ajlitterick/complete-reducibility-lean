import AlgGroups.Foundations.ClassicalForms
import AlgGroups.Foundations.MatrixGroup.Curves
import AlgGroups.Structure.MatrixGroup.WeightTorus
import AlgGroups.RootData.ClassicalRoots
import AlgGroups.Foundations.IdentityComponent
import AlgGroups.Structure.Classical.Symplectic
/-!
# `SO_{2n}` and `SO_{2n+1}`: torus and root curves

For `q_D` on `k^{Fin n ⊕ Fin n}` and `q_B` on `k^{Option (Fin n ⊕ Fin n)}` (any characteristic,
including `q_B` in characteristic 2), with `SO = soIdeal q` the identity component of the reduced
group `O(q)`:

* `orthWeightsD n`, `orthWeightsB n` (weight `0` on `e_0`); `soIdeal_qD_le_wtTorusIdeal`,
  `soIdeal_qB_le_wtTorusIdeal`: the diagonal torus lies in `SO`; `isTorusIdeal_map_orthTorus{D,B}`.
* `polyCurve A B = 1 + X A + X² B`. Long root curves `1 + t (E_{ab} - E_{b'a'})`
  (`isCurveIn_oGroup_rootD`, `isCurveIn_oGroup_rootBl`) and the short root curves of `B_n`
  `1 + t (E_{0,c'} - 2 E_{c,0}) - t² E_{c,c'}` (`isCurveIn_oGroup_rootBs`) lie in `O(q)`; hence
  (`curveMap_eq_zero_of_mem_soIdeal`) their points lie in `SO`, and their tangents in `Lie O(q)`
  (`glOfMatrix_polyCurve_eq_zero`). `exists_rootD_curve`, `exists_rootB_curve`: one curve for every
  root of `Φ(D_n)`, `Φ(B_n)`, with the weight of an entry of the tangent matrix equal to the root.
-/

universe u

open Matrix Polynomial QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms

namespace AlgebraicGeometry.GroupScheme.Orth

section D
variable {l : Type} [Fintype l] [DecidableEq l] {k : Type*} [Field k]

lemma polar_qD_single (v : (l ⊕ l) → k) (a : l ⊕ l) (c : k) :
    polar (qD l k) v (Pi.single a c) = c * v a.swap := by
  rw [polar_qD]
  rcases a with i | i <;> simp [Pi.single_apply, mul_comm]

lemma qD_single (a : l ⊕ l) (c : k) : qD l k (Pi.single a c) = 0 := by
  rw [qD_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases a with i | i <;> simp [Pi.single_apply]

lemma qD_add_single (v : (l ⊕ l) → k) (a : l ⊕ l) (c : k) :
    qD l k (v + Pi.single a c) = qD l k v + c * v a.swap := by
  have h : polar (qD l k) v (Pi.single a c) = qD l k (v + Pi.single a c) - qD l k v -
      qD l k (Pi.single a c) := rfl
  rw [polar_qD_single, qD_single] at h
  linear_combination -h

/-- Unipotent-type element `1 + A + B` of `GL`, with inverse `1 - A + B`, when `A² = 2B`,
`AB = BA = B² = 0`. -/
def gl2 {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n k) (h1 : A * A = (2 : k) • B)
    (h2 : A * B = 0) (h3 : B * A = 0) (h4 : B * B = 0) : Matrix.GeneralLinearGroup n k where
  val := 1 + A + B
  inv := 1 - A + B
  val_inv := by
    have : (1 + A + B) * (1 - A + B) = 1 - A * A + 2 • B + A * B - B * A + B * B := by
      noncomm_ring
    rw [this, h1, h2, h3, h4]; simp [two_smul]
  inv_val := by
    have : (1 - A + B) * (1 + A + B) = 1 - A * A + 2 • B - A * B + B * A + B * B := by
      noncomm_ring
    rw [this, h1, h2, h3, h4]; simp [two_smul]

/-- The long root matrix `E_{ab} - E_{b'a'}` of `D_n`. -/
def rootD (a b : l ⊕ l) : Matrix (l ⊕ l) (l ⊕ l) k :=
  Matrix.single a b 1 - Matrix.single b.swap a.swap 1

lemma rootD_mul_self {a b : l ⊕ l} (h : a ≠ b) : rootD a b * rootD a b = (0 : Matrix _ _ k) := by
  have hb : b ≠ b.swap := by rcases b with i | i <;> simp
  have ha : a.swap ≠ a := by rcases a with i | i <;> simp
  have hab : b.swap ≠ a.swap := fun e => h (Sum.swap_injective e).symm
  simp [rootD, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, h, h.symm, hb, hb.symm, ha,
    ha.symm, hab, hab.symm]


lemma rootD_mulVec (a b : l ⊕ l) (v : (l ⊕ l) → k) :
    (rootD a b).mulVec v = Pi.single a (v b) - Pi.single b.swap (v a.swap) := by
  funext r
  simp [rootD, Matrix.sub_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]

lemma mulVec_rootD_curve (a b : l ⊕ l) (t : k) (v : (l ⊕ l) → k) :
    (1 + t • rootD a b + t ^ 2 • (0 : Matrix (l ⊕ l) (l ⊕ l) k)).mulVec v =
      v + Pi.single a (t * v b) + Pi.single b.swap (-(t * v a.swap)) := by
  rw [smul_zero, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rootD_mulVec]
  funext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

lemma qD_rootD_curve {a b : l ⊕ l} (hab : a ≠ b) (t : k) (v : (l ⊕ l) → k) :
    qD l k (v + Pi.single a (t * v b) + Pi.single b.swap (-(t * v a.swap))) = qD l k v := by
  rw [qD_add_single, qD_add_single]
  simp [Pi.single_apply, hab.symm]
  ring

end D

section Curves
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

lemma mem_oGroup_iff (q : QuadraticForm k (n → k)) (g : Matrix.GeneralLinearGroup n k) :
    g ∈ oGroup k n q ↔ ∀ v, q (g.1.mulVec v) = q v :=
  ⟨fun h v => h (fun _ => v), fun h vs => h (vs 0)⟩

/-- The polynomial curve `1 + X A + X² B`. -/
noncomputable def polyCurve (A B : Matrix n n k) : Matrix n n k[X] :=
  Matrix.of fun i j => C ((1 : Matrix n n k) i j) + C (A i j) * X + C (B i j) * X ^ 2

lemma polyCurve_map (A B : Matrix n n k) (t : k) :
    (polyCurve A B).map (Polynomial.eval t) = 1 + t • A + t ^ 2 • B := by
  ext i j
  simp [polyCurve]
  ring

lemma isCurveIn_polyCurve {S : Subgroup (Matrix.GeneralLinearGroup n k)} (A B : Matrix n n k)
    (h : ∀ t : k, ∃ g ∈ S, (g : Matrix n n k) = 1 + t • A + t ^ 2 • B) :
    IsCurveIn S (polyCurve A B) where
  at_zero := by rw [polyCurve_map]; simp
  mem t := by rw [polyCurve_map]; exact h t

end Curves

section D2
variable {l : Type} [Fintype l] [DecidableEq l] {k : Type*} [Field k]

/-- **Long root curves of `D_n`**: `t ↦ 1 + t (E_{ab} - E_{b'a'})` lies in `O(q_D)`. -/
theorem isCurveIn_oGroup_rootD {a b : l ⊕ l} (hab : a ≠ b) :
    IsCurveIn (oGroup k (l ⊕ l) (qD l k)) (polyCurve (rootD a b) (0 : Matrix (l ⊕ l) (l ⊕ l) k)) := by
  refine isCurveIn_polyCurve _ _ fun t => ?_
  have h1 : (t • rootD a b) * (t • rootD a b) = (2 : k) • (0 : Matrix (l ⊕ l) (l ⊕ l) k) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootD_mul_self hab]; simp
  refine ⟨gl2 (t • rootD a b) 0 h1 (by simp) (by simp) (by simp), ?_, ?_⟩
  · rw [mem_oGroup_iff]
    intro v
    have hv : (gl2 (t • rootD a b) 0 h1 (by simp) (by simp) (by simp)).1 =
        1 + t • rootD a b + t ^ 2 • (0 : Matrix (l ⊕ l) (l ⊕ l) k) := by simp [gl2]
    rw [hv, mulVec_rootD_curve, qD_rootD_curve hab]
  · simp [gl2]

end D2

section B
variable {l : Type} [Fintype l] [DecidableEq l] {k : Type*} [Field k]

lemma qB_eq (x : Option (l ⊕ l) → k) :
    qB l k x = x none ^ 2 + qD l k (fun a => x (some a)) := qB_apply_eq_qD l k x

lemma qB_add_single_none_some (v : Option (l ⊕ l) → k) (α : k) (c : l ⊕ l) (β : k) :
    qB l k (v + Pi.single none α + Pi.single (some c) β) =
      (v none + α) ^ 2 + qD l k (fun a => v (some a)) + β * v (some c.swap) := by
  rw [qB_eq]
  have h : (fun a => (v + Pi.single none α + Pi.single (some c) β : Option (l ⊕ l) → k) (some a)) =
      (fun a => v (some a)) + Pi.single c β := by
    funext a
    simp [Pi.single_apply]
  rw [h, qD_add_single]
  simp [Pi.single_apply]
  ring

lemma qB_add_single_some (v : Option (l ⊕ l) → k) (a : l ⊕ l) (c : k) :
    qB l k (v + Pi.single (some a) c) = qB l k v + c * v (some a.swap) := by
  rw [qB_eq, qB_eq]
  have h : (fun x => (v + Pi.single (some a) c : Option (l ⊕ l) → k) (some x)) =
      (fun x => v (some x)) + Pi.single a c := by
    funext x
    simp [Pi.single_apply]
  rw [h, qD_add_single]
  simp
  ring

/-- Long root matrix `E_{ab} - E_{b'a'}` of `B_n`, on the coordinates `1, …, 2n` (not `e_0`). -/
def rootBl (a b : l ⊕ l) : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k :=
  Matrix.single (some a) (some b) 1 - Matrix.single (some b.swap) (some a.swap) 1

/-- Short root matrix: `E_{0,c'} - 2 E_{c,0}`; the curve is `1 + tN - t² E_{c,c'}`. -/
def rootBsN (c : l ⊕ l) : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k :=
  Matrix.single none (some c.swap) 1 - Matrix.single (some c) none 2

def rootBsM (c : l ⊕ l) : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k :=
  - Matrix.single (some c) (some c.swap) 1

lemma swap_ne (c : l ⊕ l) : c.swap ≠ c := by rcases c with i | i <;> simp

lemma rootBl_mul_self {a b : l ⊕ l} (h : a ≠ b) :
    rootBl a b * rootBl a b = (0 : Matrix _ _ k) := by
  have hb : b ≠ b.swap := (swap_ne b).symm
  have ha : a.swap ≠ a := swap_ne a
  have hab : b.swap ≠ a.swap := fun e => h (Sum.swap_injective e).symm
  simp [rootBl, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, h, h.symm, hb, hb.symm, ha,
    ha.symm, hab, hab.symm]

lemma rootBl_mulVec (a b : l ⊕ l) (v : Option (l ⊕ l) → k) :
    (rootBl a b).mulVec v =
      Pi.single (some a) (v (some b)) - Pi.single (some b.swap) (v (some a.swap)) := by
  funext r
  simp [rootBl, Matrix.sub_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]

lemma mulVec_rootBl_curve (a b : l ⊕ l) (t : k) (v : Option (l ⊕ l) → k) :
    (1 + t • rootBl a b + t ^ 2 • (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k)).mulVec v =
      v + Pi.single (some a) (t * v (some b)) + Pi.single (some b.swap) (-(t * v (some a.swap))) := by
  rw [smul_zero, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, rootBl_mulVec]
  funext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Long root curves of `B_n`.** -/
theorem isCurveIn_oGroup_rootBl {a b : l ⊕ l} (hab : a ≠ b) :
    IsCurveIn (oGroup k (Option (l ⊕ l)) (qB l k))
      (polyCurve (rootBl a b) (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k)) := by
  refine isCurveIn_polyCurve _ _ fun t => ?_
  have h1 : (t • rootBl a b) * (t • rootBl a b) =
      (2 : k) • (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootBl_mul_self hab]; simp
  refine ⟨gl2 (t • rootBl a b) 0 h1 (by simp) (by simp) (by simp), ?_, ?_⟩
  · rw [mem_oGroup_iff]
    intro v
    have hv : (gl2 (t • rootBl a b) 0 h1 (by simp) (by simp) (by simp)).1 =
        1 + t • rootBl a b + t ^ 2 • (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
      simp [gl2]
    rw [hv, mulVec_rootBl_curve, qB_add_single_some, qB_add_single_some]
    simp [Pi.single_apply, hab.symm]
    ring
  · simp [gl2]


lemma rootBs_NN (c : l ⊕ l) :
    rootBsN c * rootBsN c = (2 : k) • (rootBsM c : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
  have hc := (swap_ne c).symm
  simp [rootBsN, rootBsM, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hc, hc.symm,
    Matrix.single_mul_single_same, smul_mul_assoc, mul_smul_comm]

lemma rootBs_NM (c : l ⊕ l) :
    rootBsN c * rootBsM c = (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
  have hc := (swap_ne c).symm
  simp [rootBsN, rootBsM, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hc, hc.symm,
    smul_mul_assoc, mul_smul_comm]

lemma rootBs_MN (c : l ⊕ l) :
    rootBsM c * rootBsN c = (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
  have hc := (swap_ne c).symm
  simp [rootBsN, rootBsM, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hc, hc.symm,
    smul_mul_assoc, mul_smul_comm]

lemma rootBs_MM (c : l ⊕ l) :
    rootBsM c * rootBsM c = (0 : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k) := by
  have hc := (swap_ne c).symm
  simp [rootBsM, Matrix.single_mul_single_of_ne, hc, hc.symm]

lemma mulVec_rootBs_curve (c : l ⊕ l) (t : k) (v : Option (l ⊕ l) → k) :
    (1 + t • rootBsN c + t ^ 2 • rootBsM c :
        Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k).mulVec v =
      (v + (Pi.single none (t * v (some c.swap)) : Option (l ⊕ l) → k) +
        (Pi.single (some c) ((-(2 * t * v none) - t ^ 2 * v (some c.swap) : k)) :
          Option (l ⊕ l) → k)) := by
  funext r
  rcases r with _ | r
  · simp [rootBsN, rootBsM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.neg_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]
  · simp [rootBsN, rootBsM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.neg_mulVec, Matrix.single_mulVec, Function.update_apply, Pi.single_apply]
    split_ifs <;> ring

/-- **Short root curves of `B_n`**: `t ↦ 1 + t (E_{0,c'} - 2E_{c,0}) - t² E_{c,c'}` lies in `O(q_B)`,
in every characteristic. -/
theorem isCurveIn_oGroup_rootBs (c : l ⊕ l) :
    IsCurveIn (oGroup k (Option (l ⊕ l)) (qB l k)) (polyCurve (rootBsN c) (rootBsM c)) := by
  refine isCurveIn_polyCurve _ _ fun t => ?_
  let N : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k := rootBsN c
  let M : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k := rootBsM c
  have h1 : (t • N) * (t • N) = (2 : k) • (t ^ 2 • M) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootBs_NN]; module
  have h2 : (t • N) * (t ^ 2 • M) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootBs_NM]; simp
  have h3 : (t ^ 2 • M) * (t • N) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootBs_MN]; simp
  have h4 : (t ^ 2 • M) * (t ^ 2 • M) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, rootBs_MM]; simp
  refine ⟨gl2 _ _ h1 h2 h3 h4, ?_, rfl⟩
  rw [mem_oGroup_iff]
  intro v
  change qB l k ((1 + t • rootBsN c + t ^ 2 • rootBsM c :
    Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) k).mulVec v) = _
  rw [mulVec_rootBs_curve, qB_add_single_none_some]
  simp only [qB_eq]
  ring

end B

/-! ### Tangent vectors and the identity component -/

section Tangent
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type u} [Field k] [IsAlgClosed k]

lemma polyCurve_deriv (A B : Matrix n n k) :
    (Matrix.of fun i j => Polynomial.eval 0 (Polynomial.derivative (polyCurve A B i j))) = A := by
  ext i j
  simp [polyCurve, Polynomial.derivative_mul]

/-- Points of a polynomial curve in `O(V, q)` through `1` kill the ideal of `SO(V, q)`. -/
theorem curveMap_eq_zero_of_mem_soIdeal {q : QuadraticForm k (n → k)} {γ : Matrix n n k[X]}
    (h : IsCurveIn (oGroup k n q) γ) {f : GLHopf k n} (hf : f ∈ soIdeal k n q) :
    curveMap γ h.isUnit_det f = 0 :=
  curveMap_eq_zero_of_mem_matrixIdentityIdeal h hf

/-- The tangent vector of a curve in `O(V, q)` through `1` kills `oIdeal q`, i.e. lies in
`Lie O(V, q)`. -/
theorem glOfMatrix_polyCurve_eq_zero {q : QuadraticForm k (n → k)} (A B : Matrix n n k)
    (h : IsCurveIn (oGroup k n q) (polyCurve A B)) {f : GLHopf k n} (hf : f ∈ oIdeal k n q) :
    PointDerivation.glOfMatrix A f = 0 := by
  have := glOfMatrix_derivative_eq_zero_of_mem h hf
  rwa [polyCurve_deriv] at this

end Tangent

/-! ### The torus -/

section Torus
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Torus weights of `SO_{2n}` on `k^{2n}`: `inl i ↦ ε_i`, `inr i ↦ -ε_i`. -/
def orthWeightsD (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℤ) :=
  Sum.elim ClassicalRoots.eps fun i => -ClassicalRoots.eps i

/-- Torus weights of `SO_{2n+1}` on `k^{1+2n}`: weight `0` on `e_0`. -/
def orthWeightsB (n : ℕ) : Option (Fin n ⊕ Fin n) → (Fin n → ℤ)
  | none => 0
  | some a => orthWeightsD n a

@[simp] lemma orthWeightsD_inl (n : ℕ) (i : Fin n) :
    orthWeightsD n (Sum.inl i) = ClassicalRoots.eps i := rfl
@[simp] lemma orthWeightsD_inr (n : ℕ) (i : Fin n) :
    orthWeightsD n (Sum.inr i) = -ClassicalRoots.eps i := rfl
@[simp] lemma orthWeightsB_none (n : ℕ) : orthWeightsB n none = 0 := rfl
@[simp] lemma orthWeightsB_some (n : ℕ) (a : Fin n ⊕ Fin n) :
    orthWeightsB n (some a) = orthWeightsD n a := rfl

lemma orthWeightsD_swap (n : ℕ) (a : Fin n ⊕ Fin n) :
    orthWeightsD n a.swap = -orthWeightsD n a := by
  rcases a with i | i <;> simp

omit [IsAlgClosed k] in
lemma closure_orthWeightsD (n : ℕ) :
    AddSubgroup.closure (Set.range (orthWeightsD n)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, v i • ClassicalRoots.eps i := by
    ext j
    simp [ClassicalRoots.eps, Pi.single_apply]
  rw [hv]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
  exact AddSubgroup.subset_closure ⟨Sum.inl i, rfl⟩

omit [IsAlgClosed k] in
lemma closure_orthWeightsB (n : ℕ) :
    AddSubgroup.closure (Set.range (orthWeightsB n)) = ⊤ := by
  rw [eq_top_iff, ← closure_orthWeightsD n]
  apply AddSubgroup.closure_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨some a, rfl⟩

/-- **Generic torus criterion.** If every diagonal matrix with entries `φ(e_{w_a})`, for a
character `φ : k[ℤ^r] → k`, lies in the point group of `q`, then `I(O(q)) ≤ I(T_w)`. -/
theorem oIdeal_le_wtTorusIdeal {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (q : QuadraticForm k (ι → k)) (w : ι → (Fin r → ℤ))
    (hdiag : ∀ (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) (g : Matrix.GeneralLinearGroup ι k),
      (∀ a b, (g : Matrix ι ι k) a b =
        φ (if a = b then AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k) else 0)) →
      g ∈ oGroup k ι q) :
    oIdeal k ι q ≤ wtTorusIdeal.{u} k w := by
  intro f hf
  by_contra hne
  have hne' : wtBialgHom.{u} k w f ≠ 0 := fun h => hne ((mem_wtTorusIdeal k w f).2 h)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k ι →ₐ[k] k := φ.comp (wtBialgHom.{u} k w).toAlgHom
  let g := GLHopf.pointsEquiv k k ι (WithConv.toConv ψ)
  have hent : ∀ a b, ((g : Matrix.GeneralLinearGroup _ k) : Matrix _ _ k) a b =
      φ (if a = b then AddMonoidAlgebra.single (wtVec.{u} w a) (1 : k) else 0) :=
    fun a b => by
      rw [pointsEquiv_apply_entry]
      change φ (wtBialgHom.{u} k w (glX k _ a b)) = _
      rw [wtBialgHom_glX']
  have hmem : WithConv.toConv ψ ∈ matrixPoints k ι (oGroup k ι q) :=
    ⟨g, hdiag φ g hent, by simp [g]⟩
  exact hφ ((mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem)

end Torus

section DiagMem

lemma mulVec_of_diag {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (g : Matrix ι ι K) (hoff : ∀ a b, a ≠ b → g a b = 0) (v : ι → K) :
    g.mulVec v = fun a => g a a * v a := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · intro b _ hb; rw [hoff a b (Ne.symm hb), zero_mul]
  · simp

lemma qD_diag {l : Type} [Fintype l] [DecidableEq l] {K : Type*} [Field K] (d : l ⊕ l → K)
    (hd : ∀ i, d (Sum.inl i) * d (Sum.inr i) = 1) (v : l ⊕ l → K) :
    qD l K (fun a => d a * v a) = qD l K v := by
  rw [qD_apply, qD_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hd i
  linear_combination (v (Sum.inl i) * v (Sum.inr i)) * this

lemma mem_oGroup_qD_of_diagonal {l : Type} [Fintype l] [DecidableEq l] {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (l ⊕ l) K)
    (hoff : ∀ a b, a ≠ b → (g : Matrix (l ⊕ l) (l ⊕ l) K) a b = 0)
    (hinv : ∀ i, (g : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inl i) *
      (g : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) (Sum.inr i) = 1) :
    g ∈ oGroup K (l ⊕ l) (qD l K) := by
  rw [mem_oGroup_iff]
  intro v
  rw [mulVec_of_diag _ hoff]
  exact qD_diag (fun a => (g : Matrix (l ⊕ l) (l ⊕ l) K) a a) hinv v

lemma mem_oGroup_qB_of_diagonal {l : Type} [Fintype l] [DecidableEq l] {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Option (l ⊕ l)) K)
    (hoff : ∀ a b, a ≠ b → (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) a b = 0)
    (h0 : (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) none none ^ 2 = 1)
    (hinv : ∀ i, (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) (some (Sum.inl i)) (some (Sum.inl i)) *
      (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) (some (Sum.inr i)) (some (Sum.inr i)) = 1) :
    g ∈ oGroup K (Option (l ⊕ l)) (qB l K) := by
  rw [mem_oGroup_iff]
  intro v
  rw [mulVec_of_diag _ hoff, qB_eq, qB_eq]
  show ((g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) none none * v none) ^ 2 +
    qD l K (fun a => (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) (some a) (some a) *
      v (some a)) = _
  rw [mul_pow, h0, one_mul]
  congr 1
  exact qD_diag (fun a => (g : Matrix (Option (l ⊕ l)) (Option (l ⊕ l)) K) (some a) (some a)) hinv
    (fun a => v (some a))

end DiagMem

section SOTorus
variable (k : Type u) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private lemma phi_single_pair (n : ℕ) (φ : AddMonoidAlgebra k (DiagM.{u} n) →ₐ[k] k) (i : Fin n) :
    φ (AddMonoidAlgebra.single (wtVec.{u} (orthWeightsD n) (Sum.inl i)) (1 : k)) *
      φ (AddMonoidAlgebra.single (wtVec.{u} (orthWeightsD n) (Sum.inr i)) (1 : k)) = 1 := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]
  have h0 : wtVec.{u} (orthWeightsD n) (Sum.inl i) + wtVec.{u} (orthWeightsD n) (Sum.inr i) = 0 := by
    apply ULift.ext
    simp [wtVec]
  rw [h0, mul_one, ← AddMonoidAlgebra.one_def, map_one]

theorem oIdeal_qD_le_wtTorusIdeal (n : ℕ) :
    oIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k) ≤ wtTorusIdeal.{u} k (orthWeightsD n) := by
  refine oIdeal_le_wtTorusIdeal k _ _ fun φ g hg => ?_
  refine mem_oGroup_qD_of_diagonal g (fun a b hab => ?_) (fun i => ?_)
  · rw [hg, if_neg hab, map_zero]
  · rw [hg, hg, if_pos rfl, if_pos rfl]; exact phi_single_pair k n φ i

theorem oIdeal_qB_le_wtTorusIdeal (n : ℕ) :
    oIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) ≤ wtTorusIdeal.{u} k (orthWeightsB n) := by
  refine oIdeal_le_wtTorusIdeal k _ _ fun φ g hg => ?_
  refine mem_oGroup_qB_of_diagonal g (fun a b hab => ?_) ?_ (fun i => ?_)
  · rw [hg, if_neg hab, map_zero]
  · rw [hg, if_pos rfl]
    have h0 : wtVec.{u} (orthWeightsB n) none = 0 := by
      apply ULift.ext
      simp [wtVec]
    rw [h0, ← AddMonoidAlgebra.one_def, map_one]; simp
  · rw [hg, hg, if_pos rfl, if_pos rfl]; exact phi_single_pair k n φ i

/-- The diagonal torus of `SO_{2n}` lies in `SO_{2n}`: `I(SO) ≤ I(T)`. -/
theorem soIdeal_qD_le_wtTorusIdeal (n : ℕ) :
    soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k) ≤ wtTorusIdeal.{u} k (orthWeightsD n) :=
  matrixIdentityIdeal_le_ker_of_bialgHom (oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k))
    (wtBialgHom.{u} k (orthWeightsD n)) (oIdeal_qD_le_wtTorusIdeal k n)

/-- The diagonal torus of `SO_{2n+1}` (weight `0` on `e_0`) lies in `SO_{2n+1}`. -/
theorem soIdeal_qB_le_wtTorusIdeal (n : ℕ) :
    soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) ≤ wtTorusIdeal.{u} k (orthWeightsB n) :=
  matrixIdentityIdeal_le_ker_of_bialgHom (oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
    (wtBialgHom.{u} k (orthWeightsB n)) (oIdeal_qB_le_wtTorusIdeal k n)

/-- The image of the diagonal torus in `A = k[SO_{2n}]` is a torus ideal. -/
theorem isTorusIdeal_map_orthTorusD (n : ℕ) :
    IsTorusIdeal k (GLHopf k (Fin n ⊕ Fin n) ⧸ soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k))
      ((wtTorusIdeal.{u} k (orthWeightsD n)).map
        (Ideal.Quotient.mk (soIdeal k (Fin n ⊕ Fin n) (qD (Fin n) k)))) :=
  isTorusIdeal_map_wtTorusIdeal k (closure_orthWeightsD n) _ (soIdeal_qD_le_wtTorusIdeal k n)

/-- The image of the diagonal torus in `A = k[SO_{2n+1}]` is a torus ideal. -/
theorem isTorusIdeal_map_orthTorusB (n : ℕ) :
    IsTorusIdeal k (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸
        soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
      ((wtTorusIdeal.{u} k (orthWeightsB n)).map
        (Ideal.Quotient.mk (soIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k)))) :=
  isTorusIdeal_map_wtTorusIdeal k (closure_orthWeightsB n) _ (soIdeal_qB_le_wtTorusIdeal k n)

end SOTorus

/-! ### Root curves for every root -/

section RootCurves

open ClassicalRoots in
/-- The coordinate `inl i` (sign `+`) or `inr i` (sign `-`). -/
def signIdx {n : ℕ} (s : ℤ) (i : Fin n) : Fin n ⊕ Fin n := if s = 1 then Sum.inl i else Sum.inr i

lemma orthWeightsD_signIdx {n : ℕ} {s : ℤ} (hs : ClassicalRoots.IsSign s) (i : Fin n) :
    orthWeightsD n (signIdx s i) = s • ClassicalRoots.eps i := by
  rcases hs with rfl | rfl <;> simp [signIdx]

lemma signIdx_ne {n : ℕ} (s t : ℤ) {i j : Fin n} (h : i ≠ j) : signIdx s i ≠ signIdx t j := by
  unfold signIdx
  split_ifs <;> simp [h]

lemma exists_long {n : ℕ} {α : Fin n → ℤ} (hα : α ∈ ClassicalRoots.PhiD n) :
    ∃ a b : Fin n ⊕ Fin n, a ≠ b ∧ orthWeightsD n a - orthWeightsD n b = α := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := ClassicalRoots.mem_PhiD.1 hα
  have ht' : ClassicalRoots.IsSign (-t) := by rcases ht with rfl | rfl <;> simp [ClassicalRoots.IsSign]
  refine ⟨signIdx s i, signIdx (-t) j, signIdx_ne _ _ hij, ?_⟩
  rw [orthWeightsD_signIdx hs, orthWeightsD_signIdx ht']
  simp

/-- **Long root curves.** Every root `α` of `D_n` is the weight `w_a - w_b` of an entry `E_{ab}` of
the tangent matrix `E_{ab} - E_{b'a'}` of a polynomial curve through `1` in `O(q_D)`. -/
theorem exists_rootD_curve (k : Type u) [Field k] {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ ClassicalRoots.PhiD n) :
    ∃ a b : Fin n ⊕ Fin n, a ≠ b ∧ orthWeightsD n a - orthWeightsD n b = α ∧
      IsCurveIn (oGroup k (Fin n ⊕ Fin n) (qD (Fin n) k))
        (polyCurve (rootD a b) (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) k)) := by
  obtain ⟨a, b, hab, h⟩ := exists_long hα
  exact ⟨a, b, hab, h, isCurveIn_oGroup_rootD hab⟩

/-- **Root curves of `B_n`** (all characteristics): a long root `α` is `w_a - w_b` for the curve
`1 + t(E_{ab} - E_{b'a'})`; a short root `α = ±ε_i` is the weight of `e_c` and of the curve
`1 + t(E_{0,c'} - 2E_{c,0}) - t² E_{c,c'}`. -/
theorem exists_rootB_curve (k : Type u) [Field k] {n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ ClassicalRoots.PhiB n) :
    (∃ a b : Fin n ⊕ Fin n, a ≠ b ∧ orthWeightsD n a - orthWeightsD n b = α ∧
      IsCurveIn (oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
        (polyCurve (rootBl a b) (0 : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) k))) ∨
    (∃ c : Fin n ⊕ Fin n, orthWeightsD n c = α ∧
      IsCurveIn (oGroup k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k))
        (polyCurve (rootBsN c) (rootBsM c))) := by
  rcases ClassicalRoots.mem_PhiB.1 hα with hl | ⟨i, s, hs, rfl⟩
  · obtain ⟨a, b, hab, h⟩ := exists_long (ClassicalRoots.mem_PhiD.2 hl)
    exact Or.inl ⟨a, b, hab, h, isCurveIn_oGroup_rootBl hab⟩
  · exact Or.inr ⟨signIdx s i, orthWeightsD_signIdx hs i, isCurveIn_oGroup_rootBs _⟩

end RootCurves

end AlgebraicGeometry.GroupScheme.Orth
