/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.GLInSp
import AlgGroups.Structure.Classical.OrthogonalType

/-!
# Diagonal cocharacters and `GL_n(k)` in `SO_{2n}`, `SO_{2n+1}`

* `exists_cocharConj_eq_cocharOfWeightsWt`: a cocharacter of `G = GL_m / J` whose diagonal torus
  (spanning weights `w`) is maximal is conjugate to a diagonal one `diag(t^{⟨y, w_a⟩})`.
* `ActsAs emb x Q R`: the point `x` acts as `diag(Q, R)` on the span of the basis vectors
  `e_{emb c}`, `c ∈ Fin n ⊕ Fin n`, and trivially on the other coordinates.
* `exists_actsAs_soD`, `exists_actsAs_soB`: for `Rᵀ Q = 1` there is a `k`-point of the identity
  component `SO_{2n}` (resp. `SO_{2n+1}`) acting as `diag(Q, R)` (resp. `diag(1, Q, R)`), in every
  characteristic (products of long root elements and torus elements).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace FlagParabolics

open ClassicalForms Orth

variable {k : Type u} [Field k] [IsAlgClosed k]

section Generic

variable {m : Type} [Fintype m] [DecidableEq m] {r : ℕ}

/-- Every cocharacter of `GL_m / J`, with maximal torus the diagonal torus of spanning weights `w`,
is conjugate to a diagonal one. -/
theorem exists_cocharConj_eq_cocharOfWeightsWt {w : m → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (J : Ideal (GLHopf k m)) [J.IsHopfIdeal k]
    [IsDomain (GLHopf k m ⧸ J)] (hJ : J ≤ wtTorusIdeal.{u} k w)
    (hT : IsMaxTorusIdeal k (GLHopf k m ⧸ J)
      ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)))
    (c : Cocharacter k (Spec[k] (GLHopf k m ⧸ J))) :
    ∃ (g : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k)) (y : Fin r → ℤ),
      cocharConj g c = cocharOfWeightsWt y (fun i => ∑ l, y l * w i l) (fun _ => rfl) J hJ := by
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj (k := k) (A := GLHopf k m ⧸ J) c hT
  obtain ⟨y, hy⟩ := exists_eq_cocharOfWeightsWt (k := k) hw J hJ (cocharConj g c) hg
  exact ⟨g, y, hy⟩

omit [IsAlgClosed k] in
/-- The point of `GL_m / J` with a given matrix. -/
lemma exists_pt_of_kills (J : Ideal (GLHopf k m)) (g : Matrix.GeneralLinearGroup m k)
    (h : KillsIdeal k (GLHopf k m) J (GLHopf.glPoint g)) :
    ∃ x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k), ptMat J x = g := by
  refine ⟨WithConv.toConv (Ideal.Quotient.liftₐ J (GLHopf.glPoint g).ofConv h), ?_⟩
  ext a b
  change (GLHopf.glPoint g).ofConv (glX k _ a b) = _
  rw [← pointsEquiv_apply_entry, GLHopf.pointsEquiv_glPoint]

/-- The values of a curve in the point group of `q` lie in `SO(q)`. -/
lemma exists_soPoint_of_curve {q : QuadraticForm k (m → k)} {γ : Matrix m m (Polynomial k)}
    (h : IsCurveIn (oGroup k m q) γ) (t : k) :
    ∃ x : WithConv ((GLHopf k m ⧸ soIdeal k m q) →ₐ[k] k),
      ptMat (soIdeal k m q) x = γ.map (Polynomial.eval t) := by
  obtain ⟨g, -, hg⟩ := h.mem t
  obtain ⟨x, hx⟩ := exists_pt_of_kills (k := k) (soIdeal k m q) g (fun f hf => by
    have h0 := curveMap_eq_zero_of_mem_soIdeal h hf
    have := eval_curveMap (hu := h.isUnit_det) t g hg f
    rw [h0] at this
    exact this.symm.trans (Polynomial.eval_zero))
  exact ⟨x, hx.trans hg⟩

variable {n : ℕ} (emb : Fin n ⊕ Fin n → m) {J : Ideal (GLHopf k m)}

/-- `x` acts as `diag(Q, R)` on the coordinates `emb c` and trivially on the others. -/
def ActsAs (x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k)) (Q R : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ v : m → k, (ptMat J x *ᵥ v) ∘ emb = Matrix.fromBlocks Q 0 0 R *ᵥ (v ∘ emb)) ∧
    ∀ (v : m → k) (d : m), (¬ ∃ c, emb c = d) → (ptMat J x *ᵥ v) d = v d

omit [IsAlgClosed k] in
lemma ActsAs.mul [J.IsHopfIdeal k] {x y : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k)}
    {Q R Q' R' : Matrix (Fin n) (Fin n) k} (hx : ActsAs emb x Q R) (hy : ActsAs emb y Q' R') :
    ActsAs emb (x * y) (Q * Q') (R * R') := by
  have hm : ptMat J (x * y) = ptMat J x * ptMat J y := by
    have h := map_mul (GLHopf.pointsEquiv k k m)
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x)
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) y)
    rw [← map_mul] at h
    exact congrArg Units.val h
  refine ⟨fun v => ?_, fun v d hd => ?_⟩
  · rw [hm, ← Matrix.mulVec_mulVec, hx.1, hy.1, Matrix.mulVec_mulVec, Matrix.fromBlocks_multiply]
    simp
  · rw [hm, ← Matrix.mulVec_mulVec, hx.2 _ d hd, hy.2 _ d hd]

omit [IsAlgClosed k] in
/-- `diag(Q, R)`, `Rᵀ Q = 1`, is a point of `GL_m / J` as soon as this holds for transvections and
diagonal matrices. -/
theorem exists_actsAs [J.IsHopfIdeal k]
    (hdiag : ∀ u : Fin n → kˣ, ∃ x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k),
      ActsAs emb x (Matrix.diagonal fun i => (u i : k)) (Matrix.diagonal fun i => (((u i)⁻¹ : kˣ) : k)))
    (htr : ∀ (i j : Fin n) (c : k), i ≠ j → ∃ x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k),
      ActsAs emb x (Matrix.transvection i j c) (Matrix.transvection j i (-c)))
    (Q R : Matrix (Fin n) (Fin n) k) (hQR : Rᵀ * Q = 1) :
    ∃ x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k), ActsAs emb x Q R := by
  have hdet : Q.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hQR
    rw [Matrix.det_mul, h] at this
    simp at this
  suffices H : ∃ (x : WithConv ((GLHopf k m ⧸ J) →ₐ[k] k)) (R : Matrix (Fin n) (Fin n) k),
      Rᵀ * Q = 1 ∧ ActsAs emb x Q R by
    obtain ⟨x, R', h1, h2⟩ := H
    have : R'ᵀ = Rᵀ := left_inv_eq_right_inv h1 (mul_eq_one_comm.1 hQR)
    exact ⟨x, Matrix.transpose_injective this ▸ h2⟩
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun Q => ∃ (x : WithConv
    ((GLHopf k m ⧸ J) →ₐ[k] k)) (R : Matrix (Fin n) (Fin n) k), Rᵀ * Q = 1 ∧ ActsAs emb x Q R)
    Q hdet ?_ ?_ ?_
  · intro D hD
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
    obtain ⟨x, hx⟩ := hdiag fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i))
    refine ⟨x, _, ?_, hx⟩
    rw [Matrix.diagonal_transpose]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp [hD i (Finset.mem_univ i)]
  · rintro ⟨i, j, hij, c⟩
    obtain ⟨x, hx⟩ := htr i j c hij
    refine ⟨x, _, ?_, hx⟩
    simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, add_mul, mul_add,
      Matrix.single_mul_single_of_ne, hij.symm, add_assoc, ← Matrix.single_add]
  · rintro A B - - ⟨x, R, h1, h2⟩ ⟨y, S, h3, h4⟩
    refine ⟨x * y, R * S, ?_, h2.mul emb h4⟩
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, h1, Matrix.one_mul, h3]

omit [IsAlgClosed k] in
lemma fromBlocks_transvection_mulVec (i j : Fin n) (c : k) (v : Fin n ⊕ Fin n → k) :
    Matrix.fromBlocks (Matrix.transvection i j c) 0 0 (Matrix.transvection j i (-c)) *ᵥ v =
      v + Pi.single (Sum.inl i) (c * v (Sum.inl j)) +
        Pi.single (Sum.inr j) (-(c * v (Sum.inr i))) := by
  funext a
  rw [Matrix.fromBlocks_mulVec]
  rcases a with a | a <;>
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, Function.update_apply,
      Pi.single_apply]

end Generic

section SO

variable {n : ℕ}

/-- `diag(Q, R) ∈ SO_{2n}(k)` (identity component) whenever `Rᵀ Q = 1`. -/
theorem exists_actsAs_soD (Q R : Matrix (Fin n) (Fin n) k) (hQR : Rᵀ * Q = 1) :
    ∃ x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ soD k n) →ₐ[k] k), ActsAs id x Q R := by
  refine exists_actsAs (k := k) id (fun u => ?_) (fun i j c hij => ?_) Q R hQR
  · obtain ⟨t, ht, hte⟩ := Orth.exists_torusPoint k (orthWeightsD n) u
    obtain ⟨x, hx⟩ := exists_pt_of_kills (k := k) (soD k n) t
      (fun f hf => ht f (soIdeal_qD_le_wtTorusIdeal k n hf))
    refine ⟨x, fun v => ?_, fun v d hd => absurd ⟨d, rfl⟩ hd⟩
    have : ptMat (soD k n) x = Matrix.fromBlocks (Matrix.diagonal fun i => (u i : k)) 0 0
        (Matrix.diagonal fun i => (((u i)⁻¹ : kˣ) : k)) := by
      rw [hx, Matrix.fromBlocks_diagonal]
      ext a b
      rw [hte, prod_orthD, Matrix.diagonal_apply]
      rcases a with a | a <;> rfl
    rw [this]; rfl
  · obtain ⟨x, hx⟩ := exists_soPoint_of_curve (k := k) (isCurveIn_oGroup_rootD (k := k)
      (l := Fin n) (a := Sum.inl i) (b := Sum.inl j) (by simpa using hij)) c
    refine ⟨x, fun v => ?_, fun v d hd => absurd ⟨d, rfl⟩ hd⟩
    rw [fromBlocks_transvection_mulVec]
    change ptMat (soD k n) x *ᵥ v = _
    rw [show ptMat (soD k n) x = _ from hx, polyCurve_map, mulVec_rootD_curve]
    rfl

/-- `diag(1, Q, R) ∈ SO_{2n+1}(k)` (identity component) whenever `Rᵀ Q = 1`. -/
theorem exists_actsAs_soB (Q R : Matrix (Fin n) (Fin n) k) (hQR : Rᵀ * Q = 1) :
    ∃ x : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB k n) →ₐ[k] k),
      ActsAs some x Q R := by
  refine exists_actsAs (k := k) some (fun u => ?_) (fun i j c hij => ?_) Q R hQR
  · obtain ⟨t, ht, hte⟩ := Orth.exists_torusPoint k (orthWeightsB n) u
    obtain ⟨x, hx⟩ := exists_pt_of_kills (k := k) (soB k n) t
      (fun f hf => ht f (soIdeal_qB_le_wtTorusIdeal k n hf))
    have key : ∀ v, ptMat (soB k n) x *ᵥ v =
        fun a => ((∏ i, u i ^ orthWeightsB n a i : kˣ) : k) * v a := by
      intro v
      rw [hx, mulVec_of_diag _ (fun a b hab => by rw [hte, ite_eq_right hab])]
      funext a; rw [hte, ite_eq_left rfl]
    refine ⟨x, fun v => ?_, fun v d hd => ?_⟩
    · rw [key, Matrix.fromBlocks_diagonal]
      funext a
      rw [Matrix.mulVec_diagonal]
      simp only [Function.comp_apply, orthWeightsB_some, prod_orthD]
      rcases a with a | a <;> rfl
    · rw [key]
      rcases d with _ | d
      · simp
      · exact absurd ⟨d, rfl⟩ hd
  · obtain ⟨x, hx⟩ := exists_soPoint_of_curve (k := k) (isCurveIn_oGroup_rootBl (k := k)
      (l := Fin n) (a := Sum.inl i) (b := Sum.inl j) (by simpa using hij)) c
    have key : ∀ v, ptMat (soB k n) x *ᵥ v = v + Pi.single (some (Sum.inl i)) (c * v (some (Sum.inl j)))
        + Pi.single (some (Sum.inr j)) (-(c * v (some (Sum.inr i)))) := by
      intro v
      rw [show ptMat (soB k n) x = _ from hx, polyCurve_map, mulVec_rootBl_curve]
      rfl
    refine ⟨x, fun v => ?_, fun v d hd => ?_⟩
    · rw [fromBlocks_transvection_mulVec, key]
      funext a
      simp [Pi.single_apply]
    · rw [key]
      rcases d with _ | d
      · simp
      · exact absurd ⟨d, rfl⟩ hd

end SO

end FlagParabolics
end GroupScheme
end AlgebraicGeometry
