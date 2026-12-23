/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.TypeBGroup

/-!
# The element `-1` for groups of type `B_3`

`torusVal_sq_B3`: let `G` be a semisimple group of type `B_3` and let `n ∈ N_G(T)(k)` act as `-1` on the characters of `T`. Then every character takes the
value `1` at `n ^ 2`, so `n ^ 2 = 1`. The roots `e1 - e2`, `e1 + e2`, `e3` are strongly orthogonal, so we may take for `n` the product of the corresponding
elements `n_α`, and `n ^ 2` is the product of the `α^∨(-1)`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct RootPairing.TypeB ClassicalRoots Matrix

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

section
variable {b : (reductiveRootDatum I hred hT).Base} {α : Fin (2 + 1) → rootSet I hT.isTorus}
  (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) b α)
include h

/-- The coordinates of a root for a signed permutation of a simple root. -/
private theorem exists_root_vec {v : Fin 3 → ℤ} (hv : ∃ c : Fin 3 → ℤ, (∀ i, IsSign (c i)) ∧ ∃ i, v = sp c 1 (sB 2 i)) :
    ∃ j : rootSet I hT.isTorus, coord (reductiveRootDatum I hred hT) α j.1 = (2 : ℤ) • v ∧
      ∀ x, (v ⬝ᵥ v) * (reductiveRootDatum I hred hT).coroot j x = coord (reductiveRootDatum I hred hT) α x ⬝ᵥ v := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨c, hc, i, rfl⟩ := hv
  obtain ⟨j, hj⟩ := exists_root_coord hred hT h hc 1 i
  refine ⟨j, hj, ?_⟩
  obtain ⟨v, -, h1, h2⟩ := coord_root h j
  have h3 : v = sp c 1 (sB 2 i) := by
    have h4 := h1.symm.trans hj
    funext l
    have := congrFun h4 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  rwa [h3] at h2

private theorem norm_le (γ : CharLattice k I) (hγ : γ ∈ rootSet I hT.isTorus) {x y z : ℤ} (hx : coord (reductiveRootDatum I hred hT) α γ = ![x, y, z]) :
    x * x + y * y + z * z ≤ 8 := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨v, hv, h1, -⟩ := coord_root h ⟨γ, hγ⟩
  have h1' : ![x, y, z] = (2 : ℤ) • v := hx.symm.trans h1
  have h2 : v ⬝ᵥ v ≤ 2 := by
    rcases mem_PhiB.1 hv with ⟨i, j, hij, s, t, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩
    · rw [dot_long hij hs ht]
    · rw [dot_short i hs]; norm_num
  have e0 : x = 2 * v 0 := congrFun h1' 0
  have e1 : y = 2 * v 1 := congrFun h1' 1
  have e2 : z = 2 * v 2 := congrFun h1' 2
  have h3 : v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := Fin.sum_univ_three _
  rw [h3] at h2
  rw [e0, e1, e2]; linarith

/-- The three roots, with their coroots. -/
private theorem exists_three_roots : ∃ j0 j1 j2 : rootSet I hT.isTorus,
    (coord (reductiveRootDatum I hred hT) α j0.1 = ![2, -2, 0] ∧ coord (reductiveRootDatum I hred hT) α j1.1 = ![2, 2, 0] ∧
      coord (reductiveRootDatum I hred hT) α j2.1 = ![0, 0, 2]) ∧
    (∀ x, 2 * (reductiveRootDatum I hred hT).coroot j0 x = coord (reductiveRootDatum I hred hT) α x 0 - coord (reductiveRootDatum I hred hT) α x 1) ∧
    (∀ x, 2 * (reductiveRootDatum I hred hT).coroot j1 x = coord (reductiveRootDatum I hred hT) α x 0 + coord (reductiveRootDatum I hred hT) α x 1) ∧
    ∀ x, (reductiveRootDatum I hred hT).coroot j2 x = coord (reductiveRootDatum I hred hT) α x 2 := by
  obtain ⟨j0, a0, b0⟩ := exists_root_vec hred hT h (v := ![1, -1, 0]) ⟨fun _ => 1, fun _ => .inl rfl, 0, by decide⟩
  obtain ⟨j1, a1, b1⟩ := exists_root_vec hred hT h (v := ![1, 1, 0]) ⟨fun i => if i = 1 then -1 else 1, fun i => by beta_reduce; split_ifs <;> simp [IsSign], 0, by decide⟩
  obtain ⟨j2, a2, b2⟩ := exists_root_vec hred hT h (v := ![0, 0, 1]) ⟨fun _ => 1, fun _ => .inl rfl, 2, by decide⟩
  refine ⟨j0, j1, j2, ⟨a0.trans (by decide), a1.trans (by decide), a2.trans (by decide)⟩, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := b0 x; simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using this
  · have := b1 x; simpa [dotProduct, Fin.sum_univ_three] using this
  · have := b2 x; simpa [dotProduct, Fin.sum_univ_three] using this

/-- The product of the three reflections is `-1`. -/
private theorem neg_of_refl {j0 j1 j2 : rootSet I hT.isTorus} (hc : coord (reductiveRootDatum I hred hT) α j0.1 = ![2, -2, 0] ∧
      coord (reductiveRootDatum I hred hT) α j1.1 = ![2, 2, 0] ∧ coord (reductiveRootDatum I hred hT) α j2.1 = ![0, 0, 2])
    (h0 : ∀ x, 2 * (reductiveRootDatum I hred hT).coroot j0 x = coord (reductiveRootDatum I hred hT) α x 0 - coord (reductiveRootDatum I hred hT) α x 1)
    (h1 : ∀ x, 2 * (reductiveRootDatum I hred hT).coroot j1 x = coord (reductiveRootDatum I hred hT) α x 0 + coord (reductiveRootDatum I hred hT) α x 1)
    (h2 : ∀ x, (reductiveRootDatum I hred hT).coroot j2 x = coord (reductiveRootDatum I hred hT) α x 2) {w0 w1 w2 : WeylGroup k I}
    (e0 : ∀ x, w0 • x = x - (reductiveRootDatum I hred hT).coroot j0 x • j0.1) (e1 : ∀ x, w1 • x = x - (reductiveRootDatum I hred hT).coroot j1 x • j1.1)
    (e2 : ∀ x, w2 • x = x - (reductiveRootDatum I hred hT).coroot j2 x • j2.1) (x : CharLattice k I) : (w0 * w1 * w2) • x = -x := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  refine coord_injective h ?_
  rw [mul_smul, mul_smul, map_neg]
  generalize hx2 : w2 • x = x2
  generalize hx1 : w1 • x2 = x1
  have f2 := congrArg (coord (reductiveRootDatum I hred hT) α) ((e2 x).symm.trans hx2)
  have f1 := congrArg (coord (reductiveRootDatum I hred hT) α) ((e1 x2).symm.trans hx1)
  have f0 := congrArg (coord (reductiveRootDatum I hred hT) α) (e0 x1)
  rw [map_sub, map_zsmul, hc.2.2, h2] at f2
  rw [map_sub, map_zsmul, hc.2.1] at f1
  rw [map_sub, map_zsmul, hc.1] at f0
  have a1 := h1 x2
  have a0 := h0 x1
  rw [f0]
  generalize (reductiveRootDatum I hred hT).coroot j0 x1 = q0 at *
  generalize (reductiveRootDatum I hred hT).coroot j1 x2 = q1 at *
  generalize coord (reductiveRootDatum I hred hT) α x = y at *
  generalize coord (reductiveRootDatum I hred hT) α x1 = y1 at *
  generalize coord (reductiveRootDatum I hred hT) α x2 = y2 at *
  have g20 : y 0 - y 2 * 0 = y2 0 := congrFun f2 0
  have g21 : y 1 - y 2 * 0 = y2 1 := congrFun f2 1
  have g22 : y 2 - y 2 * 2 = y2 2 := congrFun f2 2
  have g10 : y2 0 - q1 * 2 = y1 0 := congrFun f1 0
  have g11 : y2 1 - q1 * 2 = y1 1 := congrFun f1 1
  have g12 : y2 2 - q1 * 0 = y1 2 := congrFun f1 2
  funext l
  fin_cases l
  · change y1 0 - q0 * 2 = -y 0; omega
  · change y1 1 - q0 * -2 = -y 1; omega
  · change y1 2 - q0 * 0 = -y 2; omega

private theorem commute_of_norm {i j : rootSet I hT.isTorus} {u v : Fin 3 → ℤ} (hi : coord (reductiveRootDatum I hred hT) α i.1 = u)
    (hj : coord (reductiveRootDatum I hred hT) α j.1 = v)
    (hn : ∀ a c : ℤ, 1 ≤ a * a → 1 ≤ c * c → 8 < (a * u 0 + c * v 0) * (a * u 0 + c * v 0) + (a * u 1 + c * v 1) * (a * u 1 + c * v 1) +
      (a * u 2 + c * v 2) * (a * u 2 + c * v 2)) (h1 : v ≠ u) (h2 : v ≠ -u) (c d s t : k) :
    Commute (steinM I hred hT i.2 c s) (steinM I hred hT j.2 d t) := by
  refine commute_steinM hred hT i.2 j.2 (fun a c ha hc hmem => ?_) (fun h0 => h1 (by rw [← hi, ← hj, h0])) (fun h0 => h2 (by rw [← hi, ← hj, h0, map_neg])) c d s t
  have h3 := norm_le hred hT h _ hmem (x := a * u 0 + c * v 0) (y := a * u 1 + c * v 1) (z := a * u 2 + c * v 2) (by
    rw [map_add, map_zsmul, map_zsmul, hi, hj]
    funext l; fin_cases l <;> rfl)
  have ha2 := mul_self_pos.2 ha
  have hc2 := mul_self_pos.2 hc
  exact absurd h3 (not_le.2 (hn a c (by omega) (by omega)))

/-- For type `B_3` every character takes the value `1` at `n ^ 2`. -/
theorem torusVal_sq_B3 {m : normaliserPoints k I} (hm : ActsAsNeg m) (x : CharLattice k I) : torusVal x ⟨_, sq_mem_of_neg hred hT hm⟩ = 1 := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨j0, j1, j2, hc, h0, h1, h2⟩ := exists_three_roots hred hT h
  have X := fun j : rootSet I hT.isTorus => exists_steinM_weyl I hred hT j.2
  obtain ⟨c0, -, m0, -, s0, g0⟩ := X j0
  obtain ⟨c1, -, m1, -, s1, g1⟩ := X j1
  obtain ⟨c2, -, m2, -, s2, g2⟩ := X j2
  have hC01 := commute_of_norm hred hT h hc.1 hc.2.1 (fun a c ha hc => by
    change 8 < (a * 2 + c * 2) * (a * 2 + c * 2) + (a * -2 + c * 2) * (a * -2 + c * 2) + (a * 0 + c * 0) * (a * 0 + c * 0); nlinarith) (by decide) (by decide) c0 c1 1 1
  have hC02 := commute_of_norm hred hT h hc.1 hc.2.2 (fun a c ha hc => by
    change 8 < (a * 2 + c * 0) * (a * 2 + c * 0) + (a * -2 + c * 0) * (a * -2 + c * 0) + (a * 0 + c * 2) * (a * 0 + c * 2); nlinarith) (by decide) (by decide) c0 c2 1 1
  have hC12 := commute_of_norm hred hT h hc.2.1 hc.2.2 (fun a c ha hc => by
    change 8 < (a * 2 + c * 0) * (a * 2 + c * 0) + (a * 2 + c * 0) * (a * 2 + c * 0) + (a * 0 + c * 2) * (a * 0 + c * 2); nlinarith) (by decide) (by decide) c1 c2 1 1
  generalize steinM I hred hT j0.2 c0 1 = N0 at *
  generalize steinM I hred hT j1.2 c1 1 = N1 at *
  generalize steinM I hred hT j2.2 c2 1 = N2 at *
  let M : normaliserPoints k I := ⟨N0, m0⟩ * ⟨N1, m1⟩ * ⟨N2, m2⟩
  have hM : ActsAsNeg M := neg_of_refl hred hT h hc h0 h1 h2 s0 s1 s2
  have hsq : M.1 * M.1 = N0 ^ 2 * N1 ^ 2 * N2 ^ 2 := by
    change N0 * N1 * N2 * (N0 * N1 * N2) = _
    rw [← hC01.mul_pow 2, ← (hC02.mul_left hC12).mul_pow 2, sq]
  have Y := fun j : rootSet I hT.isTorus => exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot j.1)
  obtain ⟨γ0, k0, l0⟩ := Y j0
  obtain ⟨γ1, k1, l1⟩ := Y j1
  obtain ⟨γ2, k2, l2⟩ := Y j2
  have e0 := (g0 γ0 k0 l0).2.1
  have e1 := (g1 γ1 k1 l1).2.1
  have e2 := (g2 γ2 k2 l2).2.1
  let t (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ) : torusPts (k := k) I :=
    ⟨cocharEval γ (-1), (mem_killSubgroup_iff I _).2 (cocharEval_kills I γ hγ _)⟩
  have htv : ∀ (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ),
      torusVal x (t γ hγ) = (((-1 : kˣ) ^ (cocharLatticeOf I γ hγ x) : kˣ) : k) := fun γ hγ => by
    rw [torusVal_apply, torusPtChar_cocharEval I γ hγ]; push_cast; rfl
  have hz : (⟨_, sq_mem_of_neg hred hT hm⟩ : torusPts (k := k) I) = t γ0 k0 * t γ1 k1 * t γ2 k2 := Subtype.ext (by
    change m.1 * m.1 = cocharEval γ0 (-1) * cocharEval γ1 (-1) * cocharEval γ2 (-1)
    rw [sq_eq_sq_of_neg hT hM hm hred, hsq, e0, e1, e2])
  rw [hz, map_mul, map_mul, htv γ0 k0, htv γ1 k1, htv γ2 k2, ← Units.val_mul, ← Units.val_mul, ← _root_.zpow_add, ← _root_.zpow_add, l0, l1, l2]
  have hev : Even ((reductiveRootDatum I hred hT).coroot j0 x + (reductiveRootDatum I hred hT).coroot j1 x + (reductiveRootDatum I hred hT).coroot j2 x) := by
    have := h0 x; have := h1 x; have := h2 x
    obtain ⟨q, hq⟩ := coord_parity (P := reductiveRootDatum I hred hT) (α := α) x 0 2
    exact ⟨(reductiveRootDatum I hred hT).coroot j2 x + q, by omega⟩
  exact congrArg Units.val hev.neg_one_zpow

end

end GroupScheme
end AlgebraicGeometry
