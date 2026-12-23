/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Symplectic
import AlgGroups.Structure.MatrixGroup.MaxTorus
import AlgGroups.Structure.MatrixGroup.Reductive
import AlgGroups.Structure.MatrixGroup.RootSpaces

/-!
# Points of the diagonal torus of a weight map

Let `w : n → ℤ^r` be weights and `T = wtTorusIdeal w` the torus of the diagonal matrices `diag(χ(w_1), …, χ(w_n))`.

* `wtDiag w χ`: the point of `GL_n(k)` for a homomorphism `χ : ℤ^r → kˣ`; `kills_wtDiag`: it lies in `T`.
* `matrixIdentityIdeal_le_wtTorusIdeal`: if a subgroup `S ≤ GL_n(k)` contains these points, then `T` lies in the identity component of its closure.
* `exists_char_ne`: the characters separate the points of `ℤ^r`; `weightComponent_mem`: a stable subspace of `k^n` contains the part of each of its
  vectors in a weight space.
-/

open scoped Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (w : n → (Fin r → ℤ))

/-- The diagonal matrix `diag(χ(w_1), …, χ(w_n))`. -/
def wtDiag (χ : Multiplicative (Fin r → ℤ) →* kˣ) : Matrix.GeneralLinearGroup n k where
  val := Matrix.diagonal fun i => (χ (.ofAdd (w i)) : k)
  inv := Matrix.diagonal fun i => ((χ (.ofAdd (w i)))⁻¹ : kˣ)
  val_inv := by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp

@[simp] lemma coe_wtDiag (χ : Multiplicative (Fin r → ℤ) →* kˣ) :
    (wtDiag w χ : Matrix n n k) = Matrix.diagonal fun i => (χ (.ofAdd (w i)) : k) := rfl

lemma wtDiag_mulVec (χ : Multiplicative (Fin r → ℤ) →* kˣ) (v : n → k) :
    (wtDiag w χ : Matrix n n k) *ᵥ v = fun i => (χ (.ofAdd (w i)) : k) * v i := by
  funext i; rw [coe_wtDiag, Matrix.mulVec_diagonal]

/-- The points of the diagonal torus. -/
theorem kills_of_diagonal (g : Matrix.GeneralLinearGroup n k) (χ : Multiplicative (Fin r → ℤ) →* kˣ)
    (hg : (g : Matrix n n k) = Matrix.diagonal fun i => (χ (.ofAdd (w i)) : k)) :
    KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint g) := by
  let χ' : Multiplicative (DiagM.{u} r) →* kˣ := χ.comp (AddMonoidHom.toMultiplicative (AddEquiv.ulift : DiagM.{u} r ≃+ (Fin r → ℤ)).toAddMonoidHom)
  let φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k := (AddMonoidAlgebra.lift k k (DiagM.{u} r)) ((Units.coeHom k).comp χ')
  have hφ : ∀ v : DiagM.{u} r, φ (AddMonoidAlgebra.single v (1 : k)) = χ (.ofAdd v.down) := by
    intro v
    simp only [φ, AddMonoidAlgebra.lift_single, one_smul]; rfl
  let ψ : GLHopf k n →ₐ[k] k := φ.comp (wtBialgHom.{u} k w).toAlgHom
  have hψ : GLHopf.glPoint g = WithConv.toConv ψ := by
    apply (GLHopf.pointsEquiv k k n).injective
    rw [GLHopf.pointsEquiv_glPoint]
    ext a b
    rw [pointsEquiv_apply_entry]
    change _ = φ (wtBialgHom.{u} k w (glX k _ a b))
    rw [wtBialgHom_glX', hg]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, hφ, Matrix.diagonal_apply_eq]; rfl
    · rw [ite_eq_right hab, map_zero, Matrix.diagonal_apply_ne _ hab]
  intro f hf
  rw [hψ]
  change φ (wtBialgHom.{u} k w f) = 0
  rw [show wtBialgHom.{u} k w f = 0 from hf, map_zero]

lemma kills_wtDiag (χ : Multiplicative (Fin r → ℤ) →* kˣ) :
    KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint (wtDiag w χ)) := kills_of_diagonal w _ χ rfl

/-- A group of matrices which contains the points of the diagonal torus contains the torus in its identity component. -/
theorem matrixIdentityIdeal_le_wtTorusIdeal [IsAlgClosed k] (S : Subgroup (Matrix.GeneralLinearGroup n k)) (hS : ∀ χ, wtDiag w χ ∈ S) :
    matrixIdentityIdeal k n S ≤ wtTorusIdeal.{u} k w := by
  refine matrixIdentityIdeal_le_ker_of_bialgHom S (wtBialgHom.{u} k w) fun f hf => ?_
  by_contra hne
  have hne' : wtBialgHom.{u} k w f ≠ 0 := hne
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
  let ψ : GLHopf k n →ₐ[k] k := φ.comp (wtBialgHom.{u} k w).toAlgHom
  let g := GLHopf.pointsEquiv k k n (WithConv.toConv ψ)
  let c : Multiplicative (Fin r → ℤ) →* k :=
    { toFun := fun v => φ (AddMonoidAlgebra.single (ULift.up v.toAdd : DiagM.{u} r) (1 : k))
      map_one' := by
        change φ (AddMonoidAlgebra.single (0 : DiagM.{u} r) (1 : k)) = 1
        rw [← AddMonoidAlgebra.one_def, map_one]
      map_mul' := fun x y => by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]; rfl }
  let χ : Multiplicative (Fin r → ℤ) →* kˣ := c.toHomUnits
  have hg : g = wtDiag w χ := by
    ext a b
    rw [pointsEquiv_apply_entry]
    change φ (wtBialgHom.{u} k w (glX k _ a b)) = _
    rw [wtBialgHom_glX', coe_wtDiag]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]; rfl
    · rw [ite_eq_right hab, map_zero, Matrix.diagonal_apply_ne _ hab]
  have hmem : WithConv.toConv ψ ∈ matrixPoints k n S := ⟨g, hg ▸ hS χ, by simp [g]⟩
  exact hφ ((mem_vanishingIdeal_iff k _ _ f).1 hf _ hmem)

open Classical in
/-- The characters `ℤ^r → kˣ` separate the elements of `ℤ^r`. -/
theorem exists_char_ne [IsAlgClosed k] {x y : Fin r → ℤ} (h : x ≠ y) :
    ∃ χ : Multiplicative (Fin r → ℤ) →* kˣ, χ (.ofAdd x) ≠ χ (.ofAdd y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hinf : Infinite k := IsAlgClosed.instInfinite
  have hm : 0 < (x i - y i).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hi)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert (0 : k) (Polynomial.nthRootsFinset (x i - y i).natAbs (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset hm] at hs
  let s' : kˣ := Units.mk0 s hs.1
  let χ : Multiplicative (Fin r → ℤ) →* kˣ := (zpowersHom kˣ s').comp (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i))
  have hχ : ∀ v, χ (.ofAdd v) = s' ^ v i := fun v => rfl
  refine ⟨χ, fun h1 => hs.2 ?_⟩
  rw [hχ, hχ] at h1
  have h2 : s' ^ (x i - y i) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
  have h3 : s' ^ (x i - y i).natAbs = 1 := by
    rcases Int.natAbs_eq (x i - y i) with h | h
    · rw [h, zpow_natCast] at h2; exact h2
    · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at h2; exact h2
  exact congrArg Units.val h3

omit [DecidableEq n] in
/-- **Weight vectors in stable subspaces.** A subspace of `k^n` stable under the diagonal torus contains the component of each of its vectors in every
weight space. -/
theorem weightComponent_mem [IsAlgClosed k] (W : Submodule k (n → k)) (hW : ∀ χ : Multiplicative (Fin r → ℤ) →* kˣ, ∀ v ∈ W,
    (fun i => (χ (.ofAdd (w i)) : k) * v i) ∈ W) (x : Fin r → ℤ) (v : n → k) (hv : v ∈ W) : (fun i => if w i = x then v i else 0) ∈ W := by
  -- kill the other weights one at a time
  suffices h : ∀ s : Finset (Fin r → ℤ), x ∉ s → (∀ y ∈ s, y ≠ x) → ∃ c : (Fin r → ℤ) → k, c x = 1 ∧ (∀ y ∈ s, c y = 0) ∧
      ∀ v ∈ W, (fun i => c (w i) * v i) ∈ W by
    obtain ⟨c, h1, h2, h3⟩ := h ((Finset.univ.image w).erase x) (Finset.notMem_erase _ _) fun y hy => Finset.ne_of_mem_erase hy
    convert h3 v hv using 2 with i
    by_cases hi : w i = x
    · rw [ite_eq_left hi, hi, h1, one_mul]
    · rw [ite_eq_right hi, h2 _ (Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), zero_mul]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨fun _ => 1, rfl, by simp, fun v hv => by simpa using hv⟩
  | insert y s hy ih =>
    intro hx hne
    obtain ⟨c, h1, h2, h3⟩ := ih (fun h => hx (Finset.mem_insert_of_mem h)) fun z hz => hne z (Finset.mem_insert_of_mem hz)
    obtain ⟨χ, hχ⟩ := exists_char_ne (k := k) (hne y (Finset.mem_insert_self y s))
    let d : k := (χ (.ofAdd x) : k) - χ (.ofAdd y)
    have hd : d ≠ 0 := sub_ne_zero.2 fun h => hχ (Units.ext h).symm
    refine ⟨fun z => d⁻¹ * ((χ (.ofAdd z) : k) - χ (.ofAdd y)) * c z, by simp only [h1, mul_one]; exact inv_mul_cancel₀ hd, fun z hz => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · simp
      · simp [h2 z hz]
    · have h4 := W.smul_mem d⁻¹ (W.sub_mem (hW χ _ (h3 v hv)) (W.smul_mem (χ (.ofAdd y) : k) (h3 v hv)))
      convert h4 using 1
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

end GroupScheme
end AlgebraicGeometry
