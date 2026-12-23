/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.FlagParabolics
import AlgGroups.Structure.Tori.CocharImage

/-!
# Cocharacters of matrix groups in diagonal form, and `GL_n(k) ⊆ Sp_{2n}°(k)`

* `exists_eq_cocharOfWeightsWt`: a cocharacter of `G = GL_n / J` factoring through the diagonal
  weight torus `wtTorusIdeal w` (with `w` spanning `ℤ^r`) is `cocharOfWeightsWt y ν`,
  `ν_i = ⟨y, w_i⟩`, for some `y ∈ ℤ^r`.
* `exists_cocharConj_eq_spCochar`: every cocharacter of `Sp_{2n}°` is conjugate to
  such a diagonal cocharacter (`spCochar`).
* `exists_spPoint_fromBlocks`: for `Q, R` with `Rᵀ Q = 1`, the matrix `diag(Q, R)` is a `k`-point of
  `Sp_{2n}°` (products of transvections and diagonal matrices).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace FlagParabolics

open ClassicalForms

section Weights

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

omit [IsAlgClosed k] in
/-- A cocharacter is determined by its comorphism. -/
lemma eq_of_cocharAlg_eq {A : Type u} [CommRing A] [HopfAlgebra k A]
    {c c' : Cocharacter k (Spec[k] A)} (h : cocharAlg k c = cocharAlg k c') :
    c = c' := by
  apply Cocharacter.ext
  calc c.hom = Spec.mapMulEquiv (WithConv.toConv (cocharAlg k c)) := (mapMulEquiv_cocharAlg k _).symm
    _ = Spec.mapMulEquiv (WithConv.toConv (cocharAlg k c')) := by rw [h]
    _ = c'.hom := mapMulEquiv_cocharAlg k _

/-- A cocharacter of `GL_n / J` factoring through the diagonal torus with spanning weights `w` is
`diag(t^{⟨y, w_i⟩})` for some `y ∈ ℤ^r`. -/
theorem exists_eq_cocharOfWeightsWt {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w) (c : Cocharacter k (Spec[k] (GLHopf k n ⧸ J)))
    (hc : CocharFactorsThrough ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) c) :
    ∃ y : Fin r → ℤ,
      c = cocharOfWeightsWt y (fun i => ∑ l, y l * w i l) (fun _ => rfl) J hJ := by
  classical
  have hc' : CocharFactorsThrough (wtTorusIdeal.{u} k w) (cocharOfQuotient J c) := by
    intro a ha
    rw [cocharAlg_cocharOfQuotient]
    exact hc _ (Ideal.mem_map_of_mem _ ha)
  let ψ : AddMonoidAlgebra k (DiagM.{u} r) →ₐc[k] GmHopf k :=
    (cocharQuot (wtTorusIdeal.{u} k w) (cocharOfQuotient J c) hc').comp
      (wtTorusEquiv k hw).symm.toBialgHom
  have hψ : ∀ a : GLHopf k n, ψ (wtBialgHom.{u} k w a) = cocharAlg k c (Ideal.Quotient.mk J a) := by
    intro a
    rw [← cocharAlg_cocharOfQuotient, ← wtTorusEquiv_mk k hw a]
    change cocharQuot _ _ hc' ((wtTorusEquiv k hw).symm (wtTorusEquiv k hw _)) = _
    rw [BialgEquiv.symm_apply_apply]
    exact cocharQuot_mk _ _ hc' a
  have hgl : ∀ v : DiagM.{u} r, ∃ m : ℤ, ψ (AddMonoidAlgebra.single v (1 : k)) =
      AddMonoidAlgebra.single m (1 : k) := by
    intro v
    have h1 : IsGroupLikeElem k (ψ (AddMonoidAlgebra.single v (1 : k))) :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one v).map ψ
    obtain ⟨m, hm⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.1 h1
    exact ⟨m, hm.symm⟩
  choose m₀ hm using hgl
  have hm0 : m₀ 0 = 0 := by
    have h := hm 0
    rw [← AddMonoidAlgebra.one_def, map_one, AddMonoidAlgebra.one_def] at h
    exact (AddMonoidAlgebra.single_left_injective one_ne_zero h).symm
  have hma : ∀ u v, m₀ (u + v) = m₀ u + m₀ v := by
    intro u v
    have h := hm (u + v)
    rw [← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, hm, hm,
      AddMonoidAlgebra.single_mul_single] at h
    exact (AddMonoidAlgebra.single_left_injective (by simp) h).symm
  let mh : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => m₀ (ULift.up v), map_zero' := hm0, map_add' := fun u v => hma _ _ }
  refine ⟨fun l => mh (Pi.single l 1), ?_⟩
  have hms : ∀ v : Fin r → ℤ, mh v = ∑ l, mh (Pi.single l 1) * v l := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (Pi.single l (v l) : Fin r → ℤ) = v l • Pi.single l 1 by
      rw [← Pi.single_smul]; simp, map_zsmul, smul_eq_mul, mul_comm]
  refine eq_of_cocharAlg_eq ?_
  show cocharAlg k c = cocharAlg k (cocharOfWeightsWt (fun l => mh (Pi.single l 1))
      (fun i => ∑ l, mh (Pi.single l 1) * w i l) (fun _ => rfl) J hJ)
  · apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : ψ.toAlgHom = wtEvalAlgHom.{u} k (fun l => mh (Pi.single l 1)) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro v
        refine (hm v).trans ?_
        rw [wtEvalAlgHom, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        exact congrArg (fun m => AddMonoidAlgebra.single m (1 : k)) (hms v.down)
      · ext
    rw [cocharOfWeightsWt, cocharAlg_cocharRestrict, cocharAlg_cocharOfWeights, ← hψ]
    exact (AlgHom.congr_fun h1 _).trans
      (cocharBialgHom_eq_wtEval.{u} k (w := w) (fun l => mh (Pi.single l 1)) _ (fun _ => rfl) a).symm

end Weights

section Sp

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- The weights `(y, -y)` of `diag(t^y, t^{-y})` on `k^{n ⊕ n}`. -/
def spNu (y : Fin n → ℤ) : Fin n ⊕ Fin n → ℤ := Sum.elim y fun i => -y i

lemma spNu_eq_sum (y : Fin n → ℤ) : ∀ a, spNu y a = ∑ l, y l * spWeights n a l := by
  rintro (i | i) <;> simp [spNu, spWeights, ClassicalRoots.eps, Pi.single_apply]

/-- The cocharacter `diag(t^y, t^{-y})` of `Sp_{2n}°`. -/
noncomputable def spCochar (y : Fin n → ℤ) :
    Cocharacter k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k)) :=
  cocharOfWeightsWt (w := spWeights n) y (spNu y) (spNu_eq_sum y) (spConnIdeal (Fin n) k)
    (spConnIdeal_le_spTorusIdeal.{u} k n)

/-- Every cocharacter of `Sp_{2n}°` is conjugate to a diagonal one `diag(t^y, t^{-y})`. -/
theorem exists_cocharConj_eq_spCochar
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k))) :
    ∃ (g : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k))
      (y : Fin n → ℤ), cocharConj g c = spCochar y := by
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c (isMaxTorusIdeal_map_spTorusIdeal (k := k) (n := n))
  obtain ⟨y, hy⟩ := exists_eq_cocharOfWeightsWt (closure_spWeights n) (spConnIdeal (Fin n) k)
    (spConnIdeal_le_spTorusIdeal.{u} k n) (cocharConj g c) hg
  refine ⟨g, y, hy.trans ?_⟩
  have : (fun i => ∑ l, y l * spWeights n i l) = spNu y := funext fun a => (spNu_eq_sum y a).symm
  unfold spCochar
  congr 1

/-- The point of `Sp_{2n}°` with a given matrix. -/
lemma exists_spPoint_of_kills (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) k)
    (h : KillsIdeal k (GLHopf k (Fin n ⊕ Fin n)) (spConnIdeal (Fin n) k) (GLHopf.glPoint g)) :
    ∃ x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k),
      ptMat (spConnIdeal (Fin n) k) x = g := by
  refine ⟨WithConv.toConv (Ideal.Quotient.liftₐ (spConnIdeal (Fin n) k)
    (GLHopf.glPoint g).ofConv h), ?_⟩
  ext a b
  change (GLHopf.glPoint g).ofConv (glX k _ a b) = _
  rw [← pointsEquiv_apply_entry, GLHopf.pointsEquiv_glPoint]

/-- `diag(Q, R) ∈ Sp_{2n}°(k)` whenever `Rᵀ Q = 1`. -/
theorem exists_spPoint_fromBlocks (Q R : Matrix (Fin n) (Fin n) k) (hQR : Rᵀ * Q = 1) :
    ∃ x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k),
      ptMat (spConnIdeal (Fin n) k) x = Matrix.fromBlocks Q 0 0 R := by
  have hdet : Q.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hQR
    rw [Matrix.det_mul, h] at this
    simp at this
  suffices H : ∀ Q : Matrix (Fin n) (Fin n) k, Q.det ≠ 0 →
      ∃ (x : WithConv ((GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) (R : _),
        Rᵀ * Q = 1 ∧
      ptMat (spConnIdeal (Fin n) k) x = Matrix.fromBlocks Q 0 0 R by
    obtain ⟨x, R', h1, h2⟩ := H Q hdet
    refine ⟨x, ?_⟩
    have : R'ᵀ = Rᵀ := left_inv_eq_right_inv h1 (mul_eq_one_comm.1 hQR)
    rw [h2, Matrix.transpose_injective this]
  intro Q hQ
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun Q => ∃ (x : WithConv ((GLHopf k
    (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k) →ₐ[k] k)) (R : _), Rᵀ * Q = 1 ∧
      ptMat (spConnIdeal (Fin n) k) x = Matrix.fromBlocks Q 0 0 R) Q hQ ?_ ?_ ?_
  · intro D hD
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
    let u : Fin n → kˣ := fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i))
    obtain ⟨x, hx⟩ := exists_spPoint_of_kills (k := k) (spTorusDiag u) (by
      intro f hf
      exact kills_wtTorusIdeal_of_diagonal (spTorusDiag u)
        (fun a b hab => by rw [coe_spTorusDiag, Matrix.diagonal_apply_ne _ hab])
        (fun i => by simp [spDiag]) f (spConnIdeal_le_spTorusIdeal.{u} k n hf))
    refine ⟨x, Matrix.diagonal fun i => (D i)⁻¹, ?_, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hD i (Finset.mem_univ i))
    · rw [hx, coe_spTorusDiag, Matrix.fromBlocks_diagonal]
      rfl
  · intro t
    obtain ⟨i, j, hij, c⟩ := t
    have hs : (Matrix.single i j (1 : k)) * Matrix.single i j 1 = 0 := by
      simp [Matrix.single_mul_single_of_ne, hij.symm]
    have hs' : (Matrix.single j i (1 : k)) * Matrix.single j i 1 = 0 := by
      simp [Matrix.single_mul_single_of_ne, hij]
    have h2 : spMat (Matrix.single i j (1 : k)) 0 0 * spMat (Matrix.single i j (1 : k)) 0 0 = 0 := by
      simp [spMat, Matrix.fromBlocks_multiply, hs, hs']
    obtain ⟨x, hx⟩ := exists_spPoint_of_kills (k := k) (rootElem _ h2 c) (fun f hf =>
      rootElem_kills_spConnIdeal (isSpMat_spMat _ _ _ (by simp) (by simp)) h2 c hf)
    refine ⟨x, 1 - c • Matrix.single j i 1, ?_, ?_⟩
    · simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, sub_mul, mul_add,
        Matrix.single_mul_single_of_ne, hij.symm]
    · rw [hx, coe_rootElem, spMat, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add]
      simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, sub_eq_add_neg]
  · rintro A B - - ⟨x, R, h1, h2⟩ ⟨y, S, h3, h4⟩
    refine ⟨x * y, R * S, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, h1, Matrix.one_mul, h3]
    · have hm : ptMat (spConnIdeal (Fin n) k) (x * y) = ptMat _ x * ptMat _ y := by
        have h := map_mul (GLHopf.pointsEquiv k k (Fin n ⊕ Fin n))
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (spConnIdeal (Fin n) k)) x)
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (spConnIdeal (Fin n) k)) y)
        rw [← map_mul] at h
        exact congrArg Units.val h
      rw [hm, h2, h4, Matrix.fromBlocks_multiply]
      simp

end Sp

end FlagParabolics
end GroupScheme
end AlgebraicGeometry
