/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.MatrixGroup.AdMatrix
import ReductiveReps.ComodulePoints
import ReductiveReps.SL2.Restricted

/-!
# Comodules for `SL_n`, and homomorphisms from `SL₂`

* `Comodule.lact ρ`: the action of the Lie algebra of point derivations on a comodule `ρ`, with its `p`-map (`lact_pow`) and conjugation (`lact_conj`).
* `Comodule.exists_isGrading`: a comodule for the coordinate algebra of `𝔾ₘ` is graded.
* `SLHopf.pt g`, `SLHopf.der x`: the point of `SL_n` with matrix `g`, and the point derivation with matrix `x`.
* `SLHopf.exists_cochar`: the cocharacter `t ↦ M diag(t ^ r) M⁻¹` of `SL_n`.
* `Comodule.slAct ρ`: a comodule for `SL_n` has compatible actions of `SL_n(k)` and `sl_n`, in the sense of `SL2Restricted.SLAct`.
* `Comodule.slRep ρ`: the action of the group `SL_n(k)` of matrices on a comodule `ρ`.
* `SLHopf.isDomain`: the coordinate ring of `SL_n` is a domain.
* `SL2Hom.ptHom τ`: a homomorphism `τ` from `SL₂`, as a homomorphism on the group of matrices.
* `exists_cocharacter`: a homomorphism from `𝔾ₘ`, given by a homomorphism of Hopf algebras, is a cocharacter.
-/

universe u

open TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation SL2Restricted

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Comodule

section general
variable {k A V : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]

theorem ac_add (ρ : Comodule k A V) (f g : A →ₗ[k] k) : ρ.ac (f + g) = ρ.ac f + ρ.ac g := by
  rw [ac, ac, ac, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]

/-- The action of linear functionals, as a linear map. -/
noncomputable def acL (ρ : Comodule k A V) : (A →ₗ[k] k) →ₗ[k] Module.End k V where
  toFun := ρ.ac
  map_add' := ρ.ac_add
  map_smul' := ρ.ac_smul

theorem ac_mul' (ρ : Comodule k A V) (X Y : WithConv (A →ₗ[k] k)) : ρ.ac (X * Y).ofConv = ρ.ac X.ofConv * ρ.ac Y.ofConv := ρ.ac_mul X.ofConv Y.ofConv

theorem ac_pow (ρ : Comodule k A V) (X : WithConv (A →ₗ[k] k)) (n : ℕ) : ρ.ac (X ^ n).ofConv = ρ.ac X.ofConv ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ρ.ac_counit
  | succ n ih => rw [pow_succ, ac_mul', ih, pow_succ]

/-- The action of the Lie algebra. -/
noncomputable def lact (ρ : Comodule k A V) : PointDerivation k A →ₗ⁅k⁆ Module.End k V where
  toFun D := ρ.ac D.toLinearMap
  map_add' D E := ρ.ac_add _ _
  map_smul' c D := ρ.ac_smul _ _
  map_lie' {D E} := by
    rw [Ring.lie_def]
    change ρ.acL (toConvDual D * toConvDual E - toConvDual E * toConvDual D).ofConv = _
    rw [WithConv.ofConv_sub, map_sub]
    exact congrArg₂ _ (ρ.ac_mul' _ _) (ρ.ac_mul' _ _)

theorem lact_pow (ρ : Comodule k A V) (p : ℕ) [Fact p.Prime] [CharP k p] (D : PointDerivation k A) : ρ.lact D ^ p = ρ.lact (pPow p D) :=
  (ρ.ac_pow (toConvDual D) p).symm

theorem lact_conj (ρ : Comodule k A V) (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) : ρ.lact (Ad g D) * ρ.rep g = ρ.rep g * ρ.lact D := by
  have h1 : ρ.lact (Ad g D) = ρ.rep g * ρ.lact D * ρ.rep g⁻¹ := by
    change ρ.ac (toConvDual (Ad g D)).ofConv = _
    rw [toConvDual_Ad, ac_mul', ac_mul']; rfl
  rw [h1, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem rep_push {B : Type u} [CommRing B] [HopfAlgebra k B] (ρ : Comodule k A V) (π : A →ₐc[k] B) (g : WithConv (B →ₐ[k] k)) :
    (ρ.push π).rep g = ρ.rep (pointsComap π g) := LinearMap.ext fun v => by
  rw [rep_eq, push_coact, rep_eq, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl

/-- A comodule for `𝔾ₘ` is graded. -/
theorem exists_isGrading [FiniteDimensional k V] (ρ : Comodule k (GmHopf k) V) :
    ∃ P, IsGrading (fun t => ρ.rep (WithConv.toConv (GmHopf.evalUnit k t))) P := by
  classical
  have hact : ∀ (t : kˣ) {n : ℤ} {v : V}, v ∈ weightSpace ρ n → ρ.rep (WithConv.toConv (GmHopf.evalUnit k t)) v = ((t ^ n : kˣ) : k) • v := fun t n v hv => by
    rw [rep_eq, hv, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    congr 1
    exact GmHopf.evalUnit_T k t n
  refine ⟨weightProj ρ, ?_, fun t n => LinearMap.ext fun v => hact t (weightProj_mem_weightSpace ρ n v), fun t n => LinearMap.ext fun v => ?_⟩
  · let b := Module.finBasis k V
    let S : Finset ℤ := Finset.univ.biUnion fun i => (weightProj_finite_support ρ (b i)).toFinset
    have hS : ∀ i, ∀ n ∉ S, weightProj ρ n (b i) = 0 := fun i n hn => by
      by_contra h
      exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)
    refine ⟨S, fun n hn => b.ext fun i => by rw [hS i n hn]; rfl, b.ext fun i => ?_⟩
    obtain ⟨s, hs⟩ := sum_weightProj_eq ρ (b i)
    rw [LinearMap.sum_apply]
    refine Eq.trans ((Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun n _ hn => hS i n hn).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := S)) fun n _ hn => ?_).symm) hs
    -- the component of degree `n` of `∑ s`
    conv_lhs => rw [← hs]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm => weightProj_eq_zero_of_mem_ne ρ (by rintro rfl; exact hn hm) (weightProj_mem_weightSpace ρ m _)
  · obtain ⟨s, hs⟩ := sum_weightProj_eq ρ v
    rw [mul_apply_eq_comp, LinearMap.smul_apply]
    conv_lhs => rw [← hs]
    conv_rhs => rw [← hs]
    rw [map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hact t (weightProj_mem_weightSpace ρ m v), map_smul]
    by_cases h : m = n
    · rw [h]
    · rw [weightProj_eq_zero_of_mem_ne ρ h (weightProj_mem_weightSpace ρ m v), smul_zero, smul_zero]

end general

end Comodule

/-! ### The Lie algebra of `SL_n` -/

section SL
variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SLHopf

variable (k ι) in
/-- The homomorphism `k[GL_n] → k[SL_n]`. -/
noncomputable def mk : GLHopf k ι →ₐc[k] SLHopf k ι := Bialgebra.Quotient.mkBialgHom (slIdeal k ι)

theorem mk_surjective : Function.Surjective (mk k ι) := Ideal.Quotient.mk_surjective

theorem algHom_ext {T : Type*} [CommRing T] [Algebra k T] {f g : SLHopf k ι →ₐ[k] T} (h : ∀ i j, f (mk k ι (glX k ι i j)) = g (mk k ι (glX k ι i j))) : f = g :=
  Ideal.Quotient.algHom_ext _ (glHopf_algHom_ext k ι h)

/-- The point of `SL_n` with a given matrix. -/
noncomputable def pt {T : Type u} [CommRing T] [Algebra k T] (g : Matrix.SpecialLinearGroup ι T) : WithConv (SLHopf k ι →ₐ[k] T) := (SLHopf.pointsEquiv k T ι).symm g

theorem pt_glX {T : Type u} [CommRing T] [Algebra k T] (g : Matrix.SpecialLinearGroup ι T) (i j : ι) : (pt (k := k) g).ofConv (mk k ι (glX k ι i j)) = g.1 i j :=
  congrArg (fun g : Matrix.SpecialLinearGroup ι T => g.1 i j) ((SLHopf.pointsEquiv k T ι).apply_symm_apply g)

/-- The matrix of a point derivation of `SL_n`. -/
noncomputable def derMat (D : PointDerivation k (SLHopf k ι)) : Matrix ι ι k := glToMatrix (PointDerivation.map (mk k ι) D)

theorem derMat_injective : Function.Injective (derMat (k := k) (ι := ι)) := fun D E h => by
  have h1 := glToMatrix_injective h
  ext a
  obtain ⟨b, rfl⟩ := mk_surjective a
  exact congrArg (fun F => F b) h1

open LieAlgebra.SpecialLinear in
/-- The point derivation of `SL_n` with matrix `x`. -/
noncomputable def der₀ (x : sl ι k) : PointDerivation k (SLHopf k ι) :=
  ofDualAlgHom (pt (dualOneAddSLMatrix k ⟨x.1, x.2⟩)).ofConv (by
    refine algHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, pt_glX]
    refine Eq.trans ?_ (counit_map_glX (mk k ι) i j).symm
    change TrivSqZeroExt.fst ((1 + x.1.map (TrivSqZeroExt.inr (R := k) (M := k))) i j) = _
    by_cases hij : i = j <;> simp [hij])

open LieAlgebra.SpecialLinear in
theorem derMat_der₀ (x : sl ι k) : derMat (der₀ x) = x.1 := by
  ext i j
  change TrivSqZeroExt.snd ((pt (k := k) (dualOneAddSLMatrix k ⟨x.1, x.2⟩)).ofConv (mk k ι (glX k ι i j))) = _
  rw [pt_glX]
  change TrivSqZeroExt.snd ((1 + x.1.map (TrivSqZeroExt.inr (R := k) (M := k))) i j) = _
  by_cases hij : i = j <;> simp [hij]

theorem derMat_add (D E : PointDerivation k (SLHopf k ι)) : derMat (D + E) = derMat D + derMat E := by ext i j; rfl

theorem derMat_smul (c : k) (D : PointDerivation k (SLHopf k ι)) : derMat (c • D) = c • derMat D := by ext i j; rfl

theorem derMat_pPow (p : ℕ) [Fact p.Prime] [CharP k p] (D : PointDerivation k (SLHopf k ι)) : derMat (pPow p D) = derMat D ^ p := by
  rw [derMat, PointDerivation.map_pPow]; exact glLieEquiv_pPow p _

theorem derMat_lie (D E : PointDerivation k (SLHopf k ι)) : derMat ⁅D, E⁆ = derMat D * derMat E - derMat E * derMat D := by
  rw [derMat, PointDerivation.map_lie, glToMatrix_lie]; rfl

open LieAlgebra.SpecialLinear in
/-- The Lie algebra `sl_n` acts by point derivations. -/
noncomputable def der : sl ι k →ₗ⁅k⁆ PointDerivation k (SLHopf k ι) where
  toFun := der₀
  map_add' x y := derMat_injective (by
    rw [derMat_add, derMat_der₀, derMat_der₀, derMat_der₀]; rfl)
  map_smul' c x := derMat_injective (by
    rw [RingHom.id_apply, derMat_smul, derMat_der₀, derMat_der₀]; rfl)
  map_lie' {x y} := derMat_injective (by rw [derMat_der₀, derMat_lie, derMat_der₀, derMat_der₀]; rfl)

theorem derMat_der (x : LieAlgebra.SpecialLinear.sl ι k) : derMat (der x) = x.1 := derMat_der₀ x

theorem ptMatrix_pt (g : Matrix.SpecialLinearGroup ι k) : ptMatrix (mk k ι) (pt g) = g.1 := by
  ext i j; exact pt_glX g i j

/-- The cocharacter `t ↦ M diag(t ^ r) M⁻¹` of `SL_n`. -/
theorem exists_cochar (r : ι → ℤ) (hr : ∑ i, r i = 0) (M M' : Matrix ι ι k) (h : M * M' = 1) (h' : M' * M = 1) :
    ∃ c : SLHopf k ι →ₐc[k] GmHopf k, ∀ t : kˣ, pointsComap c (WithConv.toConv (GmHopf.evalUnit k t)) = pt (conjSL M M' h h' (diagSL r hr t)) := by
  let C := algebraMap k (GmHopf k)
  let N : Matrix ι ι (GmHopf k) := M.map C * Matrix.diagonal (fun i => LaurentPolynomial.T (r i)) * M'.map C
  have hN : ∀ i j, N i j = ∑ l, C (M i l) * LaurentPolynomial.T (r l) * C (M' l j) := fun i j => by
    change (M.map C * Matrix.diagonal (fun i => (LaurentPolynomial.T (r i) : GmHopf k)) * M'.map C : Matrix ι ι (GmHopf k)) i j = _
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_diagonal]; rfl
  have hprod : ∀ s : Finset ι, ∏ i ∈ s, (LaurentPolynomial.T (r i) : GmHopf k) = LaurentPolynomial.T (∑ i ∈ s, r i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, LaurentPolynomial.T_add, ih]
  have hdet : N.det = 1 := by
    have h1 : M.map C * M'.map C = 1 := by rw [← Matrix.map_mul, h]; simp
    have h2 : M'.map C * M.map C = 1 := by rw [← Matrix.map_mul, h']; simp
    rw [Matrix.det_conj_of_mul_eq_one h1 h2, Matrix.det_diagonal, hprod, hr, LaurentPolynomial.T_zero]
  let F : SLHopf k ι →ₐ[k] GmHopf k := (pt ⟨N, hdet⟩).ofConv
  have hF : ∀ i j, F (mk k ι (glX k ι i j)) = N i j := fun i j => pt_glX _ i j
  have hT : ∀ n : ℤ, Coalgebra.comul (R := k) (LaurentPolynomial.T n : GmHopf k) = LaurentPolynomial.T n ⊗ₜ LaurentPolynomial.T n := LaurentPolynomial.comul_T
  have hT' : ∀ n : ℤ, Coalgebra.counit (R := k) (LaurentPolynomial.T n : GmHopf k) = 1 := LaurentPolynomial.counit_T
  have hMM : ∀ a b, ∑ l, M' a l * M l b = if a = b then 1 else 0 := fun a b => by
    rw [← Matrix.mul_apply, h', Matrix.one_apply]
  have hsm : ∀ i l j, C (M i l) * LaurentPolynomial.T (r l) * C (M' l j) = (M i l * M' l j) • (LaurentPolynomial.T (r l) : GmHopf k) := fun i l j => by
    rw [Algebra.smul_def, map_mul]; ring
  let c : SLHopf k ι →ₐc[k] GmHopf k := BialgHom.ofAlgHom F
    (by
      refine algHom_ext fun i j => ?_
      refine Eq.trans ?_ (counit_map_glX (mk k ι) i j).symm
      change Coalgebra.counit (R := k) (F (mk k ι (glX k ι i j))) = _
      rw [hF, hN, map_sum]
      simp only [hsm, map_smul, hT', smul_eq_mul, mul_one]
      rw [← Matrix.mul_apply, h, Matrix.one_apply])
    (by
      refine algHom_ext fun i j => ?_
      change TensorProduct.map F.toLinearMap F.toLinearMap (Coalgebra.comul (R := k) (mk k ι (glX k ι i j))) = Coalgebra.comul (R := k) (F (mk k ι (glX k ι i j)))
      rw [comul_map_glX, map_sum, hF, hN, map_sum]
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hF, hN, hsm, map_smul, hT, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.smul_tmul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h3 : ∀ b, ∑ l, (M i b * M' b l * (M l a * M' a j)) • ((LaurentPolynomial.T (r b) : GmHopf k) ⊗ₜ[k] (LaurentPolynomial.T (r a) : GmHopf k)) =
          (M i b * (if b = a then 1 else 0) * M' a j) • ((LaurentPolynomial.T (r b) : GmHopf k) ⊗ₜ[k] (LaurentPolynomial.T (r a) : GmHopf k)) := fun b => by
        rw [← Finset.sum_smul, ← hMM, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun b _ => h3 b).trans ?_
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
      simp)
  refine ⟨c, fun t => WithConv.ofConv_injective (algHom_ext fun i j => ?_)⟩
  rw [pt_glX]
  change GmHopf.evalUnit k t (F (mk k ι (glX k ι i j))) = (M * Matrix.diagonal (fun i => ((t ^ r i : kˣ) : k)) * M' : Matrix ι ι k) i j
  rw [hF, hN, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hsm, map_smul, GmHopf.evalUnit_T, Matrix.mul_diagonal, smul_eq_mul]; ring

end SLHopf

open SLHopf in
/-- **The actions of `SL_n(k)` and `sl_n` on a comodule.** -/
noncomputable def Comodule.slAct {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : Comodule k (SLHopf k ι) V) :
    SLAct (k := k) p ι V where
  G := ρ.rep.comp (SLHopf.pointsEquiv k k ι).symm.toMonoidHom
  L := ρ.lact.comp der
  conj g x y hxy := by
    have h1 : Ad (pt (k := k) g) (der x) = der y := derMat_injective (by
      rw [derMat, glToMatrix_map_Ad, ptMatrix_pt]
      change g.1 * derMat (der x) * g.1⁻¹ = _
      have hu : IsUnit g.1.det := by rw [g.2]; exact isUnit_one
      rw [derMat_der, derMat_der, ← hxy, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one])
    have h2 := ρ.lact_conj (pt (k := k) g) (der x)
    rw [h1] at h2; exact h2
  pow x y hxy := by
    refine (ρ.lact_pow p (der x)).trans (congrArg ρ.lact (derMat_injective ?_))
    exact (derMat_pPow p _).trans ((congrArg (· ^ p) (derMat_der x)).trans (hxy.symm.trans (derMat_der y).symm))
  grading_conj r hr M M' h h' := by
    obtain ⟨c, hc⟩ := exists_cochar r hr M M' h h'
    obtain ⟨P, hP⟩ := (ρ.push c).exists_isGrading
    simp only [Comodule.rep_push, hc] at hP
    exact ⟨P, hP⟩

end SL

section Homomorphisms
open Matrix Polynomial

section General
variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type u} [AddCommGroup V] [Module k V]

/-- The action of `SL_n(k)` on a comodule. -/
noncomputable def Comodule.slRep (ρ : Comodule k (SLHopf k ι) V) : SpecialLinearGroup ι k →* Module.End k V := ρ.rep.comp (SLHopf.pointsEquiv k k ι).symm.toMonoidHom

theorem Comodule.slRep_apply (ρ : Comodule k (SLHopf k ι) V) (g : SpecialLinearGroup ι k) : ρ.slRep g = ρ.rep (SLHopf.pt g) := rfl

/-- Matrix coefficients. -/
theorem Comodule.exists_coeff {A : Type u} [CommRing A] [HopfAlgebra k A] (ρ : Comodule k A V) (f : Module.Dual k V) (v : V) : ∃ c : A, ∀ φ : A →ₗ[k] k, f (ρ.ac φ v) = φ c := by
  refine ⟨TensorProduct.lid k A (f.rTensor A (ρ.coact v)), fun φ => ?_⟩
  change f (TensorProduct.rid k V (φ.lTensor V (ρ.coact v))) = _
  generalize ρ.coact v = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end General

/-- The coordinate ring of `SL_n` is a domain. -/
theorem SLHopf.isDomain {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) : IsDomain (SLHopf k (Fin n)) := by
  -- the retraction `g ↦ diag(det g⁻¹, 1, …, 1) g`
  let i₀ : Fin n := ⟨0, hn⟩
  let R := GLHopf k (Fin n)
  let G : Matrix (Fin n) (Fin n) R := of fun i j => glX k (Fin n) i j
  let π : R →ₐ[k] SLHopf k (Fin n) := (SLHopf.mk k (Fin n) : R →ₐ[k] _)
  have hπ : G.map π = (SLHopf.pointsEquiv k (SLHopf k (Fin n)) (Fin n) (WithConv.toConv (AlgHom.id k _))).1 := by ext i j; rfl
  have hGu : IsUnit G.det := by
    have : G = ((GLHopf.pointsEquiv k R (Fin n) (WithConv.toConv (AlgHom.id k R)) : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) := by ext i j; rfl
    rw [this]; exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
  obtain ⟨d, hd⟩ := hGu
  let M : Matrix (Fin n) (Fin n) R := diagonal (Function.update 1 i₀ (↑d⁻¹ : R)) * G
  have hM : M.det = 1 := by
    rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _), ← hd]; simp
  let φ : SLHopf k (Fin n) →ₐ[k] R := (SLHopf.pt ⟨M, hM⟩).ofConv
  have hπd : π (↑d⁻¹ : R) = 1 := by
    have h1 : π (d : R) = 1 := by
      rw [hd, ← AlgHom.coe_toRingHom, RingHom.map_det]
      exact (congrArg det hπ).trans (SLHopf.pointsEquiv k (SLHopf k (Fin n)) (Fin n) (WithConv.toConv (AlgHom.id k _))).2
    have h2 : π (↑d⁻¹ : R) * π (d : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rwa [h1, mul_one] at h2
  have hc : π.comp φ = AlgHom.id k _ := SLHopf.algHom_ext fun i j => by
    refine (congrArg π (SLHopf.pt_glX (k := k) ⟨M, hM⟩ i j)).trans ?_
    change π (M i j) = SLHopf.mk k (Fin n) (glX k (Fin n) i j)
    have hMij : M i j = Function.update (1 : Fin n → R) i₀ (↑d⁻¹ : R) i * glX k (Fin n) i j := diagonal_mul _ _ _ _
    rw [hMij, map_mul]
    by_cases h : i = i₀
    · subst h; rw [Function.update_self, hπd, one_mul]; rfl
    · rw [Function.update_of_ne h, Pi.one_apply, map_one, one_mul]; rfl
  have : IsDomain R := GroupScheme.isDomain_glHopf k n
  exact Function.Injective.isDomain φ.toRingHom fun a b h => by
    have := congrArg π h
    exact (AlgHom.congr_fun hc a).symm.trans (this.trans (AlgHom.congr_fun hc b))

namespace SL2Hom

section points
variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The homomorphism of groups which is given by a homomorphism from `SL₂`. -/
noncomputable def ptHom (τ : C →ₐc[k] SLHopf k (Fin 2)) : SpecialLinearGroup (Fin 2) k →* WithConv (C →ₐ[k] k) :=
  (kPointsPullHom τ).comp (SLHopf.pointsEquiv k k (Fin 2)).symm.toMonoidHom

end points

end SL2Hom

section points
variable {k : Type u} [Field k] {A B R : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing R] [HopfAlgebra k R]

/-- A homomorphism to `𝔾ₘ` of Hopf algebras is a cocharacter. -/
theorem exists_cocharacter (f : A →ₐc[k] GmHopf k) : ∃ c : Cocharacter k (Spec[k] A), ∀ t : kˣ,
    cocharEval (k := k) c t = kPointsPullHom f (WithConv.toConv (GmHopf.evalUnit k t)) := by
  let c : Cocharacter k (Spec[k] A) := ⟨hopfSpecHom k (CommHopfAlgCat.ofHom f)⟩
  have hcb : cocharBialgHom c = f := by
    change (hopfSpecPreimage k (hopfSpecHom k (CommHopfAlgCat.ofHom f))).hom = f
    rw [hopfSpecPreimage_map]; rfl
  refine ⟨c, fun t => WithConv.ofConv_injective (AlgHom.ext fun a => ?_)⟩
  change laurentEvalT (k := k) k t (cocharAlg k c a) = GmHopf.evalUnit k t (f a)
  rw [← cocharBialgHom_toAlgHom, hcb]
  change laurentEvalT (k := k) k t (f a) = _
  congr 1
  refine GmHopf.algHom_ext k ?_
  rw [GmHopf.evalUnit_T, show (LaurentPolynomial.T 1 : GmHopf k) = AddMonoidAlgebra.single (1 : ℤ) (1 : k) from rfl, laurentEvalT_single, zpow_one, zpow_one, smul_eq_mul, mul_one]

end points

end Homomorphisms

end GroupScheme
end AlgebraicGeometry
