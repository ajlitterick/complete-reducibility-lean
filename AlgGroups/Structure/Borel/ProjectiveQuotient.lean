/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.BorelSubgroups

/-!
# Closed orbits in projective space for Borel subgroups

A Borel subgroup as the stabiliser of a line with closed orbit in projective space, projective space over an affine base, and the action of `GL` on it.
Used for the covering theorem in `AlgGroups.Structure.Borel.CoveringTheorem`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ## Projective Quotients, the Covering Theorem, and Semisimple Elements in Tori -/

section CoveringTheoremAndSemisimpleInTorus

open scoped HomogeneousIdeal

attribute [local instance] instGradedAlgebraMvPolynomialHomogeneous

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
lemma weight_one_eq_sum {m : ℕ} (mon : Fin m →₀ ℕ) :
    Finsupp.weight (1 : Fin m → ℕ) mon = ∑ i : Fin m, mon i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

omit [IsAlgClosed k] in
private lemma algHom_comp_aeval {R S T σ : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) (v : σ → S) (f : MvPolynomial σ R) :
    φ (MvPolynomial.aeval v f) = MvPolynomial.aeval (φ ∘ v) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [AlgHom.commutes]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Any projective Zariski-closed cone `Z ⊆ (Fin m → k)` is cut out by a set of **homogeneous**
polynomials of degree `≥ 1` (each vanishing at `0`). -/
lemma isProjectiveClosed_exists_homogeneous {m : ℕ} {Z : Set (Fin m → k)}
    (hZ : IsProjectiveClosed Z) :
    ∃ F : Set (MvPolynomial (Fin m) k),
      (∀ f ∈ F, ∃ d ≥ 1, f.IsHomogeneous d) ∧
      ∀ v : Fin m → k, v ≠ 0 → (v ∈ Z ↔ ∀ f ∈ F, MvPolynomial.eval v f = 0) := by
  classical
  obtain ⟨F₀, hF₀⟩ := hZ.exists_polys
  have heval_smul : ∀ (d : ℕ) (g : MvPolynomial (Fin m) k), g.IsHomogeneous d →
      ∀ (c : k) (v : Fin m → k), MvPolynomial.eval (c • v) g = c ^ d * MvPolynomial.eval v g := by
    intro d g hg c v
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun mon hmon => ?_
    have hdeg : ∑ i : Fin m, mon i = d := by
      rw [← weight_one_eq_sum]; exact hg (MvPolynomial.mem_support_iff.mp hmon)
    have hprod : (∏ i : Fin m, (c • v) i ^ mon i) = c ^ d * ∏ i : Fin m, v i ^ mon i := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  have hcomp_zero : ∀ f ∈ F₀, ∀ v ∈ Z, ∀ d : ℕ,
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) = 0 := by
    intro f hf v hv d
    let P : Polynomial k :=
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent i f)) * Polynomial.X ^ i
    have hP_eval : ∀ c : k, c ≠ 0 → P.eval c = 0 := by
      intro c hc
      have hcv : c • v ∈ Z := hZ.smul_mem c hc v hv
      have h0 : MvPolynomial.eval (c • v) f = 0 := (hF₀ (c • v) (hZ.ne_zero _ hcv)).mp hcv f hf
      have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
        (MvPolynomial.sum_homogeneousComponent f).symm
      rw [hsum, map_sum] at h0
      have hP_eq : P.eval c =
          ∑ i ∈ Finset.range (f.totalDegree + 1),
            MvPolynomial.eval (c • v) (MvPolynomial.homogeneousComponent i f) := by
        change (Polynomial.evalRingHom c) P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heval_smul i _ (MvPolynomial.homogeneousComponent_isHomogeneous i f) c v, mul_comm]
      rw [hP_eq, h0]
    have hP_zero : P = 0 := by
      by_contra hPne
      have hinf : ({ c : k | c ≠ 0 }).Infinite := by
        have hEq : ({ c : k | c ≠ 0 } : Set k) = Set.univ \ {0} := by ext x; simp
        rw [hEq]
        exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))
      have hsub : { c : k | c ≠ 0 } ⊆ (P.roots.toFinset : Set k) := fun c hc => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        exact hP_eval c hc
      exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
    by_cases hd : d ≤ f.totalDegree
    · have hcoeff : P.coeff d = MvPolynomial.eval v (MvPolynomial.homogeneousComponent d f) := by
        change (Polynomial.lcoeff k d) P = _
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hid; simp [hid.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
    · have h0 : MvPolynomial.homogeneousComponent d f = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero d f (by omega)
      rw [h0, map_zero]
  let F : Set (MvPolynomial (Fin m) k) :=
    { g | ∃ f ∈ F₀, ∃ d ≥ 1, g = MvPolynomial.homogeneousComponent d f }
  refine ⟨F, ?_, ?_⟩
  · rintro _ ⟨f, _, d, hd, rfl⟩
    exact ⟨d, hd, MvPolynomial.homogeneousComponent_isHomogeneous d f⟩
  · intro v hv
    constructor
    · rintro hvZ _ ⟨f, hf, d, _, rfl⟩
      exact hcomp_zero f hf v hvZ d
    · intro hall
      rw [hF₀ v hv]
      intro f hf
      obtain ⟨v₀, hv₀⟩ := hZ.nonempty
      have h0_deg0 : MvPolynomial.homogeneousComponent 0 f = 0 := by
        have hv0 := hcomp_zero f hf v₀ hv₀ 0
        have heq : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (f.coeff 0) := by
          ext mon
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
          by_cases hm : mon = 0
          · subst hm; simp
          · have hdeg_ne : mon.degree ≠ 0 := by
              intro hd0
              have hsum0 : ∑ i : Fin m, mon i = 0 := by
                change mon.sum (fun _ n => n) = 0 at hd0
                rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd0
              apply hm; ext i
              exact Nat.eq_zero_of_le_zero (by
                rw [← hsum0]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            simp [hdeg_ne, hm]
        rw [heq, MvPolynomial.eval_C] at hv0
        rw [heq, hv0, map_zero]
      have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent i f :=
        (MvPolynomial.sum_homogeneousComponent f).symm
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; rw [h0_deg0, map_zero]
      · exact hall _ ⟨f, hf, i, Nat.pos_of_ne_zero hi, rfl⟩

/-- Tensor product of two finite-dimensional coordinate comodules `ρ₁` on `Fin m₁ → k` and `ρ₂` on
`Fin m₂ → k`, indexed on `Fin (m₁ * m₂) → k` via `finProdFinEquiv`. -/
noncomputable def tensorComoduleFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k)) :
    Comodule k A (Fin (m₁ * m₂) → k) :=
  let M : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) A := Matrix.of fun p q =>
    ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
  comoduleOfMatrix M
    (fun p q => by
      dsimp only [M, Matrix.of_apply]
      set a := finProdFinEquiv.symm p
      set b := finProdFinEquiv.symm q
      rw [Bialgebra.counit_mul, ρ₁.counit_matrixCoeff, ρ₂.counit_matrixCoeff]
      by_cases hpq : p = q
      · subst hpq; simp [a, b]
      · have hab : a ≠ b := fun h => hpq (finProdFinEquiv.symm.injective h)
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
          simp [hpq, h2]
        · simp [hpq, h1])
    (fun p q => by
      set a := finProdFinEquiv.symm p
      set b := finProdFinEquiv.symm q
      have hsum : (∑ y : Fin m₁, ∑ x : Fin m₂,
          (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 y ⊗ₜ[k]
            ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) y b.1) *
          (ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 x ⊗ₜ[k]
            ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) x b.2)) =
          ∑ r : Fin (m₁ * m₂), (M p r ⊗ₜ[k] M r q) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        simp only [M, Matrix.of_apply, Equiv.symm_apply_apply,
          Algebra.TensorProduct.tmul_mul_tmul, a, b]
      rw [← hsum]
      dsimp only [M, Matrix.of_apply]
      rw [Bialgebra.comul_mul, ρ₁.comul_matrixCoeff, ρ₂.comul_matrixCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum])

/-- Kronecker product of two coordinate vectors `v : Fin m₁ → k` and `w : Fin m₂ → k` indexed on
`Fin (m₁ * m₂) → k` via `finProdFinEquiv`. -/
def tensorVecFin {m₁ m₂ : ℕ} (v : Fin m₁ → k) (w : Fin m₂ → k) : Fin (m₁ * m₂) → k :=
  fun p => v (finProdFinEquiv.symm p).1 * w (finProdFinEquiv.symm p).2

omit [IsAlgClosed k] in
lemma tensorVecFin_ne_zero {m₁ m₂ : ℕ} {v : Fin m₁ → k} {w : Fin m₂ → k}
    (hv : v ≠ 0) (hw : w ≠ 0) : tensorVecFin v w ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
  intro h0
  have := congrFun h0 (finProdFinEquiv (i, j))
  simp [tensorVecFin] at this
  exact this.elim hi hj

omit [IsAlgClosed k] in
lemma tensorComoduleFin_toAutHom {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k))
    (g : WithConv (A →ₐ[k] k)) (v : Fin m₁ → k) (w : Fin m₂ → k) :
    (tensorComoduleFin ρ₁ ρ₂).toAutHom g (tensorVecFin v w) =
      tensorVecFin (ρ₁.toAutHom g v) (ρ₂.toAutHom g w) := by
  ext p
  rw [tensorComoduleFin, comoduleOfMatrix_toAutHom_apply]
  simp only [Matrix.of_apply, tensorVecFin]
  set a := finProdFinEquiv.symm p
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hL : ∀ i j,
      g.ofConv (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 i *
        ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 j) * (v i * w j) =
      (g.ofConv (ρ₁.matrixCoeff (Pi.basisFun k (Fin m₁)) a.1 i) * v i) *
      (g.ofConv (ρ₂.matrixCoeff (Pi.basisFun k (Fin m₂)) a.2 j) * w j) := fun i j => by
    rw [map_mul]; ring
  simp_rw [Equiv.symm_apply_apply, hL, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcoord : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (u : Fin m → k) (i : Fin m),
      (ρ.toAutHom g u) i = ∑ j : Fin m, g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) * u j := by
    intro m ρ u i
    rw [← eval_orbitCoord ρ u g i, orbitCoord, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcoord ρ₁ v a.1, hcoord ρ₂ w a.2]

omit [IsAlgClosed k] in
lemma stabLineSubgroup_tensorVecFin {A : Type u} [CommRing A] [HopfAlgebra k A]
    {m₁ m₂ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k)) (ρ₂ : Comodule k A (Fin m₂ → k))
    {v : Fin m₁ → k} {w : Fin m₂ → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    stabLineSubgroup (tensorComoduleFin ρ₁ ρ₂) (tensorVecFin v w) =
      stabLineSubgroup ρ₁ v ⊓ stabLineSubgroup ρ₂ w := by
  ext g
  simp only [Subgroup.mem_inf, stabLineSubgroup, Subgroup.mem_mk,
    tensorComoduleFin_toAutHom]
  constructor
  · rintro ⟨c, hc_ne, hc⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    have hpt : ∀ i j, (ρ₁.toAutHom g v) i * (ρ₂.toAutHom g w) j = c * (v i * w j) := fun i j => by
      have := congrFun hc (finProdFinEquiv (i, j))
      simpa [tensorVecFin] using this
    have hmul0 : (ρ₁.toAutHom g v) i₀ * (ρ₂.toAutHom g w) j₀ ≠ 0 := by
      rw [hpt i₀ j₀]; exact mul_ne_zero hc_ne (mul_ne_zero hi₀ hj₀)
    have h1_ne : (ρ₁.toAutHom g v) i₀ ≠ 0 := left_ne_zero_of_mul hmul0
    have h2_ne : (ρ₂.toAutHom g w) j₀ ≠ 0 := right_ne_zero_of_mul hmul0
    refine ⟨⟨c * w j₀ * ((ρ₂.toAutHom g w) j₀)⁻¹,
        mul_ne_zero (mul_ne_zero hc_ne hj₀) (inv_ne_zero h2_ne), ?_⟩,
      ⟨c * v i₀ * ((ρ₁.toAutHom g v) i₀)⁻¹,
        mul_ne_zero (mul_ne_zero hc_ne hi₀) (inv_ne_zero h1_ne), ?_⟩⟩
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hpt i j₀
      calc (ρ₁.toAutHom g v) i
          = ((ρ₁.toAutHom g v) i * (ρ₂.toAutHom g w) j₀) * ((ρ₂.toAutHom g w) j₀)⁻¹ := by
              rw [mul_inv_cancel_right₀ h2_ne]
        _ = (c * (v i * w j₀)) * ((ρ₂.toAutHom g w) j₀)⁻¹ := by rw [h]
        _ = c * w j₀ * ((ρ₂.toAutHom g w) j₀)⁻¹ * v i := by ring
    · ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hpt i₀ j
      calc (ρ₂.toAutHom g w) j
          = ((ρ₁.toAutHom g v) i₀ * (ρ₂.toAutHom g w) j) * ((ρ₁.toAutHom g v) i₀)⁻¹ := by
              rw [mul_comm ((ρ₁.toAutHom g v) i₀), mul_inv_cancel_right₀ h1_ne]
        _ = (c * (v i₀ * w j)) * ((ρ₁.toAutHom g v) i₀)⁻¹ := by rw [h]
        _ = c * v i₀ * ((ρ₁.toAutHom g v) i₀)⁻¹ * w j := by ring
  · rintro ⟨⟨c₁, hc₁_ne, hc₁⟩, ⟨c₂, hc₂_ne, hc₂⟩⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
    ext p
    simp only [tensorVecFin, Pi.smul_apply, smul_eq_mul, hc₁, hc₂]
    ring

/-- **Borel closed-orbit representation**: for any Borel ideal `I_B` of a connected linear
algebraic group `G = Spec A`, there exists a rational representation `(mF, ρF, v₀)` (`0 < mF`,
`v₀ ≠ 0`) whose projective orbit cone `O_F = G · [v₀]` is Zariski-closed, with
`B(k) ≤ stabLineSubgroup ρF v₀` and `algDim (A ⧸ stabLineHopfIdeal A ρF v₀) = algDim (A ⧸ I_B)`. -/
theorem exists_borel_closed_orbit_rep {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) :
    ∃ (mF : ℕ) (_ : 0 < mF) (ρF : Comodule k A (Fin mF → k)) (v₀ : Fin mF → k),
      v₀ ≠ 0 ∧
      IsProjectiveClosed { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ } ∧
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g → g ∈ stabLineSubgroup ρF v₀) ∧
      algDim (A ⧸ stabLineHopfIdeal A ρF v₀) = algDim (A ⧸ I_B) := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩ := hB
  obtain ⟨n, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  by_cases hn : 2 ≤ n
  · obtain ⟨hZ_cl, hZ_inv, hZ_solv⟩ := flagCone_properties (k := k) hn ρ hfaith
    let ρF := flagTensorComoduleFin ρ
    obtain ⟨v₀, hv₀_Z, hO_cl, _, _⟩ := exists_closed_orbit_of_isProjectiveClosed ρF hZ_cl hZ_inv
    let I_H : Ideal A := stabLineHopfIdeal A ρF v₀
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨hIB0_hopf, hIB0_dom, hIH_le_IB0, _, _⟩ :=
      identityComponentPull_properties (k := k) I_H
    let I_B₀ : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) (identityComponentIdeal k (A ⧸ I_H))
    have hv₀_ne : v₀ ≠ 0 := hZ_cl.ne_zero v₀ hv₀_Z
    have hIB0_solv : Group.IsSolvable (WithConv ((A ⧸ I_B₀) →ₐ[k] k)) := by
      have _ : Group.IsSolvable (stabLineSubgroup ρF v₀) := hZ_solv v₀ hv₀_Z
      let emb : WithConv ((A ⧸ I_B₀) →ₐ[k] k) →* stabLineSubgroup ρF v₀ :=
        { toFun := fun x =>
            ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) x,
              (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne _).mp
                (fun a ha => by
                  change x.ofConv (Ideal.Quotient.mk I_B₀ a) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_IB0 ha), map_zero])⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      have hemb_inj : Function.Injective emb := fun x y hxy => by
        have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) x =
            kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) y :=
          congrArg Subtype.val hxy
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
      let eRng := MonoidHom.ofInjective hemb_inj
      exact Group.isSolvable_of_surjective (f := eRng.symm.toMonoidHom) eRng.symm.surjective
    have hIB0_dim : algDim (A ⧸ I_B₀) = algDim (A ⧸ I_H) := by
      let q : (A ⧸ I_H) →ₐ[k] (A ⧸ I_B₀) := Ideal.Quotient.factorₐ k hIH_le_IB0
      have hker : RingHom.ker q.toRingHom = identityComponentIdeal k (A ⧸ I_H) := by
        ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem
      let e := (Ideal.quotientEquivAlgOfEq k hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := q) (Ideal.Quotient.factor_surjective hIH_le_IB0))
      rw [← algDim_eq_of_ringEquiv e.toRingEquiv]
      exact algDim_quotient_identityComponentIdeal (k := k) (A := A ⧸ I_H)
    have hIB0_borel : IsBorelIdeal k A I_B₀ := by
      refine ⟨hIB0_hopf, hIB0_dom, hIB0_solv, fun J _ _ hJ_solv hJ_le => ?_⟩
      let O := { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ }
      have hO_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin (Fintype.card (FlagIdx n)) → k),
          u ∈ O → ρF.toAutHom g u ∈ O := by
        rintro g _ ⟨c, h, hc, rfl⟩
        exact ⟨c, g * h, hc, by rw [map_smul, map_mul]; rfl⟩
      let ρJ := comoduleMap ρF (Bialgebra.Quotient.mkBialgHom J)
      have _ : Algebra.FiniteType k (A ⧸ J) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
      obtain ⟨u, huO, hufix⟩ := borel_fixed_point hJ_solv ρJ hO_cl (fun y v hv => by
        rw [comoduleMap_toAutHom]; exact hO_inv _ v hv)
      obtain ⟨c, g, hc, rfl⟩ := huO
      have hJ_le_conjH : Ideal.comap (conjAlgEquiv g).toRingHom I_H ≤ J := by
        intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
          let y : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv φ
          let x : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) y
          obtain ⟨d, hd_ne, hd⟩ := hufix y
          rw [comoduleMap_toAutHom] at hd
          change ρF.toAutHom x (c • ρF.toAutHom g v₀) = d • c • ρF.toAutHom g v₀ at hd
          have hgx : g⁻¹ * x * g ∈ stabLineSubgroup ρF v₀ := by
            refine ⟨d, hd_ne, ?_⟩
            have h1 : ρF.toAutHom x (ρF.toAutHom g v₀) = d • ρF.toAutHom g v₀ := by
              have h2 : c • ρF.toAutHom x (ρF.toAutHom g v₀) = c • (d • ρF.toAutHom g v₀) := by
                rw [← map_smul, hd, smul_comm]
              exact smul_right_injective _ hc h2
            calc ρF.toAutHom (g⁻¹ * x * g) v₀
                = ρF.toAutHom g⁻¹ (ρF.toAutHom x (ρF.toAutHom g v₀)) := by rw [map_mul, map_mul]; rfl
              _ = ρF.toAutHom g⁻¹ (d • ρF.toAutHom g v₀) := by rw [h1]
              _ = d • ρF.toAutHom (g⁻¹ * g) v₀ := by rw [map_smul, map_mul]; rfl
              _ = d • v₀ := by rw [inv_mul_cancel, map_one]; rfl
          have hkill := (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne (g⁻¹ * x * g)).mpr hgx
          have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g) (conjAlgEquiv g a)
          change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) =
            (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at hcomp
          rw [AlgEquiv.symm_apply_apply] at hcomp
          change x.ofConv a = 0
          rw [hcomp]; exact hkill _ ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      let I_Hg : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I_H
      have hdim_IHg : algDim (A ⧸ I_Hg) = algDim (A ⧸ I_H) := by
        let eH := Ideal.quotientEquiv I_Hg I_H (conjAlgEquiv g).toRingEquiv
          (Ideal.map_comap_of_surjective _ (conjAlgEquiv g).surjective I_H).symm
        exact algDim_eq_of_ringEquiv eH
      let q₁ : (A ⧸ I_Hg) →ₐ[k] (A ⧸ J) := Ideal.Quotient.factorₐ k hJ_le_conjH
      let eQ1 := Ideal.quotientKerAlgEquivOfSurjective (f := q₁) (Ideal.Quotient.factor_surjective hJ_le_conjH)
      have _ : Algebra.FiniteType k (A ⧸ I_Hg) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Hg) Ideal.Quotient.mk_surjective
      have _ : Nontrivial (A ⧸ I_Hg) := Ideal.Quotient.nontrivial_iff.mpr fun htop => by
        have h1 : (1 : A) ∈ I_Hg := htop ▸ Submodule.mem_top
        have h1' : (1 : A) ∈ I_H := by simpa [I_Hg] using h1
        have h0 := h1' 1 (stabLineSubgroup _ _).one_mem
        rw [map_one] at h0; exact one_ne_zero h0
      have hker1_ne : RingHom.ker q₁.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ J) (by
          have h1 : (1 : A ⧸ I_Hg) ∈ RingHom.ker q₁.toRingHom := htop ▸ Submodule.mem_top
          simp only [RingHom.mem_ker, map_one] at h1; exact h1)
      have hdim_J_le : algDim (A ⧸ J) ≤ algDim (A ⧸ I_H) := by
        rw [← hdim_IHg, ← algDim_eq_of_ringEquiv eQ1.toRingEquiv]
        exact algDim_quotient_le (k := k) _ hker1_ne
      let q₂ : (A ⧸ J) →ₐ[k] (A ⧸ I_B₀) := Ideal.Quotient.factorₐ k hJ_le
      let eQ2 := Ideal.quotientKerAlgEquivOfSurjective (f := q₂) (Ideal.Quotient.factor_surjective hJ_le)
      have hker2_ne : RingHom.ker q₂.toRingHom ≠ ⊤ := fun htop =>
        one_ne_zero (α := A ⧸ I_B₀) (by
          have h1 : (1 : A ⧸ J) ∈ RingHom.ker q₂.toRingHom := htop ▸ Submodule.mem_top
          simp only [RingHom.mem_ker, map_one] at h1; exact h1)
      have hdim_B0_le : algDim (A ⧸ I_B₀) ≤ algDim (A ⧸ J) := by
        rw [← algDim_eq_of_ringEquiv eQ2.toRingEquiv]
        exact algDim_quotient_le (k := k) _ hker2_ne
      have hdim_eq : algDim (A ⧸ J) = algDim (A ⧸ I_B₀) := by omega
      have hker2_bot : RingHom.ker q₂.toRingHom = ⊥ :=
        eq_bot_of_algDim_quotient_eq (k := k) (I := RingHom.ker q₂.toRingHom) hker2_ne
          (by
            change algDim ((A ⧸ J) ⧸ RingHom.ker (q₂ : (A ⧸ J) →+* (A ⧸ I_B₀))) = algDim (A ⧸ J)
            rw [algDim_eq_of_ringEquiv eQ2.toRingEquiv, hdim_eq])
      apply le_antisymm hJ_le
      intro a ha
      have hmem : Ideal.Quotient.mk J a ∈ RingHom.ker q₂.toRingHom := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [hker2_bot, Ideal.mem_bot] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
    obtain ⟨g₀, hg₀⟩ := borelIdeals_conjugate (k := k) (A := A) hIB0_borel ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩
    let v₀' := ρF.toAutHom g₀ v₀
    have hv₀'_ne : v₀' ≠ 0 := fun h => hZ_cl.ne_zero v₀ hv₀_Z
      ((ρF.toAutHom g₀).injective (h.trans (map_zero _).symm))
    have hmF_pos : 0 < Fintype.card (FlagIdx n) := by
      have hne : Nonempty (FlagIdx n) := ⟨fun d =>
        ⟨Finset.univ.filter (fun j : Fin n => j.1 < d.1 + 1), by
          have hd_lt : d.1 + 1 ≤ n := by omega
          let emb : Fin (d.1 + 1) ↪ Fin n :=
            ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hd_lt⟩,
             fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hEq : Finset.univ.filter (fun j : Fin n => j.1 < d.1 + 1) = Finset.univ.map emb := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
          rw [hEq, Finset.card_map, Finset.card_fin]⟩⟩
      exact Fintype.card_pos
    have hO_eq : { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀' } =
        { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ } := by
      ext u; constructor
      · rintro ⟨c, g, hc, rfl⟩
        exact ⟨c, g * g₀, hc, by rw [map_mul]; rfl⟩
      · rintro ⟨c, g, hc, rfl⟩
        refine ⟨c, g * g₀⁻¹, hc, ?_⟩
        dsimp only [v₀']
        have hcomp : ρF.toAutHom (g * g₀⁻¹) (ρF.toAutHom g₀ v₀) = ρF.toAutHom ((g * g₀⁻¹) * g₀) v₀ := by
          change (ρF.toAutHom (g * g₀⁻¹) * ρF.toAutHom g₀) v₀ = _; rw [← map_mul]
        rw [hcomp, show g * g₀⁻¹ * g₀ = g by group]
    have hstab_conj : ∀ x : WithConv (A →ₐ[k] k),
        x ∈ stabLineSubgroup ρF v₀' ↔ g₀⁻¹ * x * g₀ ∈ stabLineSubgroup ρF v₀ := fun x => by
      constructor
      · rintro ⟨c, hc_ne, hc⟩
        refine ⟨c, hc_ne, ?_⟩
        calc ρF.toAutHom (g₀⁻¹ * x * g₀) v₀
            = ρF.toAutHom g₀⁻¹ (ρF.toAutHom x v₀') := by rw [map_mul, map_mul]; rfl
          _ = ρF.toAutHom g₀⁻¹ (c • v₀') := by rw [hc]
          _ = c • ρF.toAutHom (g₀⁻¹ * g₀) v₀ := by rw [map_smul, map_mul]; rfl
          _ = c • v₀ := by rw [inv_mul_cancel, map_one]; rfl
      · rintro ⟨c, hc_ne, hc⟩
        refine ⟨c, hc_ne, ?_⟩
        calc ρF.toAutHom x v₀'
            = ρF.toAutHom g₀ (ρF.toAutHom (g₀⁻¹ * x * g₀) v₀) := by
                dsimp only [v₀']
                have h1 : ρF.toAutHom g₀ (ρF.toAutHom (g₀⁻¹ * x * g₀) v₀) =
                    ρF.toAutHom (g₀ * (g₀⁻¹ * x * g₀)) v₀ := by
                  change (ρF.toAutHom g₀ * ρF.toAutHom (g₀⁻¹ * x * g₀)) v₀ = _; rw [← map_mul]
                have h2 : ρF.toAutHom x (ρF.toAutHom g₀ v₀) = ρF.toAutHom (x * g₀) v₀ := by
                  change (ρF.toAutHom x * ρF.toAutHom g₀) v₀ = _; rw [← map_mul]
                rw [h1, h2, show g₀ * (g₀⁻¹ * x * g₀) = x * g₀ by group]
          _ = ρF.toAutHom g₀ (c • v₀) := by rw [hc]
          _ = c • v₀' := by rw [map_smul]
    have hI_H'_eq : stabLineHopfIdeal A ρF v₀' = Ideal.comap (conjAlgEquiv g₀).toRingHom I_H := by
      ext a
      change (∀ x ∈ stabLineSubgroup ρF v₀', x.ofConv a = 0) ↔
        ∀ y ∈ stabLineSubgroup ρF v₀, y.ofConv (conjAlgEquiv g₀ a) = 0
      constructor
      · intro ha y hy
        have hx : g₀ * y * g₀⁻¹ ∈ stabLineSubgroup ρF v₀' := by
          rw [hstab_conj]; simpa [mul_assoc] using hy
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv y g₀) a
        change y.ofConv (conjAlgEquiv g₀ a) = (g₀ * y * g₀⁻¹).ofConv a at hcomp
        rw [hcomp]; exact ha _ hx
      · intro ha x hx
        have hy : g₀⁻¹ * x * g₀ ∈ stabLineSubgroup ρF v₀ := (hstab_conj x).mp hx
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x g₀) (conjAlgEquiv g₀ a)
        change x.ofConv ((conjAlgEquiv g₀).symm (conjAlgEquiv g₀ a)) =
          (g₀⁻¹ * x * g₀).ofConv (conjAlgEquiv g₀ a) at hcomp
        rw [AlgEquiv.symm_apply_apply] at hcomp
        rw [hcomp]; exact ha _ hy
    refine ⟨Fintype.card (FlagIdx n), hmF_pos, ρF, v₀', hv₀'_ne, hO_eq ▸ hO_cl, ?_, ?_⟩
    · intro g hg
      rw [hstab_conj]
      have hg0 : KillsIdeal k A I_B₀ (g₀⁻¹ * g * g₀) := by
        obtain ⟨_, _, _, hkills, _, _⟩ := conj_hopfIdeal_properties g₀ I_B₀
        exact (hkills g).mp (hg₀ ▸ hg)
      exact (killsIdeal_stabLineHopfIdeal_iff ρF hv₀_ne _).mp (fun a ha => hg0 a (hIH_le_IB0 ha))
    · rw [hI_H'_eq, ← hg₀]
      obtain ⟨_, _, hdim_B, _, _, _⟩ := conj_hopfIdeal_properties g₀ I_B₀
      rw [hdim_B, hIB0_dim]
      let eH := Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv g₀).toRingHom I_H) I_H
        (conjAlgEquiv g₀).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv g₀).surjective I_H).symm
      exact algDim_eq_of_ringEquiv eH
  · -- Degenerate case `n < 2`: `G` is commutative (hence solvable), so `I_B = ⊥`.
    have hG_solv : Group.IsSolvable (WithConv (A →ₐ[k] k)) := by
      refine Group.isSolvable_of_comm fun g₁ g₂ => ?_
      apply hfaith; ext v i
      have hn1 : n ≤ 1 := by omega
      have hcomm : ∀ (f₁ f₂ : (Fin n → k) ≃ₗ[k] (Fin n → k)), (f₁ * f₂) v i = (f₂ * f₁) v i := by
        intro f₁ f₂
        have hlin : ∀ (f : (Fin n → k) ≃ₗ[k] (Fin n → k)) (u : Fin n → k),
            f u i = f (Pi.single i 1) i * u i := fun f u => by
          have hu : u = u i • Pi.single i 1 := by
            ext j
            have hij : j = i := Fin.ext (by omega)
            subst hij; simp
          conv_lhs => rw [hu, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change f₁ (f₂ v) i = f₂ (f₁ v) i
        rw [hlin f₁ (f₂ v), hlin f₂ v, hlin f₂ (f₁ v), hlin f₁ v]; ring
      rw [map_mul, map_mul]; exact hcomm (ρ.toAutHom g₁) (ρ.toAutHom g₂)
    have hbot_hopf : (⊥ : Ideal A).IsHopfIdeal k := by
      have : RingHom.ker (BialgHom.id k A).toAlgHom.toRingHom = ⊥ := by ext a; simp
      exact this ▸ isHopfIdeal_ker_bialgHom (BialgHom.id k A)
    have hbot_dom : IsDomain (A ⧸ (⊥ : Ideal A)) :=
      Function.Injective.isDomain (RingEquiv.quotientBot A).toRingHom (RingEquiv.quotientBot A).injective
    have hbot_solv : Group.IsSolvable (WithConv ((A ⧸ (⊥ : Ideal A)) →ₐ[k] k)) := by
      let eBotAlg : (A ⧸ (⊥ : Ideal A)) ≃ₐ[k] A :=
        AlgEquiv.ofCommutes (RingEquiv.quotientBot A) (fun _ => rfl)
      let eB : (A ⧸ (⊥ : Ideal A)) ≃ₐc[k] A :=
        { __ := eBotAlg
          map_smul' := map_smul eBotAlg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk ⊥ a)
            rw [Bialgebra.Quotient.counit_mk]
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk ⊥ a)) = Coalgebra.comul (R := k) a
            rw [Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap
                  (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap = LinearMap.id := by
              apply TensorProduct.ext'; intro x y; rfl
            exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
      exact Group.isSolvable_of_surjective (f := kPointsPullHom (k := k) eB.toBialgHom) fun y =>
        ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
    have hIB_bot : I_B = ⊥ := (hB_min ⊥ hbot_solv bot_le).symm
    let ρ1 : Comodule k A (Fin 1 → k) :=
      comoduleOfMatrix (1 : Matrix (Fin 1) (Fin 1) A)
        (fun i j => by
          fin_cases i; fin_cases j
          change Coalgebra.counit (R := k) (1 : A) = 1
          exact Bialgebra.counit_one)
        (fun i j => by
          fin_cases i; fin_cases j
          change Coalgebra.comul (R := k) (1 : A) = ∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) A) 0 l ⊗ₜ[k]
            (1 : Matrix (Fin 1) (Fin 1) A) l 0
          rw [Fin.sum_univ_one]
          simp only [Matrix.one_apply_eq]
          exact Bialgebra.comul_one)
    let v1 : Fin 1 → k := fun _ => 1
    have hv1_ne : v1 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hact1 : ∀ g : WithConv (A →ₐ[k] k), ρ1.toAutHom g v1 = v1 := fun g => by
      ext i; fin_cases i
      rw [comoduleOfMatrix_toAutHom_apply, Fin.sum_univ_one]
      change g.ofConv ((1 : Matrix (Fin 1) (Fin 1) A) 0 0) * 1 = 1
      simp
    have hstab_bot : stabLineHopfIdeal A ρ1 v1 = ⊥ := by
      rw [eq_bot_iff]; intro a ha
      have hnil : IsNilpotent a := isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ =>
        ha (WithConv.toConv φ) ⟨1, one_ne_zero, by rw [hact1, one_smul]⟩
      exact hnil.eq_zero
    refine ⟨1, Nat.one_pos, ρ1, v1, hv1_ne, ?_, fun g _ => ⟨1, one_ne_zero, by rw [hact1, one_smul]⟩,
      by rw [hstab_bot, hIB_bot]⟩
    refine ⟨⟨v1, 1, 1, one_ne_zero, by rw [hact1, one_smul]⟩, ?_, ?_, ⟨∅, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      rw [hact1] at h0
      exact hc (by simpa [v1] using congrFun h0 0)
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu
      simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, iff_true]
      exact ⟨u 0, 1, fun h0 => hu (funext fun i => by fin_cases i; exact h0),
        by ext i; fin_cases i; rw [hact1]; simp [v1]⟩

/-- **Exact Projective Quotient `G/B` in Tensor Representation**: given a Borel `I_B` of `G = Spec A`
and any representation `(m₁, ρ₁, w₀)` (`0 < m₁`, `w₀ ≠ 0`) whose line stabiliser is exactly `B(k)`,
there exists `(mF, ρF, v₀)` (`0 < mF`, `v₀ ≠ 0`) such that the tensor product representation
`ρ_X := tensorComoduleFin ρF ρ₁` on `u₀ := tensorVecFin v₀ w₀` has:
1. EXACT line stabiliser `B(k)`, AND
2. Zariski-closed projective orbit cone `O_u = G · [u₀]` (`IsProjectiveClosed O_u`). -/
theorem exists_closed_orbit_tensor_with_borel {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    {m₁ : ℕ} (ρ₁ : Comodule k A (Fin m₁ → k))
    (w₀ : Fin m₁ → k) (hw₀ : w₀ ≠ 0)
    (hstab₁ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀) :
    ∃ (mF : ℕ) (_ : 0 < mF) (ρF : Comodule k A (Fin mF → k)) (v₀ : Fin mF → k),
      v₀ ≠ 0 ∧
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup (tensorComoduleFin ρF ρ₁) (tensorVecFin v₀ w₀)) ∧
      IsProjectiveClosed { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)),
        c ≠ 0 ∧ u = c • (tensorComoduleFin ρF ρ₁).toAutHom g (tensorVecFin v₀ w₀) } := by
  classical
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, hOF_cl, hB_le_stabF, hdim_F⟩ :=
    exists_borel_closed_orbit_rep I_B hB
  let O_F : Set (Fin mF → k) :=
    { v | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ v = c • ρF.toAutHom g v₀ }
  let ρ_X := tensorComoduleFin ρF ρ₁
  let u₀ := tensorVecFin v₀ w₀
  have hstab_u₀ : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ_X u₀ := fun g => by
    rw [stabLineSubgroup_tensorVecFin ρF ρ₁ hv₀_ne hw₀, Subgroup.mem_inf]
    exact ⟨fun hg => ⟨hB_le_stabF g hg, (hstab₁ g).mp hg⟩, fun ⟨_, h2⟩ => (hstab₁ g).mpr h2⟩
  -- Define the `G(k)`-invariant projective Zariski-closed cone `Z := { v ⊗ w | v ∈ O_F, w ≠ 0 }`.
  let Z : Set (Fin (mF * m₁) → k) :=
    { u | ∃ (v : Fin mF → k) (w : Fin m₁ → k), v ∈ O_F ∧ w ≠ 0 ∧ u = tensorVecFin v w }
  have hZ_cl : IsProjectiveClosed Z := by
    obtain ⟨F_hom, hF_deg, hF_eq⟩ := isProjectiveClosed_exists_homogeneous hOF_cl
    let segrePolys : Set (MvPolynomial (Fin (mF * m₁)) k) :=
      { p | ∃ (i₁ i₂ : Fin mF) (j₁ j₂ : Fin m₁),
        p = MvPolynomial.X (finProdFinEquiv (i₁, j₁)) * MvPolynomial.X (finProdFinEquiv (i₂, j₂)) -
            MvPolynomial.X (finProdFinEquiv (i₁, j₂)) * MvPolynomial.X (finProdFinEquiv (i₂, j₁)) }
    let slicePolys : Set (MvPolynomial (Fin (mF * m₁)) k) :=
      { p | ∃ f ∈ F_hom, ∃ j₀ : Fin m₁,
        p = MvPolynomial.aeval (fun i : Fin mF =>
          MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f }
    refine ⟨⟨u₀, v₀, w₀, ⟨1, 1, one_ne_zero, by simp⟩, hw₀, rfl⟩, ?_, ?_,
      ⟨segrePolys ∪ slicePolys, ?_⟩⟩
    · rintro _ ⟨v, w, hvO, hw, rfl⟩
      exact tensorVecFin_ne_zero (hOF_cl.ne_zero v hvO) hw
    · rintro c hc _ ⟨v, w, hvO, hw, rfl⟩
      refine ⟨c • v, w, hOF_cl.smul_mem c hc v hvO, hw, ?_⟩
      ext p; simp [tensorVecFin, mul_assoc]
    · intro u hu_ne
      constructor
      · rintro ⟨v, w, hvO, hw, rfl⟩ p (hp | hp)
        · rcases hp with ⟨i₁, i₂, j₁, j₂, rfl⟩
          simp [tensorVecFin]; ring
        · rcases hp with ⟨f, hf, j₀, rfl⟩
          have hev : MvPolynomial.eval (tensorVecFin v w)
              (MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f) =
              MvPolynomial.eval (w j₀ • v) f := by
            change (MvPolynomial.aeval (tensorVecFin v w))
              ((MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀)))) f) =
              MvPolynomial.aeval (w j₀ • v) f
            rw [algHom_comp_aeval]
            congr 1; ext i; simp [tensorVecFin, mul_comm]
          rw [hev]
          by_cases hwj : w j₀ = 0
          · rw [hwj, zero_smul]
            obtain ⟨d, hd, hdeg⟩ := hF_deg f hf
            rw [MvPolynomial.eval_eq']
            refine Finset.sum_eq_zero fun mon hmon => ?_
            have hdeg_m : ∑ i : Fin mF, mon i = d := by
              rw [← weight_one_eq_sum]; exact hdeg (MvPolynomial.mem_support_iff.mp hmon)
            obtain ⟨i, hi⟩ : ∃ i : Fin mF, mon i ≠ 0 := by
              by_contra hall; push Not at hall
              have : ∑ i : Fin mF, mon i = 0 := Finset.sum_eq_zero fun j _ => hall j
              omega
            have hprod0 : (∏ j : Fin mF, (0 : Fin mF → k) j ^ mon j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
            rw [hprod0, mul_zero]
          · exact (hF_eq _ (hOF_cl.ne_zero _ (hOF_cl.smul_mem _ hwj v hvO))).mp
              (hOF_cl.smul_mem _ hwj v hvO) f hf
      · intro hall
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, u p₀ ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
        set i₀ := (finProdFinEquiv.symm p₀).1
        set j₀ := (finProdFinEquiv.symm p₀).2
        have hu0_ne : u (finProdFinEquiv (i₀, j₀)) ≠ 0 := by
          have : finProdFinEquiv (i₀, j₀) = p₀ := finProdFinEquiv.apply_symm_apply p₀
          rwa [this]
        let v : Fin mF → k := fun i => u (finProdFinEquiv (i, j₀))
        let w : Fin m₁ → k := fun j => (u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j))
        have hv_ne : v ≠ 0 := fun h => hu0_ne (congrFun h i₀)
        have hw_ne : w ≠ 0 := fun h => by
          have := congrFun h j₀
          simp [w, inv_mul_cancel₀ hu0_ne] at this
        have hu_eq : u = tensorVecFin v w := by
          ext p
          set i := (finProdFinEquiv.symm p).1
          set j := (finProdFinEquiv.symm p).2
          have hseg := hall _ (Or.inl ⟨i, i₀, j, j₀, rfl⟩)
          simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] at hseg
          have hp_eq : finProdFinEquiv (i, j) = p := finProdFinEquiv.apply_symm_apply p
          rw [hp_eq] at hseg
          change u p = u (finProdFinEquiv (i, j₀)) * ((u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j)))
          calc u p = (u p * u (finProdFinEquiv (i₀, j₀))) * (u (finProdFinEquiv (i₀, j₀)))⁻¹ := by
                rw [mul_inv_cancel_right₀ hu0_ne]
            _ = (u (finProdFinEquiv (i, j₀)) * u (finProdFinEquiv (i₀, j))) * (u (finProdFinEquiv (i₀, j₀)))⁻¹ := by
                rw [hseg]
            _ = u (finProdFinEquiv (i, j₀)) * ((u (finProdFinEquiv (i₀, j₀)))⁻¹ * u (finProdFinEquiv (i₀, j))) := by
                ring
        have hv_OF : v ∈ O_F := by
          rw [hF_eq v hv_ne]
          intro f hf
          have hsl := hall _ (Or.inr ⟨f, hf, j₀, rfl⟩)
          have hev : MvPolynomial.eval u
              (MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀))) f) =
              MvPolynomial.eval v f := by
            change (MvPolynomial.aeval u)
              ((MvPolynomial.aeval (fun i : Fin mF =>
                MvPolynomial.X (R := k) (finProdFinEquiv (i, j₀)))) f) = MvPolynomial.aeval v f
            rw [algHom_comp_aeval]
            congr 1; ext i; simp [v]
          rwa [hev] at hsl
        exact ⟨v, w, hv_OF, hw_ne, hu_eq⟩
  have hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin (mF * m₁) → k),
      u ∈ Z → ρ_X.toAutHom g u ∈ Z := by
    rintro g _ ⟨v, w, ⟨c, h, hc, rfl⟩, hw, rfl⟩
    refine ⟨ρF.toAutHom g (c • ρF.toAutHom h v₀), ρ₁.toAutHom g w, ?_, ?_,
      tensorComoduleFin_toAutHom ρF ρ₁ g _ w⟩
    · exact ⟨c, g * h, hc, by rw [map_smul, map_mul]; rfl⟩
    · exact fun h0 => hw ((ρ₁.toAutHom g).injective (h0.trans (map_zero _).symm))
  -- Check that `u₀ ∈ Z` MAXIMIZES stabiliser dimension among all `u ∈ Z`.
  have hI_u0_eq : stabLineHopfIdeal A ρ_X u₀ = I_B := by
    obtain ⟨hB_hopf, hB_dom, _, _⟩ := hB
    ext a
    change (∀ g ∈ stabLineSubgroup ρ_X u₀, g.ofConv a = 0) ↔ a ∈ I_B
    constructor
    · intro ha
      have hnil : IsNilpotent (Ideal.Quotient.mk I_B a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (WithConv.toConv φ)
        have hg : KillsIdeal k A I_B g := fun x hx => by
          change φ (Ideal.Quotient.mk I_B x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        exact ha g ((hstab_u₀ g).mp hg)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    · intro ha g hg
      exact (hstab_u₀ g).mpr hg a ha
  have hu₀_max : ∀ u ∈ Z,
      algDim (A ⧸ stabLineHopfIdeal A ρ_X u) ≤ algDim (A ⧸ stabLineHopfIdeal A ρ_X u₀) := by
    rintro u ⟨v, w, ⟨c, h, hc, rfl⟩, hw, rfl⟩
    rw [hI_u0_eq, ← hdim_F]
    have hv_ne : c • ρF.toAutHom h v₀ ≠ 0 := hOF_cl.ne_zero _ ⟨c, h, hc, rfl⟩
    have hsub_ideal : stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) ≤
        stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w) := fun a ha g hg => by
      rw [stabLineSubgroup_tensorVecFin ρF ρ₁ hv_ne hw, Subgroup.mem_inf] at hg
      exact ha g hg.1
    have hdim_le : algDim (A ⧸ stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w)) ≤
        algDim (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) := by
      let q := Ideal.Quotient.factorₐ k hsub_ideal
      let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := q) (Ideal.Quotient.factor_surjective hsub_ideal)
      have _ : Algebra.FiniteType k (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
      have hnt_F : Nontrivial (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop => by
          have h1 : (1 : A) ∈ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) := htop ▸ Submodule.mem_top
          have h0 := h1 1 (stabLineSubgroup _ _).one_mem
          rw [map_one] at h0; exact one_ne_zero h0
      have hne_top : RingHom.ker q.toRingHom ≠ ⊤ := fun htop => by
        have h1 : (1 : A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) ∈ RingHom.ker q.toRingHom :=
          htop ▸ Submodule.mem_top
        have h1' : (1 : A) ∈ stabLineHopfIdeal A ρ_X (tensorVecFin (c • ρF.toAutHom h v₀) w) :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [q] using h1)
        have h0 := h1' 1 (stabLineSubgroup _ _).one_mem
        rw [map_one] at h0; exact one_ne_zero h0
      rw [← algDim_eq_of_ringEquiv eQ.toRingEquiv]
      exact algDim_quotient_le (k := k) _ hne_top
    have hstab_eq : stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀) =
        Ideal.comap (conjAlgEquiv h).toRingHom (stabLineHopfIdeal A ρF v₀) := by
      have hpt : ∀ x : WithConv (A →ₐ[k] k),
          x ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀) ↔
            h⁻¹ * x * h ∈ stabLineSubgroup ρF v₀ := fun x => by
        constructor
        · rintro ⟨d, hd_ne, hd⟩
          refine ⟨d, hd_ne, ?_⟩
          have h1 : ρF.toAutHom x (ρF.toAutHom h v₀) = d • ρF.toAutHom h v₀ := by
            apply smul_right_injective _ hc
            dsimp only
            have h2 : ρF.toAutHom x (c • ρF.toAutHom h v₀) = c • ρF.toAutHom x (ρF.toAutHom h v₀) :=
              map_smul _ c _
            rw [← h2, hd, smul_comm]
          calc ρF.toAutHom (h⁻¹ * x * h) v₀
              = ρF.toAutHom h⁻¹ (ρF.toAutHom x (ρF.toAutHom h v₀)) := by rw [map_mul, map_mul]; rfl
            _ = ρF.toAutHom h⁻¹ (d • ρF.toAutHom h v₀) := by rw [h1]
            _ = d • ρF.toAutHom (h⁻¹ * h) v₀ := by rw [map_smul, map_mul]; rfl
            _ = d • v₀ := by rw [inv_mul_cancel, map_one]; rfl
        · rintro ⟨d, hd_ne, hd⟩
          refine ⟨d, hd_ne, ?_⟩
          rw [map_smul]
          have h1 : ρF.toAutHom x (ρF.toAutHom h v₀) = d • ρF.toAutHom h v₀ := by
            calc ρF.toAutHom x (ρF.toAutHom h v₀)
                = ρF.toAutHom h (ρF.toAutHom (h⁻¹ * x * h) v₀) := by
                    have hc1 : ρF.toAutHom h (ρF.toAutHom (h⁻¹ * x * h) v₀) =
                        ρF.toAutHom (h * (h⁻¹ * x * h)) v₀ := by
                      change (ρF.toAutHom h * ρF.toAutHom (h⁻¹ * x * h)) v₀ = _; rw [← map_mul]
                    have hc2 : ρF.toAutHom x (ρF.toAutHom h v₀) = ρF.toAutHom (x * h) v₀ := by
                      change (ρF.toAutHom x * ρF.toAutHom h) v₀ = _; rw [← map_mul]
                    rw [hc1, hc2, show h * (h⁻¹ * x * h) = x * h by group]
              _ = ρF.toAutHom h (d • v₀) := by rw [hd]
              _ = d • ρF.toAutHom h v₀ := by rw [map_smul]
          rw [h1, smul_comm]
      ext a
      change (∀ x ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀), x.ofConv a = 0) ↔
        ∀ y ∈ stabLineSubgroup ρF v₀, y.ofConv (conjAlgEquiv h a) = 0
      constructor
      · intro ha y hy
        have hx : h * y * h⁻¹ ∈ stabLineSubgroup ρF (c • ρF.toAutHom h v₀) := by
          rw [hpt]; simpa [mul_assoc] using hy
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv y h) a
        change y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a at hcomp
        rw [hcomp]; exact ha _ hx
      · intro ha x hx
        have hy := (hpt x).mp hx
        have hcomp := AlgHom.congr_fun (comp_conjAlgEquiv_symm x h) (conjAlgEquiv h a)
        change x.ofConv ((conjAlgEquiv h).symm (conjAlgEquiv h a)) =
          (h⁻¹ * x * h).ofConv (conjAlgEquiv h a) at hcomp
        rw [AlgEquiv.symm_apply_apply] at hcomp
        rw [hcomp]; exact ha _ hy
    have hdim_conj : algDim (A ⧸ stabLineHopfIdeal A ρF (c • ρF.toAutHom h v₀)) =
        algDim (A ⧸ stabLineHopfIdeal A ρF v₀) := by
      rw [hstab_eq]
      let eH := Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv h).toRingHom (stabLineHopfIdeal A ρF v₀))
        (stabLineHopfIdeal A ρF v₀) (conjAlgEquiv h).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv h).surjective (stabLineHopfIdeal A ρF v₀)).symm
      exact algDim_eq_of_ringEquiv eH
    omega
  have hu₀_Z : u₀ ∈ Z := ⟨v₀, w₀, ⟨1, 1, one_ne_zero, by simp⟩, hw₀, rfl⟩
  obtain ⟨hO_u_cl, _, _⟩ := orbit_isProjectiveClosed_of_max_stabLine ρ_X hZ_cl hZ_inv hu₀_Z hu₀_max
  exact ⟨mF, hmF, ρF, v₀, hv₀_ne, hstab_u₀, hO_u_cl⟩

omit [IsAlgClosed k] in
/-- For any homogeneous polynomial `p` of degree `d` over `k` and any vector `v : Fin (N + 1) → A`,
`projVecGradedHom v p = C (MvPolynomial.aeval v p) * (X 0) ^ d`. -/
lemma projVecGradedHom_of_isHomogeneous {N d : ℕ} {A : Type u} [CommRing A] [Algebra k A]
    (v : Fin (N + 1) → A) {p : MvPolynomial (Fin (N + 1)) k} (hp : p.IsHomogeneous d) :
    projVecGradedHom (k := k) v p =
      MvPolynomial.C (MvPolynomial.aeval v p) * (MvPolynomial.X (0 : Fin 1)) ^ d := by
  rw [projVecGradedHom_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun mon hmon => ?_
  have hdeg : ∑ i : Fin (N + 1), mon i = d := by
    rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
  have hprod : (∏ i : Fin (N + 1), (MvPolynomial.C (v i) * MvPolynomial.X (0 : Fin 1)) ^ mon i) =
      MvPolynomial.C (∏ i : Fin (N + 1), v i ^ mon i) * (MvPolynomial.X (0 : Fin 1)) ^ d := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    congr 1
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_pow MvPolynomial.C (v i) (mon i)).symm
  rw [hprod, map_mul]
  have hC : algebraMap k (MvPolynomial (Fin 1) A) (p.coeff mon) =
      MvPolynomial.C (algebraMap k A (p.coeff mon)) := rfl
  rw [hC]; ring

/-- Over `k = k̄`, every closed point `y` of `ℙ^N_k = projSpace k N` is a `k`-rational point
`(projPoint k N v hv).base (IsLocalRing.closedPoint k)` for some nonzero `v : Fin (N + 1) → k`. -/
theorem projSpace_closedPoint_eq_projPoint {N : ℕ} (y : projSpace k N)
    (hy : IsClosed ({y} : Set (projSpace k N))) :
    ∃ (v : Fin (N + 1) → k) (hv : v ≠ 0),
      y = (projPoint k N v hv).base (IsLocalRing.closedPoint k) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let R := MvPolynomial (Fin (N + 1)) k
  -- Step 1: Some coordinate `X i₀` lies outside `y.asHomogeneousIdeal` (since `𝒜₊ ≰ y`).
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (N + 1), (MvPolynomial.X i₀ : R) ∉ y.asHomogeneousIdeal.toIdeal := by
    by_contra hall
    push Not at hall
    apply y.not_irrelevant_le
    change (𝒜₊).toIdeal ≤ y.asHomogeneousIdeal.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd f hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun mon hmon => ?_
    have hdeg : ∑ i : Fin (N + 1), mon i = d := by
      rw [← weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp hmon)
    obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), mon i ≠ 0 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin (N + 1), mon i = 0 := Finset.sum_eq_zero fun j _ => h0 j
      omega
    have hmon_eq : MvPolynomial.monomial mon (f.coeff mon) =
        MvPolynomial.monomial (mon - Finsupp.single i 1) (f.coeff mon) * MvPolynomial.X i := by
      have hmon_add : mon - Finsupp.single i 1 + Finsupp.single i 1 = mon := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hji]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hmon_add]
    rw [hmon_eq]
    exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hall i)
  -- Step 2: `Q := y.asHomogeneousIdeal ⊔ ⟨X i₀ - 1⟩` is a proper ideal of `R`.
  let Q : Ideal R := y.asHomogeneousIdeal.toIdeal ⊔ Ideal.span {MvPolynomial.X i₀ - 1}
  have hQ_ne_top : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Q := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨p, hp, q, hq, hpq⟩ := h1
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨r, rfl⟩ := hq
    let S := Localization.Away (MvPolynomial.X i₀ : R)
    let ψ : R →ₐ[k] S := MvPolynomial.aeval fun j : Fin (N + 1) =>
      algebraMap R S (MvPolynomial.X j) * IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)
    have hψ_hom : ∀ (d : ℕ) (g : R), g.IsHomogeneous d →
        ψ g = algebraMap R S g * (IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ d := by
      intro d g hg
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      conv_rhs => rw [g.as_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun mon hmon => ?_
      have hdeg : ∑ i : Fin (N + 1), mon i = d := by
        rw [← weight_one_eq_sum]; exact hg (MvPolynomial.mem_support_iff.mp hmon)
      have hprod : (∏ j : Fin (N + 1),
          (algebraMap R S (MvPolynomial.X j) * IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ mon j) =
          algebraMap R S (∏ j : Fin (N + 1), (MvPolynomial.X j : R) ^ mon j) *
            (IsLocalization.Away.invSelf (MvPolynomial.X i₀ : R)) ^ d := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        congr 1
        rw [map_prod]
        exact Finset.prod_congr rfl fun j _ => (map_pow (algebraMap R S) _ _).symm
      rw [hprod]
      have hmon_C : MvPolynomial.monomial mon (g.coeff mon) =
          MvPolynomial.C (g.coeff mon) * ∏ j : Fin (N + 1), (MvPolynomial.X j : R) ^ mon j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hmon_C, map_mul]
      have hC : algebraMap k S (g.coeff mon) = algebraMap R S (MvPolynomial.C (g.coeff mon)) := rfl
      rw [hC]; ring
    have hψ_p : ψ p ∈ Ideal.map (algebraMap R S) y.asHomogeneousIdeal.toIdeal := by
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      refine Ideal.sum_mem _ fun d _ => ?_
      rw [hψ_hom d _ (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      have hpd : MvPolynomial.homogeneousComponent d p ∈ y.asHomogeneousIdeal.toIdeal := by
        have h1 := y.asHomogeneousIdeal.is_homogeneous' d hp
        have h2 : (((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) p) d : R)) =
            MvPolynomial.homogeneousComponent d p :=
          MvPolynomial.weightedDecomposition.decompose'_apply k (1 : Fin (N + 1) → ℕ) p d
        rwa [h2] at h1
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hpd)
    have hψ_sub : ψ (MvPolynomial.X i₀ - 1) = 0 := by
      simp only [ψ, map_sub, map_one]
      rw [MvPolynomial.aeval_X, IsLocalization.Away.mul_invSelf (MvPolynomial.X i₀ : R), sub_self]
    have h1_mem : (1 : S) ∈ Ideal.map (algebraMap R S) y.asHomogeneousIdeal.toIdeal := by
      have h1' := congrArg ψ hpq
      rw [map_add, map_mul, hψ_sub, zero_mul, add_zero, map_one] at h1'
      rwa [← h1']
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (MvPolynomial.X i₀ : R)) S] at h1_mem
    obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, hEq⟩ := h1_mem
    rw [one_mul] at hEq
    have hpow : ∃ m : ℕ, (MvPolynomial.X i₀ : R) ^ m * (MvPolynomial.X i₀ : R) ^ n =
        (MvPolynomial.X i₀ : R) ^ m * a := by
      have := (IsLocalization.eq_iff_exists (Submonoid.powers (MvPolynomial.X i₀ : R)) S).mp hEq
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := this
      exact ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hpow
    have hmem_pow : (MvPolynomial.X i₀ : R) ^ (m + n) ∈ y.asHomogeneousIdeal.toIdeal := by
      rw [pow_add, hm]; exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _ ha
    exact hi₀ (y.isPrime.mem_of_pow_mem (m + n) hmem_pow)
  -- Step 3: Nullstellensatz gives `ev : R →ₐ[k] k` killing `Q`, giving `v ≠ 0` and `y ≤ [v]`.
  obtain ⟨M, hM_max, hQM⟩ := Ideal.exists_le_maximal Q hQ_ne_top
  obtain ⟨ev, hev_ker⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
  have hev : ∀ x ∈ Q, ev x = 0 := fun x hx =>
    RingHom.mem_ker.mp (hev_ker.symm ▸ hQM hx)
  let v : Fin (N + 1) → k := fun i => ev (MvPolynomial.X i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ev (MvPolynomial.X i₀ - 1) = 0 := hev _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [map_sub, map_one] at h1
    have hi0_zero : ev (MvPolynomial.X i₀) = 0 := congrFun hv0 i₀
    rw [hi0_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  let z : projSpace k N := (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k)
  have hev_eq : ∀ p : R, ev p = MvPolynomial.eval v p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; simp
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p i hp => simp [map_mul, hp, v]
  have hy_le_z : y.asHomogeneousIdeal.toIdeal ≤ z.asHomogeneousIdeal.toIdeal := by
    intro p hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun d _ => ?_
    have hpd : MvPolynomial.homogeneousComponent d p ∈ y.asHomogeneousIdeal.toIdeal := by
      have h1 := y.asHomogeneousIdeal.is_homogeneous' d hp
      have h2 : (((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) p) d : R)) =
          MvPolynomial.homogeneousComponent d p :=
        MvPolynomial.weightedDecomposition.decompose'_apply k (1 : Fin (N + 1) → ℕ) p d
      rwa [h2] at h1
    have hev0 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) = 0 := by
      rw [← hev_eq]; exact hev _ (Ideal.mem_sup_left hpd)
    have hproj0 : projVecGradedHom (k := k) v (MvPolynomial.homogeneousComponent d p) = 0 := by
      rw [projVecGradedHom_of_isHomogeneous v (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      have : MvPolynomial.aeval v (MvPolynomial.homogeneousComponent d p) = 0 := hev0
      rw [this, map_zero, zero_mul]
    change projVecGradedHom (k := k) v (MvPolynomial.homogeneousComponent d p) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal
    rw [hproj0]; exact Ideal.zero_mem _
  -- Step 4: Since `{y}` is closed, `y ≤ z` implies `z ∈ closure {y} = {y}`, hence `y = z`.
  have hz_mem : z ∈ closure ({y} : Set (projSpace k N)) := by
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨_, ⟨f, rfl⟩, hzf, hfU⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open hzU hU
    refine ⟨y, hfU ?_, Set.mem_singleton y⟩
    exact fun hyf => hzf (hy_le_z hyf)
  rw [hy.closure_eq, Set.mem_singleton_iff] at hz_mem
  exact ⟨v, hv_ne, hz_mem.symm⟩

/-- If `O` is a projective Zariski-closed cone containing every `ρ(g) u₀`, then every `k`-rational
point `[v]` lying in the Zariski closure of `Set.range (projSpaceOrbit ρ u₀ hu₀).base` satisfies
`v ∈ O`. -/
lemma mem_of_projPoint_mem_closure_projSpaceOrbit {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {N : ℕ} (ρ : Comodule k A (Fin (N + 1) → k)) (u₀ : Fin (N + 1) → k) (hu₀ : u₀ ≠ 0)
    {O : Set (Fin (N + 1) → k)} (hO : IsProjectiveClosed O)
    (horb_sub : ∀ g : WithConv (A →ₐ[k] k), ρ.toAutHom g u₀ ∈ O)
    {v : Fin (N + 1) → k} (hv : v ≠ 0)
    (hmem : (projPoint k N v hv).base (IsLocalRing.closedPoint k) ∈
      closure (Set.range (projSpaceOrbit ρ u₀ hu₀).base)) :
    v ∈ O := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  obtain ⟨F_hom, hF_deg, hF_eq⟩ := isProjectiveClosed_exists_homogeneous hO
  rw [hF_eq v hv]
  intro f hf
  obtain ⟨d, _, hf_deg⟩ := hF_deg f hf
  let w : Fin (N + 1) → A := fun i =>
    ∑ j : Fin (N + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j * algebraMap k A (u₀ j)
  have hwf_zero : MvPolynomial.aeval w f = 0 := by
    have hnil : IsNilpotent (MvPolynomial.aeval w f) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      have hgv : (fun i => φ (w i)) = ρ.toAutHom g u₀ := by
        ext i
        have := eval_orbitCoord ρ u₀ g i
        simpa [orbitCoord, w, g] using this
      have hmap : φ (MvPolynomial.aeval w f) = MvPolynomial.eval (fun i => φ (w i)) f := by
        change φ (MvPolynomial.aeval w f) = MvPolynomial.aeval (fun i => φ (w i)) f
        rw [algHom_comp_aeval]
        rfl
      rw [hmap, hgv]
      exact (hF_eq _ (hO.ne_zero _ (horb_sub g))).mp (horb_sub g) f hf
    exact hnil.eq_zero
  have hf_in_v : f ∈ ((projPoint k N v hv).base (IsLocalRing.closedPoint k)).asHomogeneousIdeal.toIdeal := by
    by_contra hnot
    have hopen : IsOpen (ProjectiveSpectrum.basicOpen 𝒜 f).1 :=
      (ProjectiveSpectrum.basicOpen 𝒜 f).isOpen
    obtain ⟨_, hp, p, rfl⟩ := (mem_closure_iff.mp hmem) _ hopen hnot
    apply hp
    change projVecGradedHom (k := k) w f ∈
      (((projSpaceUnitIso A).inv.base p).asHomogeneousIdeal).toIdeal
    rw [projVecGradedHom_of_isHomogeneous w hf_deg, hwf_zero, map_zero, zero_mul]
    exact Ideal.zero_mem _
  have hq0_X_not : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∉
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
    intro hX
    apply ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).not_irrelevant_le
    change ((MvPolynomial.homogeneousSubmodule (Fin 1) k)₊).toIdeal ≤ _
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro e he g hg
    have hg_eq : g = MvPolynomial.C (g.coeff (Finsupp.single 0 e)) * (MvPolynomial.X 0) ^ e := by
      ext mon
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hmon : mon = Finsupp.single 0 (mon 0) := Finsupp.ext fun i => by fin_cases i; simp
      by_cases hme : mon 0 = e
      · have h1 : Finsupp.single (0 : Fin 1) e = mon := by rw [← hme, ← hmon]
        simp [h1]
      · have h1 : Finsupp.single (0 : Fin 1) e ≠ mon := fun h => hme (by simpa using congrArg (fun m => m 0) h.symm)
        simp only [Ne.symm h1, ↓reduceIte]
        by_contra hnz
        have hd0 : ∑ i : Fin 1, mon i = e := by
          rw [mul_zero] at hnz
          rw [← weight_one_eq_sum]; exact hg hnz
        rw [Fin.sum_univ_one] at hd0
        exact hme hd0
    rw [hg_eq, show e = (e - 1) + 1 by omega, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hX)
  change projVecGradedHom (k := k) v f ∈
    (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal at hf_in_v
  rw [projVecGradedHom_of_isHomogeneous v hf_deg] at hf_in_v
  have hC_mem : MvPolynomial.C (MvPolynomial.aeval v f) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal :=
    ((((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime).mem_or_mem hf_in_v).resolve_right
      (fun h => hq0_X_not (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime.mem_of_pow_mem d h))
  by_contra hne
  have hne' : MvPolynomial.aeval v f ≠ 0 := hne
  have h1 : (1 : MvPolynomial (Fin 1) k) ∈
      (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
    have : (1 : MvPolynomial (Fin 1) k) =
        MvPolynomial.C (MvPolynomial.aeval v f)⁻¹ * MvPolynomial.C (MvPolynomial.aeval v f) := by
      rw [← map_mul, inv_mul_cancel₀ hne', map_one]
    rw [this]; exact Ideal.mul_mem_left _ _ hC_mem
  exact ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- For any morphism `f : Y ⟶ X` with dense range into a reduced scheme `X`, the induced ring
homomorphism `f.app U : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ U)` is injective on every open `U`. -/
lemma app_injective_of_isReduced_of_denseRange {X Y : Scheme.{u}} [IsReduced X]
    (f : Y ⟶ X) (hd : DenseRange f.base) (U : X.Opens) :
    Function.Injective (f.app U).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
  by_contra hne
  have hne' : (X.basicOpen x : Set X).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun hemp => hne (SetLike.ext' hemp)
  obtain ⟨y, hy⟩ := hd.exists_mem_open (X.basicOpen x).isOpen hne'
  have hy' : y ∈ Y.basicOpen ((f.app U) x) := by
    rw [← Scheme.Hom.preimage_basicOpen]
    exact hy
  have hbot : Y.basicOpen ((f.app U) x) = ⊥ := by
    rw [hx, Scheme.basicOpen_zero]
  rw [hbot] at hy'
  exact hy'

/-- Pulling back a degree-0 constant `a ∈ A` from `Spec ↧A` to `Proj A[T] = projSpace A 0` and
restricting to `D₊(s)` (`s ∈ ℬ 1`) equals `Proj.awayToSection ℬ s (fromZeroRingHom ℬ _ (C a))`. -/
lemma awayToSection_fromZeroRingHom_eq {A : Type u} [CommRing A]
    (s : MvPolynomial (Fin 1) A) (hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin 1) A 1)
    (a : A) :
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 1) A) s)
      (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 1) A)
        (Submonoid.powers s) (projZeroEquiv A (Fin 1) a)) =
    ((projSpaceToSpec A 0).appLE ⊤
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 1) A) s) (by exact le_top))
      ((Scheme.ΓSpecIso ↧A).inv a) := by
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin 1) A
  let V := Proj.basicOpen ℬ s
  have hι := Proj.awayι_toSpecZero ℬ s hs zero_lt_one
  have hcomp : Proj.awayι ℬ s hs zero_lt_one ≫ projSpaceToSpec A 0 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)).comp
          (projZeroEquiv A (Fin 1)).toRingHom)) := by
    change Proj.awayι ℬ s hs zero_lt_one ≫ Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (projZeroEquiv A (Fin 1)).toRingHom) = _
    rw [← Category.assoc, hι, ← Spec.map_comp]
    rfl
  have _ : IsIso (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop :=
    ⟨(Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop,
      by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]⟩
  apply (ConcreteCategory.bijective_of_isIso
    (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)).1
  have hRHS :
      (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        (((projSpaceToSpec A 0).appLE ⊤ V (by exact le_top)) ((Scheme.ΓSpecIso ↧A).inv a)) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a) := by
    have happ := congrArg Scheme.Hom.appTop hcomp
    simp only [Scheme.Hom.comp_appTop, Proj.awayι] at happ
    have hfac : ((projSpaceToSpec A 0).appLE ⊤ V (by exact le_top)) ≫ V.topIso.inv =
        (projSpaceToSpec A 0).appTop ≫ V.ι.appTop := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.Opens.topIso, Scheme.Opens.ι_appTop,
        Category.assoc]
      congr 1
    rw [← ConcreteCategory.comp_apply, ← Category.assoc, hfac]
    have h1 : (Scheme.ΓSpecIso ↧A).inv ≫ (projSpaceToSpec A 0).appTop ≫ V.ι.appTop ≫
        (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
        CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)).comp
          (projZeroEquiv A (Fin 1)).toRingHom) := by
      rw [← Category.assoc (V.ι.appTop), ← Category.assoc (projSpaceToSpec A 0).appTop, happ,
        ← Category.assoc (Scheme.ΓSpecIso ↧A).inv, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 := ConcreteCategory.congr_hom h1 a
    exact h2
  have hLHS :
      (V.topIso.inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        ((Proj.awayToSection ℬ s)
          (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a))) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s) (projZeroEquiv A (Fin 1) a) := by
    have h1 : Proj.awayToSection ℬ s ≫ V.topIso.inv ≫
        (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).inv.appTop ≫ (Scheme.ΓSpecIso _).hom = 𝟙 _ := by
      have hspec : (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop =
          (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection ℬ s ≫ V.topIso.inv :=
        Proj.basicOpenToSpec_app_top ℬ s
      have hcancel : Proj.awayToSection ℬ s ≫ V.topIso.inv =
          (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenIsoSpec ℬ s hs zero_lt_one).hom.appTop := by
        rw [hspec, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [← Category.assoc (Proj.awayToSection ℬ s), hcancel, Category.assoc, ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
        ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    exact ConcreteCategory.congr_hom h1 _
  rw [hLHS, hRHS]

/-- **Unipotence Criterion (Borel–Chevalley)**: if a Borel subgroup `Spec (A ⧸ I_B)` of a connected
linear algebraic group `G = Spec A` consists entirely of unipotent elements, then `I_B = ⊥`, i.e.,
`G = B` is unipotent. -/
theorem isUnipotent_of_trivial_maximalTorus {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (hB_unip : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g → IsUnipotentPoint g) :
    I_B = ⊥ := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩ := hB
  -- Step 1: Chevalley semi-invariant `w₀` for `I_B`. Since `B` is unipotent, `B` FIXES `w₀`.
  obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hfix : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ ρ₁.toAutHom g w₀ = w₀ := fun g => by
    constructor
    · intro hg
      obtain ⟨c, hc⟩ := (hchevk g).mp hg
      have hunip : IsUnipotentElem (ρ₁.toAutHom g) := by
        have hgu : g = jordanUnipotent g := hB_unip g hg
        rw [hgu]; exact (jordan_comodule ρ₁ g).2.1
      obtain ⟨r, hr⟩ := hunip
      have hpow : ∀ m : ℕ, (((ρ₁.toAutHom g).toLinearMap - (1 : Module.End k (Fin (N₁ + 1) → k))) ^ m) w₀ =
          (c - 1) ^ m • w₀ := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, one_apply_eq_self]
          have hgw : (ρ₁.toAutHom g).toLinearMap w₀ = c • w₀ := hc
          rw [hgw, show c • w₀ - w₀ = (c - 1) • w₀ by rw [sub_smul, one_smul], smul_smul, pow_succ']
          ring_nf
      have h0 : (c - 1) ^ r • w₀ = 0 := by
        have hr' : ((ρ₁.toAutHom g).toLinearMap - (1 : Module.End k (Fin (N₁ + 1) → k))) ^ r = 0 := hr
        rw [← hpow r, hr']; rfl
      have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hw₀_ne))
      rw [hc, hc1, one_smul]
    · intro hgw
      exact (hchevk g).mpr ⟨1, by rw [hgw, one_smul]⟩
  -- Step 2: Add a trivial 0-th coordinate to `ρ₁`, forming `ρ1_ext` on `Fin (N₁ + 2) → k` and `w0_ext = (1, w₀)`.
  let M_ext : Matrix (Fin (N₁ + 2)) (Fin (N₁ + 2)) A := Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (1 : A) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : A) (fun j' => ρ₁.matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j') j)
      i
  let ρ1_ext : Comodule k A (Fin (N₁ + 2) → k) :=
    comoduleOfMatrix M_ext
      (fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Matrix.one_apply_eq]
          exact Bialgebra.counit_one
        · simp [M_ext, (Fin.succ_ne_zero j').symm]
        · simp [M_ext]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj]
          exact ρ₁.counit_matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j')
      (fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.sum_univ_succ, Fin.cases_succ,
            TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero]
          exact Bialgebra.comul_one
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero,
            Fin.sum_univ_succ, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            Finset.sum_const_zero, add_zero]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, map_zero,
            Fin.sum_univ_succ, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            Finset.sum_const_zero, add_zero]
        · simp only [M_ext, Matrix.of_apply, Fin.cases_succ]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, TensorProduct.zero_tmul, zero_add]
          exact ρ₁.comul_matrixCoeff (Pi.basisFun k (Fin (N₁ + 1))) i' j')
  let w0_ext : Fin (N₁ + 2) → k := Fin.cons 1 w₀
  have hw0_ext_ne : w0_ext ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w0_ext] using congrFun h 0)
  have hact_ext : ∀ (g : WithConv (A →ₐ[k] k)),
      ρ1_ext.toAutHom g w0_ext = Fin.cons 1 (ρ₁.toAutHom g w₀) := fun g => by
    ext i
    rw [comoduleOfMatrix_toAutHom_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [M_ext, w0_ext, Fin.sum_univ_succ]
    · simp only [M_ext, Matrix.of_apply, Fin.cases_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, map_zero, zero_mul, zero_add, w0_ext, Fin.cons_succ]
      have := eval_orbitCoord ρ₁ w₀ g i'
      simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  have hstab_ext : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ1_ext w0_ext := fun g => by
    rw [hfix g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ1_ext.toAutHom g w0_ext = c • w0_ext
    rw [hact_ext g]
    constructor
    · intro hg; exact ⟨1, one_ne_zero, by rw [hg, one_smul]⟩
    · rintro ⟨c, _, hc⟩
      have hc1 : c = 1 := by
        have := congrFun hc 0
        simpa [w0_ext] using this.symm
      ext j
      have := congrFun hc j.succ
      simpa [w0_ext, hc1] using this
  -- Step 3: Tensor with a closed Borel orbit `(mF, ρF, v₀)` to obtain a proper integral quotient `X`.
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, _, hO_cl⟩ :=
    exists_closed_orbit_tensor_with_borel I_B ⟨hB_hopf, hB_dom, hB_solv, hB_min⟩
      ρ1_ext w0_ext hw0_ext_ne hstab_ext
  let M : ℕ := mF * (N₁ + 2)
  have hM_pos : 0 < M := Nat.mul_pos hmF (Nat.succ_pos _)
  let N : ℕ := M - 1
  have hN1 : N + 1 = M := Nat.sub_add_cancel hM_pos
  let eIdx : Fin mF × Fin (N₁ + 2) ≃ Fin (N + 1) := finProdFinEquiv.trans (finCongr hN1.symm)
  let ρ_raw := tensorComoduleFin ρF ρ1_ext
  let u_raw := tensorVecFin v₀ w0_ext
  let ρ_X : Comodule k A (Fin (N + 1) → k) :=
    comoduleOfMatrix
      (Matrix.of fun p q => ρ_raw.matrixCoeff (Pi.basisFun k (Fin M)) (finCongr hN1 p) (finCongr hN1 q))
      (fun p q => by
        dsimp only [Matrix.of_apply]
        rw [ρ_raw.counit_matrixCoeff]
        simp [Matrix.one_apply])
      (fun p q => by
        dsimp only [Matrix.of_apply]
        rw [ρ_raw.comul_matrixCoeff]
        exact (Equiv.sum_comp (finCongr hN1) _).symm)
  let u₀ : Fin (N + 1) → k := fun p => u_raw (finCongr hN1 p)
  have hu₀_ne : u₀ ≠ 0 := fun h => tensorVecFin_ne_zero hv₀_ne hw0_ext_ne
    (funext fun q => by simpa [u₀] using congrFun h (finCongr hN1.symm q))
  have hact_X : ∀ (g : WithConv (A →ₐ[k] k)) (p : Fin (N + 1)),
      (ρ_X.toAutHom g u₀) p = (ρ_raw.toAutHom g u_raw) (finCongr hN1 p) := fun g p => by
    rw [comoduleOfMatrix_toAutHom_apply]
    simp only [Matrix.of_apply, u₀]
    rw [Equiv.sum_comp (finCongr hN1)
      (fun l => g.ofConv (ρ_raw.matrixCoeff (Pi.basisFun k (Fin M)) (finCongr hN1 p) l) * u_raw l)]
    have := eval_orbitCoord ρ_raw u_raw g (finCongr hN1 p)
    simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  let O_X : Set (Fin (N + 1) → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ }
  have hOX_cl : IsProjectiveClosed O_X := by
    obtain ⟨F, hF⟩ := hO_cl.exists_polys
    let ren : MvPolynomial (Fin M) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      MvPolynomial.rename (finCongr hN1.symm)
    refine ⟨⟨u₀, 1, 1, one_ne_zero, by simp⟩, ?_, ?_, ⟨ren '' F, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      exact hu₀_ne ((ρ_X.toAutHom g).injective ((smul_eq_zero.mp h0).resolve_left hc |>.trans (map_zero _).symm))
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu_ne
      let u' : Fin M → k := fun q => u (finCongr hN1.symm q)
      have hu'_ne : u' ≠ 0 := fun h => hu_ne (funext fun p => by simpa [u'] using congrFun h (finCongr hN1 p))
      have hmem_iff : u ∈ O_X ↔ ∃ (c : k) (g : WithConv (A →ₐ[k] k)),
          c ≠ 0 ∧ u' = c • ρ_raw.toAutHom g u_raw := by
        constructor
        · rintro ⟨c, g, hc, rfl⟩
          refine ⟨c, g, hc, funext fun q => ?_⟩
          simp only [u', Pi.smul_apply, smul_eq_mul, hact_X]
          have hq : finCongr hN1 (finCongr hN1.symm q) = q := Fin.ext rfl
          rw [hq]
        · rintro ⟨c, g, hc, hEq⟩
          refine ⟨c, g, hc, funext fun p => ?_⟩
          have := congrFun hEq (finCongr hN1 p)
          simpa [u', hact_X] using this
      rw [hmem_iff]
      refine (hF u' hu'_ne).trans ?_
      constructor
      · rintro hall _ ⟨f, hf, rfl⟩
        rw [MvPolynomial.eval_rename]
        exact hall f hf
      · intro hall f hf
        have h1 := hall (ren f) ⟨f, hf, rfl⟩
        rwa [MvPolynomial.eval_rename] at h1
  -- Step 4: Form the proper integral subscheme `X ⊆ ℙ^N_k` with dominant `orb' : Spec A ⟶ X`.
  let orb : Spec ↧A ⟶ projSpace k N := projSpaceOrbit ρ_X u₀ hu₀_ne
  let Z_cl : TopologicalSpace.Closeds (projSpace k N) := ⟨closure (Set.range orb.base), isClosed_closure⟩
  let I_X := Scheme.IdealSheafData.vanishingIdeal Z_cl
  let X : Scheme.{u} := I_X.subscheme
  let ιX : X ⟶ projSpace k N := I_X.subschemeι
  let fX : X ⟶ Spec ↧k := ιX ≫ projSpaceToSpec k N
  let orb' : Spec ↧A ⟶ X := liftToVanishingIdealSubscheme Z_cl orb subset_closure
  have horb'_comp : orb' ≫ ιX = orb := IsClosedImmersion.lift_fac _ _ _
  have _ : IsReduced X := isReduced_vanishingIdeal_subscheme Z_cl
  have _ : IsProper fX := isProper_subschemeι_comp (projSpaceToSpec k N) I_X
  have _ : TopologicalSpace.NoetherianSpace X := noetherianSpace_of_locallyOfFiniteType_over_field fX
  have hrange_ιX : Set.range ιX.base = (Z_cl : Set (projSpace k N)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hd_orb' : DenseRange orb'.base := by
    rw [denseRange_iff_closure_range]
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx_Z : ιX.base x ∈ closure (Set.range orb.base) := by
      have : ιX.base x ∈ Set.range ιX.base := ⟨x, rfl⟩
      rwa [hrange_ιX] at this
    rw [mem_closure_iff]
    intro U hU hxU
    have hcl := ιX.isClosedEmbedding.isInducing.isOpen_iff.mp hU
    obtain ⟨V, hV, rfl⟩ := hcl
    obtain ⟨_, hpV, ⟨p, rfl⟩⟩ := (mem_closure_iff.mp hx_Z) V hV hxU
    refine ⟨orb'.base p, ?_, ⟨p, rfl⟩⟩
    change ιX.base (orb'.base p) ∈ V
    have : ιX.base (orb'.base p) = orb.base p := by
      change (orb' ≫ ιX).base p = _; rw [horb'_comp]
    rwa [this]
  have _ : IrreducibleSpace X := by
    have hirr : IsIrreducible (Set.range orb'.base) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (X := Spec ↧A)).image orb'.base
        orb'.continuous.continuousOn
    have huniv : IsIrreducible (Set.univ : Set X) := by
      rw [← hd_orb'.closure_eq]; exact hirr.closure
    exact { isPreirreducible_univ := huniv.isPreirreducible, toNonempty := ⟨huniv.nonempty.some⟩ }
  have _ : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  -- Step 5: Show that the open sets `U i := ιX⁻¹(D₊(X (eIdx (i, 0))))` cover `X`.
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let V : Fin mF → (projSpace k N).Opens := fun i =>
    Proj.basicOpen 𝒜 (MvPolynomial.X (eIdx (i, 0)))
  let U : Fin mF → X.Opens := fun i => ιX ⁻¹ᵁ V i
  have hcover : (⊤ : X.Opens) ≤ ⨆ i : Fin mF, U i := by
    by_contra hnot
    let C : Set X := ((⨆ i : Fin mF, U i : X.Opens) : Set X)ᶜ
    have hC_cl : IsClosed C := (⨆ i : Fin mF, U i).isOpen.isClosed_compl
    have hC_ne : C.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp => by
      apply hnot; intro x _; by_contra hx
      have : x ∈ C := hx; rw [hemp] at this; exact this
    obtain ⟨x₀, hx₀_C, hx₀_cl⟩ : ∃ x₀ ∈ C, IsClosed ({x₀} : Set X) := by
      have hmin := (wellFounded_lt (α := TopologicalSpace.Closeds X)).has_min
        { S : TopologicalSpace.Closeds X | (S : Set X) ⊆ C ∧ (S : Set X).Nonempty }
        ⟨⟨C, hC_cl⟩, Set.Subset.rfl, hC_ne⟩
      obtain ⟨S, ⟨hSC, ⟨x₀, hx₀S⟩⟩, hS_min⟩ := hmin
      refine ⟨x₀, hSC hx₀S, ?_⟩
      have hcl_eq : ∀ y ∈ (S : Set X), closure ({y} : Set X) = (S : Set X) := fun y hy => by
        let Cy : TopologicalSpace.Closeds X := ⟨closure ({y} : Set X), isClosed_closure⟩
        have hCy_le : Cy ≤ S := S.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
        have hCy_eq : Cy = S := by
          by_contra hne
          exact hS_min Cy ⟨(SetLike.coe_subset_coe.mpr hCy_le).trans hSC, ⟨y, subset_closure rfl⟩⟩
            (lt_of_le_of_ne hCy_le hne)
        exact congrArg SetLike.coe hCy_eq
      have hsing : closure ({x₀} : Set X) = {x₀} := by
        ext y; constructor
        · intro hy
          by_contra hy_ne
          have hyS : y ∈ (S : Set X) := hcl_eq x₀ hx₀S ▸ hy
          have hx_in_y : x₀ ∈ closure ({y} : Set X) := (hcl_eq y hyS).symm ▸ hx₀S
          have hspec1 : y ⤳ x₀ := specializes_iff_mem_closure.mpr hx_in_y
          have hspec2 : x₀ ⤳ y := specializes_iff_mem_closure.mpr hy
          exact hy_ne (Set.mem_singleton_iff.mpr (hspec1.antisymm hspec2).eq)
        · intro hy; exact subset_closure hy
      rw [← hsing]; exact isClosed_closure
    have hy₀_cl : IsClosed ({ιX.base x₀} : Set (projSpace k N)) := by
      rw [← Set.image_singleton]
      exact ιX.isClosedEmbedding.isClosedMap _ hx₀_cl
    obtain ⟨v, hv_ne, hv_eq⟩ := projSpace_closedPoint_eq_projPoint (ιX.base x₀) hy₀_cl
    have hv_cl : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) ∈
        closure (Set.range orb.base) := by
      rw [← hv_eq]
      have : ιX.base x₀ ∈ Set.range ιX.base := ⟨x₀, rfl⟩
      rwa [hrange_ιX] at this
    have hv_O : v ∈ O_X := mem_of_projPoint_mem_closure_projSpaceOrbit ρ_X u₀ hu₀_ne hOX_cl
      (fun g => ⟨1, g, one_ne_zero, by simp⟩) hv_ne hv_cl
    obtain ⟨c, g, hc, rfl⟩ := hv_O
    have hFg_ne : ρF.toAutHom g v₀ ≠ 0 :=
      fun h => hv₀_ne ((ρF.toAutHom g).injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i : Fin mF, (ρF.toAutHom g v₀) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hFg_ne (funext hall)
    have hcoord_ne : (c • ρ_X.toAutHom g u₀) (eIdx (i, 0)) ≠ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, hact_X]
      have hidx : finCongr hN1 (eIdx (i, 0)) = finProdFinEquiv (i, 0) := by simp [eIdx]
      rw [hidx, tensorComoduleFin_toAutHom, tensorVecFin, Equiv.symm_apply_apply, hact_ext g,
        Fin.cons_zero, mul_one]
      exact mul_ne_zero hc hi
    have hx₀_Ui : x₀ ∈ U i := by
      change (MvPolynomial.X (eIdx (i, 0)) : MvPolynomial (Fin (N + 1)) k) ∉
        (ιX.base x₀).asHomogeneousIdeal.toIdeal
      rw [hv_eq]
      intro hmem
      have hdeg1 : (MvPolynomial.X (eIdx (i, 0)) : MvPolynomial (Fin (N + 1)) k).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X k _
      change projVecGradedHom (k := k) (c • ρ_X.toAutHom g u₀) (MvPolynomial.X (eIdx (i, 0))) ∈
        (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal at hmem
      rw [projVecGradedHom_of_isHomogeneous _ hdeg1, MvPolynomial.aeval_X, pow_one] at hmem
      have h1_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∈
          (((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).asHomogeneousIdeal).toIdeal := by
        have hEq : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) =
            MvPolynomial.C ((c • ρ_X.toAutHom g u₀) (eIdx (i, 0)))⁻¹ *
              (MvPolynomial.C ((c • ρ_X.toAutHom g u₀) (eIdx (i, 0))) * MvPolynomial.X 0) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoord_ne, map_one, one_mul]
        rw [hEq]; exact Ideal.mul_mem_left _ _ hmem
      apply ((projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)).not_irrelevant_le
      change ((MvPolynomial.homogeneousSubmodule (Fin 1) k)₊).toIdeal ≤ _
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro e he g_p hg_p
      have hg_eq : g_p = MvPolynomial.C (g_p.coeff (Finsupp.single 0 e)) * (MvPolynomial.X 0) ^ e := by
        ext mon
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hmon : mon = Finsupp.single 0 (mon 0) := Finsupp.ext fun l => by fin_cases l; simp
        by_cases hme : mon 0 = e
        · have h1 : Finsupp.single (0 : Fin 1) e = mon := by rw [← hme, ← hmon]
          simp [h1]
        · have h1 : Finsupp.single (0 : Fin 1) e ≠ mon := fun h => hme (by simpa using congrArg (fun m => m 0) h.symm)
          simp only [Ne.symm h1, ↓reduceIte]
          by_contra hnz
          have hd0 : ∑ l : Fin 1, mon l = e := by
            rw [mul_zero] at hnz
            rw [← weight_one_eq_sum]; exact hg_p hnz
          rw [Fin.sum_univ_one] at hd0
          exact hme hd0
      rw [hg_eq, show e = (e - 1) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h1_mem)
    exact hx₀_C (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx₀_Ui⟩)
  -- Step 6: For every `j : Fin (N₁ + 1)`, glue `X(i, j.succ) / X(i, 0)` on `X` to a global section.
  let wX : Fin (N + 1) → A := fun p =>
    ∑ q : Fin (N + 1), ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) p q * algebraMap k A (u₀ q)
  have hwX_factor : ∀ (i : Fin mF) (j : Fin (N₁ + 1)),
      wX (eIdx (i, j.succ)) = wX (eIdx (i, 0)) * orbitCoord ρ₁ w₀ j := fun i j => by
    have hnil : IsNilpotent (wX (eIdx (i, j.succ)) - wX (eIdx (i, 0)) * orbitCoord ρ₁ w₀ j) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      have h1 : ∀ p, φ (wX p) = (ρ_X.toAutHom g u₀) p := fun p => by
        simpa [wX, orbitCoord, g] using eval_orbitCoord ρ_X u₀ g p
      rw [map_sub, map_mul, h1, h1, eval_orbitCoord ρ₁ w₀ g j, hact_X, hact_X]
      have hidx1 : finCongr hN1 (eIdx (i, j.succ)) = finProdFinEquiv (i, j.succ) := by simp [eIdx]
      have hidx0 : finCongr hN1 (eIdx (i, 0)) = finProdFinEquiv (i, 0) := by simp [eIdx]
      rw [hidx1, hidx0, tensorComoduleFin_toAutHom, tensorVecFin, tensorVecFin,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hact_ext g, Fin.cons_zero, Fin.cons_succ]
      ring
    exact sub_eq_zero.mp hnil.eq_zero
  have horb_const : ∀ j : Fin (N₁ + 1), ∃ c : k, orbitCoord ρ₁ w₀ j = algebraMap k A c := by
    intro j
    let a_j : A := orbitCoord ρ₁ w₀ j
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 1) A
    let secP : ∀ i : Fin mF, Γ(projSpace k N, V i) := fun i =>
      Proj.awayToSection 𝒜 (MvPolynomial.X (eIdx (i, 0)))
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
          (MvPolynomial.X (eIdx (i, j.succ)))
          (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))
    let t : ∀ i : Fin mF, Γ(X, U i) := fun i => (ιX.app (V i)) (secP i)
    have hpull : ∀ i : Fin mF,
        (orb'.app (U i)) (t i) =
          (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j) := by
      intro i
      have heq_pre : orb' ⁻¹ᵁ U i = orb ⁻¹ᵁ V i := by rw [← horb'_comp]; rfl
      have hcomp_app : (orb'.app (U i)) (t i) =
          (Spec ↧A).presheaf.map (eqToHom heq_pre).op ((orb.app (V i)) (secP i)) := by
        have hcongr : ∀ {f g : Spec ↧A ⟶ projSpace k N} (h : f = g),
            f.app (V i) = g.app (V i) ≫ (Spec ↧A).presheaf.map (eqToHom (by rw [h])).op := by
          rintro f _ rfl; simp
        have h2 := ConcreteCategory.congr_hom (hcongr horb'_comp) (secP i)
        simp only [Scheme.Hom.comp_app, ConcreteCategory.comp_apply] at h2
        exact h2
      rw [hcomp_app]
      let φw := projVecGradedHom (k := k) wX
      have hwX_span : Ideal.span (Set.range wX) = ⊤ := by
        by_contra hne
        obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
        obtain ⟨φ, hφ_ker⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
        have hzero : ρ_X.toAutHom (WithConv.toConv φ) u₀ = 0 := funext fun p => by
          have hp : wX p ∈ M := hle (Ideal.subset_span ⟨p, rfl⟩)
          have h0 : φ (wX p) = 0 := by rw [← hφ_ker] at hp; exact hp
          simpa [wX, orbitCoord] using (eval_orbitCoord ρ_X u₀ (WithConv.toConv φ) p).symm.trans h0
        exact hu₀_ne ((ρ_X.toAutHom (WithConv.toConv φ)).injective (hzero.trans (map_zero _).symm))
      let hφw := projVecGradedHom_irrelevant (k := k) wX hwX_span
      have horb_eq : orb = (projSpaceUnitIso A).inv ≫ Proj.map φw hφw := rfl
      let s_i : MvPolynomial (Fin 1) A := φw (MvPolynomial.X (eIdx (i, 0)))
      have hs_i : s_i ∈ ℬ 1 := φw.map_mem (MvPolynomial.isHomogeneous_X k (eIdx (i, 0)))
      have hAway_eq :
          HomogeneousLocalization.Away.map φw (MvPolynomial.X (eIdx (i, 0)))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
              (MvPolynomial.X (eIdx (i, j.succ)))
              (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ)))) =
          HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s_i) (projZeroEquiv A (Fin 1) a_j) := by
        apply HomogeneousLocalization.val_injective
        have hL : (HomogeneousLocalization.Away.map φw (MvPolynomial.X (eIdx (i, 0)))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
              (MvPolynomial.X (eIdx (i, j.succ)))
              (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))).val =
            Localization.mk (S := Submonoid.powers s_i) (φw (MvPolynomial.X (eIdx (i, j.succ))))
              ⟨φw ((MvPolynomial.X (eIdx (i, 0))) ^ 1), ⟨1, by rw [map_pow]⟩⟩ := rfl
        have hR : (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s_i)
            (projZeroEquiv A (Fin 1) a_j)).val =
            Localization.mk (S := Submonoid.powers s_i) (MvPolynomial.C a_j) 1 := rfl
        rw [hL, hR, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, pow_one, s_i, φw,
          projVecGradedHom_apply, MvPolynomial.aeval_X, hwX_factor i j, map_mul]
        ring
      have hmap_sec :
          ((Proj.map φw hφw).appLE (V i) (Proj.basicOpen ℬ s_i) (by rfl)) (secP i) =
          ((projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp))
            ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp1 := ConcreteCategory.congr_hom
          (Proj.awayToSection_comp_appLE φw hφw (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))))
          (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X k (eIdx (i, 0))) 1
            (MvPolynomial.X (eIdx (i, j.succ)))
            (by rw [one_smul]; exact MvPolynomial.isHomogeneous_X k (eIdx (i, j.succ))))
        simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hcomp1
        rw [hcomp1, hAway_eq, awayToSection_fromZeroRingHom_eq s_i hs_i a_j]
      have hinv_top :
          ((projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i))
            (((projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp))
              ((Scheme.ΓSpecIso ↧A).inv a_j)) =
          (Spec ↧A).presheaf.map (homOfLE le_top : (projSpaceUnitIso A).inv ⁻¹ᵁ Proj.basicOpen ℬ s_i ⟶ ⊤).op
            ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp_id : (projSpaceUnitIso A).inv ≫ projSpaceToSpec A 0 = 𝟙 (Spec ↧A) :=
          (projSpaceUnitIso A).inv_hom_id
        have h1 : (projSpaceToSpec A 0).appLE ⊤ (Proj.basicOpen ℬ s_i) (by simp) ≫
            (projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i) =
            ((projSpaceUnitIso A).inv ≫ projSpaceToSpec A 0).appLE ⊤
              ((projSpaceUnitIso A).inv ⁻¹ᵁ Proj.basicOpen ℬ s_i) (by simp) := by
          simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
          rw [(projSpaceUnitIso A).inv.naturality (homOfLE (by simp : Proj.basicOpen ℬ s_i ≤ projSpaceToSpec A 0 ⁻¹ᵁ ⊤)).op]
          rfl
        rw [← ConcreteCategory.comp_apply, h1, hcomp_id]
        simp [Scheme.Hom.appLE]
      have horb_val : (orb.app (V i)) (secP i) =
          (Spec ↧A).presheaf.map (homOfLE le_top : orb ⁻¹ᵁ V i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j) := by
        have hcomp_orb : (orb.app (V i)) (secP i) =
            ((projSpaceUnitIso A).inv.app (Proj.basicOpen ℬ s_i)) (((Proj.map φw hφw).app (V i)) (secP i)) :=
          ConcreteCategory.congr_hom (Scheme.Hom.comp_app (projSpaceUnitIso A).inv (Proj.map φw hφw) (V i)) (secP i)
        have happ_eq : ((Proj.map φw hφw).app (V i)) (secP i) =
            ((Proj.map φw hφw).appLE (V i) (Proj.basicOpen ℬ s_i) (by rfl)) (secP i) := by
          simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
          have hid : (Proj ℬ).presheaf.map (homOfLE (by rfl : Proj.basicOpen ℬ s_i ≤ Proj.map φw hφw ⁻¹ᵁ V i)).op =
              𝟙 _ := (Proj ℬ).presheaf.map_id (Opposite.op (Proj.basicOpen ℬ s_i))
          exact (ConcreteCategory.congr_hom hid _).symm
        rw [hcomp_orb, happ_eq, hmap_sec, hinv_top]
        rfl
      rw [horb_val, ← ConcreteCategory.comp_apply, ← (Spec ↧A).presheaf.map_comp]
      rfl
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf U t := by
      intro i₁ i₂
      apply app_injective_of_isReduced_of_denseRange orb' hd_orb' (U i₁ ⊓ U i₂)
      have hnat : ∀ (i : Fin mF) (hinc : U i₁ ⊓ U i₂ ⟶ U i),
          (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map hinc.op (t i)) =
            (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ (U i₁ ⊓ U i₂) ⟶ ⊤).op
              ((Scheme.ΓSpecIso ↧A).inv a_j) := fun i hinc => by
        have hsq := orb'.naturality hinc.op
        have h1 := ConcreteCategory.congr_hom hsq (t i)
        simp only [ConcreteCategory.comp_apply] at h1
        change (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map hinc.op (t i)) = _
        rw [h1, hpull i, ← ConcreteCategory.comp_apply, ← (Spec ↧A).presheaf.map_comp]
        rfl
      change (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map (TopologicalSpace.Opens.infLELeft (U i₁) (U i₂)).op (t i₁)) =
        (orb'.app (U i₁ ⊓ U i₂)) (X.presheaf.map (TopologicalSpace.Opens.infLERight (U i₁) (U i₂)).op (t i₂))
      rw [hnat i₁ (TopologicalSpace.Opens.infLELeft (U i₁) (U i₂)),
        hnat i₂ (TopologicalSpace.Opens.infLERight (U i₁) (U i₂))]
    obtain ⟨s_j, hs_j, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hcover t hcompat
    have hcover_A : (⊤ : (Spec ↧A).Opens) ≤ ⨆ i : Fin mF, orb' ⁻¹ᵁ U i := fun p _ => by
      have hp : orb'.base p ∈ (⨆ i : Fin mF, U i : X.Opens) := hcover trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    have htop_eq : (orb'.appTop) s_j = (Scheme.ΓSpecIso ↧A).inv a_j := by
      refine (Spec ↧A).sheaf.eq_of_locally_eq' (fun i => orb' ⁻¹ᵁ U i) ⊤
        (fun i => homOfLE le_top) hcover_A _ _ fun i => ?_
      have hsq := orb'.naturality (homOfLE le_top : U i ⟶ ⊤).op
      have h1 := ConcreteCategory.congr_hom hsq s_j
      simp only [ConcreteCategory.comp_apply] at h1
      change (orb'.app (U i)) (X.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op s_j) =
        (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((orb'.appTop) s_j) at h1
      change (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((orb'.appTop) s_j) =
        (Spec ↧A).presheaf.map (homOfLE le_top : orb' ⁻¹ᵁ U i ⟶ ⊤).op ((Scheme.ΓSpecIso ↧A).inv a_j)
      have hs_i : (X.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op) s_j = t i := hs_j i
      rw [← h1, hs_i, hpull i]
    obtain ⟨c, hc⟩ := (algebraMap_globalSections_bijective_of_universallyClosed fX).2 s_j
    refine ⟨c, ?_⟩
    have hcomp_k : orb' ≫ fX = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
      change orb' ≫ ιX ≫ projSpaceToSpec k N = _
      rw [← Category.assoc, horb'_comp]
      exact projSpaceMorOfVec_toSpec _ _
    have hA_eq : ((Scheme.ΓSpecIso ↧A).inv) (algebraMap k A c) = (orb'.appTop) s_j := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
      have happ := congrArg Scheme.Hom.appTop hcomp_k
      rw [Scheme.Hom.comp_appTop] at happ
      have h1 : CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso ↧A).inv =
          (Scheme.ΓSpecIso ↧k).inv ≫ fX.appTop ≫ orb'.appTop := by
        rw [hnat, ← happ]
      have h2 := ConcreteCategory.congr_hom h1 c
      simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h2
      rw [h2]
      exact congrArg (orb'.appTop) hc
    rw [htop_eq] at hA_eq
    exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ↧A).inv).1 hA_eq).symm
  -- Step 7: Therefore `ρ₁(g) w₀ = w₀` for every `g ∈ G(k)`, so `I_B = ⊥`.
  have hall_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g := fun g => by
    rw [hfix g]
    ext j
    obtain ⟨c, hc⟩ := horb_const j
    have hg := eval_orbitCoord ρ₁ w₀ g j
    have h1 := eval_orbitCoord ρ₁ w₀ 1 j
    rw [hc, AlgHom.commutes] at hg h1
    rw [map_one] at h1
    exact hg.symm.trans h1
  rw [eq_bot_iff]
  intro a ha
  have hnil : IsNilpotent a :=
    isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => hall_kill (WithConv.toConv φ) a ha
  exact hnil.eq_zero

/-- **Central Maximal Torus Criterion**: if a connected linear algebraic group `G = Spec A` has a
maximal torus `I_T` that is CENTRAL in `G` (`centraliserIdeal k A I_T = ⊥`), then `G` is
**solvable**. -/
theorem isSolvable_of_central_maximalTorus {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T)
    (hT_cent : centraliserIdeal k A I_T = ⊥) :
    Group.IsSolvable (WithConv (A →ₐ[k] k)) := by
  classical
  have hT_comm : ∀ g t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → g * t * g⁻¹ = t := by
    intro g t ht
    have hkill : KillsIdeal k A (centraliserIdeal k A I_T) g := by
      rw [hT_cent]; intro a ha; rw [Ideal.mem_bot.mp ha, map_zero]
    have h1 := (killsIdeal_centraliserIdeal_iff k A I_T g).mp hkill k (AlgHom.id k k) t ht
    simpa using h1
  -- Since `T` is central, `T` is normal in `G`. Form the quotient `Ḡ = G / T = Spec Abar`.
  obtain ⟨Abar, _, _, _, _, incl, hinj, hsurj, hker_pts, _⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) I_T (fun g t ht => by
      rw [hT_comm g t ht]; exact ht)
  have _ : IsDomain Abar := Function.Injective.isDomain incl.toAlgHom.toRingHom hinj
  -- Let `I_Bbar` be a Borel of `Ḡ`. We show every `bbar ∈ Bbar(k)` is unipotent.
  obtain ⟨I_Bbar, hBbar, _⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := Abar)
  obtain ⟨hBb_hopf, hBb_dom, hBb_solv, hBb_min⟩ := hBbar
  have hBbar_unip : ∀ bbar : WithConv (Abar →ₐ[k] k),
      KillsIdeal k Abar I_Bbar bbar → IsUnipotentPoint bbar := by
    intro bbar hbbar
    let bbar_Q : WithConv ((Abar ⧸ I_Bbar) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ I_Bbar bbar.ofConv hbbar)
    let bs_Q := jordanSemisimple bbar_Q
    let bu_Q := jordanUnipotent bbar_Q
    let bs' := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Bbar) bs_Q
    let bu' := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Bbar) bu_Q
    have hmul_b : bbar = bs' * bu' := by
      dsimp only [bs', bu']; rw [← map_mul, ← jordan_mul bbar_Q]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    suffices hbs_Q_one : bs_Q = 1 by
      have hbs1 : bs' = 1 := by simp [bs', hbs_Q_one]
      rw [hmul_b, hbs1, one_mul]
      exact isUnipotentPoint_kPointsPullHom _ (isUnipotentPoint_jordanUnipotent bbar_Q)
    have _ : Algebra.FiniteType k (Abar ⧸ I_Bbar) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Bbar) Ideal.Quotient.mk_surjective
    obtain ⟨I_SbQ, hSbQ_hopf, hSbQ_dom, hSbQ_tor, hbs_kill, _⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (k := k) (A := Abar ⧸ I_Bbar) hBb_solv bs_Q
        (isSemisimplePoint_jordanSemisimple bbar_Q)
    let φS : Abar →ₐc[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      (Bialgebra.Quotient.mkBialgHom I_SbQ).comp (Bialgebra.Quotient.mkBialgHom I_Bbar)
    let I_Sbar : Ideal Abar := RingHom.ker φS.toAlgHom.toRingHom
    have hSbar_hopf : I_Sbar.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φS
    let eSbar_alg : (Abar ⧸ I_Sbar) ≃ₐ[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      Ideal.quotientKerAlgEquivOfSurjective (f := φS.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    have hSbar_dom : IsDomain (Abar ⧸ I_Sbar) :=
      Function.Injective.isDomain eSbar_alg.toRingHom eSbar_alg.injective
    let eSbar : (Abar ⧸ I_Sbar) ≃ₐc[k] ((Abar ⧸ I_Bbar) ⧸ I_SbQ) :=
      { __ := eSbar_alg
        map_smul' := map_smul eSbar_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (φS a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar a)
          rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φS.counit_comp a
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Sbar a)) =
            Coalgebra.comul (R := k) (φS a)
          rw [Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap =
              TensorProduct.map φS.toLinearMap φS.toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          change (TensorProduct.map eSbar_alg.toLinearMap eSbar_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap (Ideal.Quotient.mkₐ k I_Sbar).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
          rw [hc]
          exact LinearMap.congr_fun φS.map_comp_comul a }
    obtain ⟨rS, ⟨eDS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k)
      ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hSbQ_tor)
    let I_H : Ideal A := (Ideal.map incl.toAlgHom.toRingHom I_Sbar).radical
    obtain ⟨hH_hopf, hH_dom, hH_pts, _⟩ :=
      pullback_connected_of_connected_kernel (k := k) incl hsurj I_T hker_pts I_Sbar
    have hH_le_T : I_H ≤ I_T := by
      intro a ha
      have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let t := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (WithConv.toConv φ)
        have ht : KillsIdeal k A I_T t := fun x hx => by
          change φ (Ideal.Quotient.mk I_T x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have h1 : WithConv.toConv (t.ofConv.comp incl.toAlgHom) = 1 := (hker_pts t).mpr ht
        have hkill_H : KillsIdeal k A I_H t := (hH_pts t).mpr (by
          change KillsIdeal k Abar I_Sbar (WithConv.toConv (t.ofConv.comp incl.toAlgHom))
          rw [h1]; intro y hy
          change algebraMap k k (Coalgebra.counit (R := k) y) = 0
          rw [Submodule.IsCoideal.counit_eq_zero (I := I_Sbar.restrictScalars k) hy, map_zero])
        exact hkill_H a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) := by
      let πH : WithConv ((A ⧸ I_H) →ₐ[k] k) →* WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) :=
        { toFun := fun x =>
            let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x
            have hg : KillsIdeal k A I_H g := fun a ha => by
              change x.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
            WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g.ofConv.comp incl.toAlgHom) ((hH_pts g).mp hg))
          map_one' := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            change (1 : WithConv (A →ₐ[k] k)).ofConv (incl b) = _
            change algebraMap k k (Coalgebra.counit (R := k) (incl b)) =
              algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar b))
            rw [Bialgebra.Quotient.counit_mk]; exact congrArg (algebraMap k k) (LinearMap.congr_fun incl.counit_comp b)
          map_mul' := fun x₁ x₂ => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            let g₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₁
            let g₂ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₂
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv
              (map_mul (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)) x₁ x₂)) (incl b)
            change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₁ * x₂)).ofConv (incl b) = _
            rw [h1]
            have hmul_pull := AlgHom.congr_fun (congrArg WithConv.ofConv (map_mul (kPointsPullHom (k := k) incl) g₁ g₂)) b
            change (kPointsPullHom (k := k) incl (g₁ * g₂)).ofConv b = _
            rw [hmul_pull]
            let y₁ : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g₁.ofConv.comp incl.toAlgHom) ((hH_pts g₁).mp (fun a ha => by
              change x₁.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])))
            let y₂ : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_Sbar (g₂.ofConv.comp incl.toAlgHom) ((hH_pts g₂).mp (fun a ha => by
              change x₂.ofConv (Ideal.Quotient.mk I_H a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])))
            have hpull_eq : kPointsPullHom (k := k) incl g₁ * kPointsPullHom (k := k) incl g₂ =
                kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Sbar) (y₁ * y₂) := by
              rw [map_mul]; rfl
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpull_eq) b }
      have hSbar_comm : ∀ u v : WithConv ((Abar ⧸ I_Sbar) →ₐ[k] k), u * v = v * u := by
        intro u v
        let f := kPointsPullHom (k := k) (eSbar.trans eDS).symm.toBialgHom
        have hfinj : Function.Injective f := fun a b hab => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hab) ((eSbar.trans eDS) z)
          change a.ofConv ((eSbar.trans eDS).symm ((eSbar.trans eDS) z)) =
            b.ofConv ((eSbar.trans eDS).symm ((eSbar.trans eDS) z)) at h1
          rwa [(eSbar.trans eDS).symm_apply_apply] at h1
        have hdiag_comm : ∀ x y : WithConv (DiagHopf k (DiagM rS) →ₐ[k] k), x * y = y * x := by
          intro x y
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro p
          induction p using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | single m c =>
            have hc1 : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : k) := by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hc1, map_smul, map_smul]
            congr 1
            change (LinearMap.mul' k k) (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k)))) =
              (LinearMap.mul' k k) (TensorProduct.map y.ofConv.toLinearMap x.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))))
            rw [AddMonoidAlgebra.comul_single]
            change (LinearMap.mul' k k) (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap
                ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k)))) =
              (LinearMap.mul' k k) (TensorProduct.map y.ofConv.toLinearMap x.ofConv.toLinearMap
                ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k))))
            simp only [TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, LinearMap.mul'_apply]
            ring
        apply hfinj; rw [map_mul, map_mul]; exact hdiag_comm (f u) (f v)
      have _ : Group.IsSolvable πH.ker := by
        refine Group.isSolvable_of_comm fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => Subtype.ext ?_
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        let g₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₁
        let g₂ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) x₂
        have hg₁_T : KillsIdeal k A I_T g₁ := (hker_pts g₁).mp (by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx₁) (Ideal.Quotient.mk I_Sbar b)
          change g₁.ofConv (incl b) = algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Sbar b)) at h1
          rw [Bialgebra.Quotient.counit_mk] at h1
          exact h1)
        have hcomm : g₁ * g₂ = g₂ * g₁ := by
          have := hT_comm g₂ g₁ hg₁_T
          calc g₁ * g₂ = (g₂ * g₁ * g₂⁻¹) * g₂ := by rw [this]
            _ = g₂ * g₁ := by group
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hcomm) a
        change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₁ * x₂)).ofConv a =
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (x₂ * x₁)).ofConv a
        rw [map_mul, map_mul]; exact h1
      have _ : Group.IsSolvable πH.range :=
        Group.isSolvable_of_comm fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (hSbar_comm a b)
      exact Group.isSolvable_of_ker_le_range πH.ker.subtype πH.rangeRestrict (by
        intro x hx; simp only [MonoidHom.mem_ker] at hx
        exact ⟨⟨x, by
          change πH x = 1
          exact congrArg Subtype.val hx⟩, rfl⟩)
    let J_T : Ideal (A ⧸ I_H) := Ideal.map (Ideal.Quotient.mk I_H) I_T
    let qT : (A ⧸ I_H) →ₐc[k] (A ⧸ I_T) :=
      { __ := Ideal.Quotient.factorₐ k hH_le_T
        map_smul' := map_smul (Ideal.Quotient.factorₐ k hH_le_T)
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_H a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap
              (Ideal.Quotient.factorₐ k hH_le_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    have hker_JT : RingHom.ker qT.toAlgHom.toRingHom = J_T := by
      ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_H a ∈ J_T
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · intro ha; exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hba⟩
        have hdiff : b - a ∈ I_H := Ideal.Quotient.eq.mp hba
        have : a = b - (b - a) := by ring
        rw [this]; exact I_T.sub_mem hb (hH_le_T hdiff)
    have hJT_hopf : J_T.IsHopfIdeal k := hker_JT ▸ isHopfIdeal_ker_bialgHom qT
    let eJT_alg : ((A ⧸ I_H) ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
      Ideal.quotientEquivAlgOfEq k hker_JT.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := qT.toAlgHom) (Ideal.Quotient.factor_surjective hH_le_T))
    have hJT_dom : IsDomain ((A ⧸ I_H) ⧸ J_T) :=
      Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
    let eJT : ((A ⧸ I_H) ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
      { __ := eJT_alg
        map_smul' := map_smul eJT_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
    obtain ⟨rT, ⟨eDT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT.isTorus
    have hJT_tor : IsTorus k (Spec[k] ((A ⧸ I_H) ⧸ J_T)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eDT))
    have hJT_max : ∀ (K : Ideal (A ⧸ I_H)) [K.IsHopfIdeal k] [IsDomain ((A ⧸ I_H) ⧸ K)],
        IsTorus k (Spec[k] ((A ⧸ I_H) ⧸ K)) → K ≤ J_T → K = J_T := by
      intro K _ _ hKT hK_le
      let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) K
      let φK : A →ₐc[k] ((A ⧸ I_H) ⧸ K) :=
        (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_H)
      have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
        ext a; exact Ideal.Quotient.eq_zero_iff_mem
      have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
      let eKA_alg : (A ⧸ K_A) ≃ₐ[k] ((A ⧸ I_H) ⧸ K) :=
        Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
            (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
      have hKA_dom : IsDomain (A ⧸ K_A) :=
        Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
      let eKA : (A ⧸ K_A) ≃ₐc[k] ((A ⧸ I_H) ⧸ K) :=
        { __ := eKA_alg
          map_smul' := map_smul eKA_alg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
            rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
              Coalgebra.comul (R := k) (φK a)
            rw [Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
                TensorProduct.map φK.toLinearMap φK.toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap)
                (Coalgebra.comul (R := k) a) = _
            rw [hc]
            exact LinearMap.congr_fun φK.map_comp_comul a }
      obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
      have hKA_tor : IsTorus k (Spec[k] (A ⧸ K_A)) :=
        (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
      have hKA_le : K_A ≤ I_T := fun a ha => by
        have h1 : Ideal.Quotient.mk I_H a ∈ J_T := hK_le ha
        rw [← hker_JT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hKA_eq : K_A = I_T := hT.forall_eq K_A hKA_tor hKA_le
      apply le_antisymm hK_le
      intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← hker_JT] at hz
      have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [← hKA_eq] at ha; exact ha
    obtain ⟨g, hg⟩ := hsurj bs'
    have hg_H : KillsIdeal k A I_H g := (hH_pts g).mpr (by
      change KillsIdeal k Abar I_Sbar (WithConv.toConv (g.ofConv.comp incl.toAlgHom))
      rw [hg]; intro b hb
      have h0 : φS b = 0 := hb
      exact hbs_kill (Ideal.Quotient.mk I_Bbar b) (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    let hH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hg_H)
    let hs_H := jordanSemisimple hH
    let hu_H := jordanUnipotent hH
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨J'₀, hJ'₀_hopf, hJ'₀_dom, hJ'₀_tor, hhs_J'₀, _⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (k := k) (A := A ⧸ I_H) hH_solv hs_H
        (isSemisimplePoint_jordanSemisimple hH)
    obtain ⟨J', hJ'_hopf, hJ'_dom, hJ'_tor, hJ'_le, hJ'_max⟩ :=
      exists_maximalTorus_le (k := k) J'₀ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ'₀_tor)
    have hhs_J' : KillsIdeal k (A ⧸ I_H) J' hs_H := fun z hz => hhs_J'₀ z (hJ'_le hz)
    obtain ⟨uH, _, huH⟩ :=
      maximalTori_conjugate_in_solvable_of_maximal hH_solv J' ((isMaxTorusIdeal_iff _).2 ⟨hJ'_tor, hJ'_max⟩) J_T ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩)
    have hhs_JT : KillsIdeal k (A ⧸ I_H) J_T hs_H := by
      have h1 : KillsIdeal k (A ⧸ I_H) J_T (uH⁻¹ * hs_H * uH) := by
        intro z hz
        have hcomp2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm hs_H uH) z
        rw [← hcomp2]
        have hmem : (conjAlgEquiv uH).symm z ∈ J' := by
          rw [← huH]
          change conjAlgEquiv uH ((conjAlgEquiv uH).symm z) ∈ J_T
          rwa [AlgEquiv.apply_symm_apply]
        exact hhs_J' _ hmem
      let t0 := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) (uH⁻¹ * hs_H * uH)
      let g_u := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) uH
      have ht0_T : KillsIdeal k A I_T t0 := fun a ha =>
        h1 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
      have hcomm_u := hT_comm g_u t0 ht0_T
      have hhs_eq_t0 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H = t0 := by
        have h2 : g_u * t0 * g_u⁻¹ = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H := by
          dsimp only [t0, g_u]; rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
        exact h2.symm.trans hcomm_u
      intro z hz
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      change (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H).ofConv a = 0
      rw [hhs_eq_t0]; exact ht0_T a ha
    have hhs_incl : WithConv.toConv ((kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H).ofConv.comp incl.toAlgHom) = 1 :=
      (hker_pts _).mpr (fun a ha => hhs_JT (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha))
    have hbs'_unip : IsUnipotentPoint bs' := by
      have hg_eq : g = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H *
          kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hu_H := by
        rw [← map_mul, ← jordan_mul hH]
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      have hbs'_eq : bs' = kPointsPullHom (k := k) incl
          (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hu_H) := by
        rw [← hg]
        change kPointsPullHom (k := k) incl g = _
        rw [hg_eq, map_mul]
        have h1 : kPointsPullHom (k := k) incl (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H) hs_H) = 1 :=
          hhs_incl
        rw [h1, one_mul]
      rw [hbs'_eq]
      exact isUnipotentPoint_kPointsPullHom _
        (isUnipotentPoint_kPointsPullHom _ (isUnipotentPoint_jordanUnipotent hH))
    have hbs'_one : bs' = 1 :=
      eq_one_of_isSemisimplePoint_of_isUnipotentPoint
        (isSemisimplePoint_kPointsPullHom _ (isSemisimplePoint_jordanSemisimple bbar_Q)) hbs'_unip
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hbs'_one) b
    change bs_Q.ofConv (Ideal.Quotient.mk I_Bbar b) = algebraMap k k (Coalgebra.counit (R := k) b) at h1
    change bs_Q.ofConv (Ideal.Quotient.mk I_Bbar b) =
      algebraMap k k (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Bbar b))
    rw [Bialgebra.Quotient.counit_mk]; exact h1
  have hIBbar_bot : I_Bbar = ⊥ :=
    isUnipotent_of_trivial_maximalTorus I_Bbar ⟨hBb_hopf, hBb_dom, hBb_solv, hBb_min⟩ hBbar_unip
  have _ : Group.IsSolvable (WithConv (Abar →ₐ[k] k)) := by
    let eBotAlg : (Abar ⧸ (⊥ : Ideal Abar)) ≃ₐ[k] Abar :=
      AlgEquiv.ofCommutes (RingEquiv.quotientBot Abar) (fun _ => rfl)
    let eB_alg : Abar ≃ₐ[k] (Abar ⧸ I_Bbar) :=
      eBotAlg.symm.trans (Ideal.quotientEquivAlgOfEq k hIBbar_bot.symm)
    let eB : Abar ≃ₐc[k] (Abar ⧸ I_Bbar) :=
      { __ := eB_alg
        map_smul' := map_smul eB_alg
        counit_comp := by
          apply LinearMap.ext; intro a
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Bbar a) = Coalgebra.counit (R := k) a
          rw [Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro a
          simp only [LinearMap.comp_apply]
          change TensorProduct.map (Ideal.Quotient.mkₐ k I_Bbar).toLinearMap
              (Ideal.Quotient.mkₐ k I_Bbar).toLinearMap (Coalgebra.comul (R := k) a) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Bbar a)
          rw [Bialgebra.Quotient.comul_mk] }
    exact Group.isSolvable_of_surjective (f := kPointsPullHom (k := k) eB.toBialgHom) fun y =>
      ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
  let π := kPointsPullHom (k := k) incl
  have _ : Group.IsSolvable π.ker :=
    Group.isSolvable_of_comm fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => Subtype.ext (by
      have ht₁ : KillsIdeal k A I_T g₁ := (hker_pts g₁).mp hg₁
      have := hT_comm g₂ g₁ ht₁
      calc g₁ * g₂ = (g₂ * g₁ * g₂⁻¹) * g₂ := by rw [this]
        _ = g₂ * g₁ := by group)
  exact Group.isSolvable_of_ker_le_range π.ker.subtype π (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)

/-- **Centraliser of a Maximal Torus is Connected Solvable**: for any connected linear algebraic
group `G = Spec A` and any maximal torus `I_T` of `G`, the centraliser `C_G(T) = Spec (A ⧸ C)`
is connected (`IsDomain (A ⧸ centraliserIdeal k A I_T)`) and **solvable**. -/
theorem centraliser_maximalTorus_solvable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    let I_C := centraliserIdeal k A I_T
    IsDomain (A ⧸ I_C) ∧ Group.IsSolvable (WithConv ((A ⧸ I_C) →ₐ[k] k)) := by
  classical
  let I_C := centraliserIdeal k A I_T
  have hC_dom : IsDomain (A ⧸ I_C) := isDomain_centraliser_of_isTorus I_T hT.isTorus
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  -- `T` is commutative, so `I_C ≤ I_T`.
  have hC_le_T : I_C ≤ I_T := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let t := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (WithConv.toConv φ)
      have hcomm : KillsIdeal k A I_C t :=
        (killsIdeal_centraliserIdeal_iff k A I_T t).mpr fun T' _ _ ψ h hh => by
          obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT.isTorus
          let φT : A →ₐc[k] DiagHopf k (DiagM r) :=
            eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
          let tT : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
            WithConv.toConv (ψ.comp (φ.comp eD.symm.toBialgHom.toAlgHom))
          let hT' : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
            WithConv.toConv ((Ideal.Quotient.liftₐ I_T h.ofConv hh).comp eD.symm.toBialgHom.toAlgHom)
          have hdiag_comm : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'), u * v = v * u := by
            intro u v; apply WithConv.ofConv_injective; apply AlgHom.ext; intro p
            induction p using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | single m c =>
              have hc1 : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : k) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hc1, map_smul, map_smul]
              congr 1
              change (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k)))) =
                (LinearMap.mul' k T') (TensorProduct.map v.ofConv.toLinearMap u.ofConv.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))))
              rw [AddMonoidAlgebra.comul_single]
              change (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                  ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k)))) =
                (LinearMap.mul' k T') (TensorProduct.map v.ofConv.toLinearMap u.ofConv.toLinearMap
                  ((TensorProduct.map (AddMonoidAlgebra.lsingle m) (AddMonoidAlgebra.lsingle m)) ((1 : k) ⊗ₜ[k] (1 : k))))
              simp only [TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, LinearMap.mul'_apply]
              exact mul_comm _ _
          have hpull_mul : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
              WithConv.toConv (u.ofConv.comp φT.toAlgHom) * WithConv.toConv (v.ofConv.comp φT.toAlgHom) =
                WithConv.toConv ((u * v).ofConv.comp φT.toAlgHom) := fun u v => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            have hcomul := LinearMap.congr_fun φT.map_comp_comul x
            simp only [LinearMap.comp_apply] at hcomul
            change (LinearMap.mul' k T') (TensorProduct.map (u.ofConv.comp φT.toAlgHom).toLinearMap
                (v.ofConv.comp φT.toAlgHom).toLinearMap (Coalgebra.comul (R := k) x)) =
              (LinearMap.mul' k T') (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap
                (Coalgebra.comul (R := k) (φT x)))
            have htm : TensorProduct.map (u.ofConv.comp φT.toAlgHom).toLinearMap
                (v.ofConv.comp φT.toAlgHom).toLinearMap =
                TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
                TensorProduct.map φT.toLinearMap φT.toLinearMap := by
              apply TensorProduct.ext'; intro a₁ a₂; rfl
            rw [htm, LinearMap.comp_apply, hcomul]; rfl
          have hpull_inv : ∀ u : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
              (WithConv.toConv (u.ofConv.comp φT.toAlgHom))⁻¹ =
                WithConv.toConv (u⁻¹.ofConv.comp φT.toAlgHom) := fun u => by
            apply mul_left_cancel (a := WithConv.toConv (u.ofConv.comp φT.toAlgHom))
            rw [mul_inv_cancel, hpull_mul, mul_inv_cancel]
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change algebraMap k T' (Coalgebra.counit (R := k) x) =
              algebraMap k T' (Coalgebra.counit (R := k) (φT x))
            exact congrArg (algebraMap k T') (LinearMap.congr_fun φT.counit_comp x).symm
          have h1 : WithConv.toConv (ψ.comp t.ofConv) = WithConv.toConv (tT.ofConv.comp φT.toAlgHom) := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change ψ (φ (Ideal.Quotient.mk I_T x)) = ψ (φ (eD.symm (eD (Ideal.Quotient.mk I_T x))))
            rw [eD.symm_apply_apply]
          have h2 : h = WithConv.toConv (hT'.ofConv.comp φT.toAlgHom) := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            change h.ofConv x = (Ideal.Quotient.liftₐ I_T h.ofConv hh) (eD.symm (eD (Ideal.Quotient.mk I_T x)))
            rw [eD.symm_apply_apply]; rfl
          rw [h1, h2, hpull_inv, hpull_mul, hpull_mul, hdiag_comm tT hT', mul_inv_cancel_right hT' tT]
      exact hcomm a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  let J_T : Ideal (A ⧸ I_C) := Ideal.map (Ideal.Quotient.mk I_C) I_T
  let qT : (A ⧸ I_C) →ₐc[k] (A ⧸ I_T) :=
    { __ := Ideal.Quotient.factorₐ k hC_le_T
      map_smul' := map_smul (Ideal.Quotient.factorₐ k hC_le_T)
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_C a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap
            (Ideal.Quotient.factorₐ k hC_le_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hker_JT : RingHom.ker qT.toAlgHom.toRingHom = J_T := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_C a ∈ J_T
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      have hdiff : b - a ∈ I_C := Ideal.Quotient.eq.mp hba
      have : a = b - (b - a) := by ring
      rw [this]; exact I_T.sub_mem hb (hC_le_T hdiff)
  have hJT_hopf : J_T.IsHopfIdeal k := hker_JT ▸ isHopfIdeal_ker_bialgHom qT
  let eJT_alg : ((A ⧸ I_C) ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
    Ideal.quotientEquivAlgOfEq k hker_JT.symm |>.trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := qT.toAlgHom) (Ideal.Quotient.factor_surjective hC_le_T))
  have hJT_dom : IsDomain ((A ⧸ I_C) ⧸ J_T) :=
    Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
  let eJT : ((A ⧸ I_C) ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
    { __ := eJT_alg
      map_smul' := map_smul eJT_alg
      counit_comp := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  obtain ⟨rT, ⟨eDT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT.isTorus
  have hJT_tor : IsTorus k (Spec[k] ((A ⧸ I_C) ⧸ J_T)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eDT))
  have hJT_max : ∀ (K : Ideal (A ⧸ I_C)) [K.IsHopfIdeal k] [IsDomain ((A ⧸ I_C) ⧸ K)],
      IsTorus k (Spec[k] ((A ⧸ I_C) ⧸ K)) → K ≤ J_T → K = J_T := by
    intro K _ _ hKT hK_le
    let K_A : Ideal A := Ideal.comap (Ideal.Quotient.mk I_C) K
    let φK : A →ₐc[k] ((A ⧸ I_C) ⧸ K) :=
      (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_C)
    have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = K_A := by
      ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have hKA_hopf : K_A.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
    let eKA_alg : (A ⧸ K_A) ≃ₐ[k] ((A ⧸ I_C) ⧸ K) :=
      Ideal.quotientEquivAlgOfEq k hkerKA.symm |>.trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
    have hKA_dom : IsDomain (A ⧸ K_A) :=
      Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
    let eKA : (A ⧸ K_A) ≃ₐc[k] ((A ⧸ I_C) ⧸ K) :=
      { __ := eKA_alg
        map_smul' := map_smul eKA_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk K_A a)
          rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_A a)) =
            Coalgebra.comul (R := k) (φK a)
          rw [Bialgebra.Quotient.comul_mk]
          have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap =
              TensorProduct.map φK.toLinearMap φK.toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          change (TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k K_A).toLinearMap (Ideal.Quotient.mkₐ k K_A).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
          rw [hc]
          exact LinearMap.congr_fun φK.map_comp_comul a }
    obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
    have hKA_tor : IsTorus k (Spec[k] (A ⧸ K_A)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
    have hKA_le : K_A ≤ I_T := fun a ha => by
      have h1 : Ideal.Quotient.mk I_C a ∈ J_T := hK_le ha
      rw [← hker_JT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hKA_eq : K_A = I_T := hT.forall_eq K_A hKA_tor hKA_le
    apply le_antisymm hK_le
    intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← hker_JT] at hz
    have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← hKA_eq] at ha; exact ha
  have hJT_cent : centraliserIdeal k (A ⧸ I_C) J_T = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hnil : IsNilpotent z := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let gC : WithConv ((A ⧸ I_C) →ₐ[k] k) := WithConv.toConv φ
      have hkill : KillsIdeal k (A ⧸ I_C) (centraliserIdeal k (A ⧸ I_C) J_T) gC := by
        rw [killsIdeal_centraliserIdeal_iff]
        intro T' _ _ ψ h hh
        let gA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_C) gC
        have hgA : KillsIdeal k A I_C gA := fun a ha => by
          change φ (Ideal.Quotient.mk I_C a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        let hA : WithConv (A →ₐ[k] T') := WithConv.toConv (h.ofConv.comp (Ideal.Quotient.mkₐ k I_C))
        have hhA : KillsIdeal k A I_T hA := fun a ha =>
          hh (Ideal.Quotient.mk I_C a) (Ideal.mem_map_of_mem _ ha)
        have hcommA := (killsIdeal_centraliserIdeal_iff k A I_T gA).mp hgA T' ψ hA hhA
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hcommA) a
        have hpull_mul : ∀ u v : WithConv ((A ⧸ I_C) →ₐ[k] T'),
            WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) *
              WithConv.toConv (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) =
              WithConv.toConv ((u * v).ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := fun u v => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          simp only [AlgHom.convMul_def, AlgHom.comp_apply]
          have htm : TensorProduct.map (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap
              (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap =
              TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          change (LinearMap.mul' k T') (TensorProduct.map (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap
              (v.ofConv.comp (Ideal.Quotient.mkₐ k I_C)).toLinearMap (Coalgebra.comul (R := k) x)) =
            (LinearMap.mul' k T') ((TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap)
                (Coalgebra.comul (R := k) x))
          rw [htm]
        have hpull_inv : ∀ u : WithConv ((A ⧸ I_C) →ₐ[k] T'),
            (WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)))⁻¹ =
              WithConv.toConv (u⁻¹.ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := fun u => by
          apply mul_left_cancel (a := WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_C)))
          rw [mul_inv_cancel, hpull_mul, mul_inv_cancel]
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          change algebraMap k T' (Coalgebra.counit (R := k) x) =
            algebraMap k T' (Coalgebra.counit (R := k) (Ideal.Quotient.mk I_C x))
          rw [Bialgebra.Quotient.counit_mk]
        have hp_eq : WithConv.toConv (ψ.comp gA.ofConv) =
            WithConv.toConv ((WithConv.toConv (ψ.comp gC.ofConv)).ofConv.comp (Ideal.Quotient.mkₐ k I_C)) := rfl
        rw [hp_eq, hpull_inv, hpull_mul, hpull_mul] at h1
        exact h1
      exact hkill z hz
    exact hnil.eq_zero
  exact ⟨hC_dom, isSolvable_of_central_maximalTorus J_T ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩) hJT_cent⟩

end CoveringTheoremAndSemisimpleInTorus

end GroupScheme

end AlgebraicGeometry
