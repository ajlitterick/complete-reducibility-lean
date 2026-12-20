import AlgGroups.Structure.JordanKolchin
import AlgGroups.Structure.Dynamic.DynamicScheme
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Chevalley's Semi-Invariant Lemma, Affine Quotients, and Projective Varieties

This file develops the representation-theoretic and projective-geometric bridge needed for the
structure theory of linear algebraic groups over an algebraically closed field `k`:

1. **Compound Matrices, Exterior Power Comodules, and Chevalley's Semi-Invariant Theorem**:
   * `compoundMatrix`: the `d`-th compound matrix of an `n × n` matrix over any commutative ring,
     with Cauchy–Binet (`compoundMatrix_mul`) proved cleanly via `Matrix.detRowAlternating` and
     `AlternatingMap.compLinearMap_assoc`.
   * `comoduleOfMatrix`, `extPowComodule`, and `endComodule`: constructing rational comodules
     from matrix coalgebra relations, exterior powers `Λ^d W`, and conjugation representations
     on `End(V)`.
   * `subcomodule_of_invariant_kPoints`: over `k = k̄` and reduced finite-type `A`, every
     `G(k)`-invariant subspace of a comodule is a subcomodule.
   * `chevalley_semi_invariant`: every closed subgroup scheme `H = Spec (A ⧸ J)` of a finite-type
     affine group scheme `G = Spec A` is the scheme-theoretic stabilizer of a line `k · v₀` in a
     finite-dimensional rational `G`-representation `V`.

2. **Affine Quotient Groups `G / N` (Humphreys §11.5)**:
   * `exists_affine_quotient_of_normal`: for a reduced finite-type Hopf algebra `A` over `k = k̄`
     and a normal Hopf ideal `J`, there exists a finitely generated reduced Hopf algebra `B` with
     an injective bialgebra homomorphism `ι : B →ₐc[k] A` such that `G(k) → (G/N)(k)` is
     surjective with exact kernel `N(k)`, preserving connectedness (`IsDomain`) and satisfying the
     dimension formula `algDim (A ⧸ J) + algDim B = algDim A`.
   * `isReductive_quotient_unipotentRadical`: `G / R_u(G)` is connected reductive for any
     connected smooth affine algebraic group `G`.
   * `isUnipotent_quotient_of_isUnipotent` and `isUnipotent_of_quotient_and_ker_unipotent`.

3. **Proper Varieties over `k = k̄`, Projective Space `ℙ^n_k`, and Orbit Morphisms**:
   * `exists_constant_factorization_of_universallyClosed`.
   * `projSpace k n`, `projSpaceToSpec k n`, `instIsProperProjSpaceToSpec`, `projPoint`,
     `projSpaceAct`, and `projSpaceOrbit` (via `Proj.map` and `Proj A[T] ≅ Spec A`).
   * `lift_to_vanishingIdeal_subscheme` and `noetherianSpace_of_locallyOfFiniteType_over_field`.

## References

* A. Borel, *Linear Algebraic Groups* (2nd ed.), §§5–6.
* J. E. Humphreys, *Linear Algebraic Groups*, §§11.2, 11.5.
* T. A. Springer, *Linear Algebraic Groups* (2nd ed.), §§5.5–5.6.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### 1. Compound Matrices, Exterior Power Comodules, and Chevalley's Semi-Invariant Theorem -/

section CompoundAndChevalley

private lemma finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (F : γ → α →₀ β) (a : α) :
    (∑ c ∈ s, F c) a = ∑ c ∈ s, F c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finsupp.add_apply, ih, Finset.sum_insert hc]

/-- Index type for `d`-element subsets of `Fin n`. -/
abbrev PowCard (n d : ℕ) : Type := { s : Finset (Fin n) // s.card = d }

/-- The strictly increasing enumeration `Fin d ↪o Fin n` of a `d`-element subset `I : PowCard n d`. -/
def PowCard.emb {n d : ℕ} (I : PowCard n d) : Fin d ↪o Fin n :=
  I.1.orderEmbOfFin I.2

lemma PowCard.emb_mem {n d : ℕ} (I : PowCard n d) (i : Fin d) : I.emb i ∈ I.1 :=
  I.1.orderEmbOfFin_mem I.2 i

lemma PowCard.range_emb {n d : ℕ} (I : PowCard n d) :
    Finset.image I.emb Finset.univ = I.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, PowCard.emb]
  constructor
  · rintro ⟨i, rfl⟩; exact I.1.orderEmbOfFin_mem I.2 i
  · intro hx
    have hmem : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem

/-- The `d`-th compound matrix of an `n × n` matrix `M` over a commutative ring `R`:
its `(I, J)` entry is the `d × d` minor `det (M_{I i, J j})`. -/
def compoundMatrix (R : Type*) [CommRing R] {n : ℕ} (d : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (PowCard n d) (PowCard n d) R :=
  fun I J => (M.submatrix I.emb J.emb).det

lemma compoundMatrix_apply (R : Type*) [CommRing R] {n : ℕ} (d : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (I J : PowCard n d) :
    compoundMatrix R d M I J = (M.submatrix I.emb J.emb).det := rfl

lemma compoundMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (d : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (compoundMatrix R d M).map φ = compoundMatrix S d (M.map φ) := by
  ext I J
  simp only [Matrix.map_apply, compoundMatrix_apply]
  rw [RingHom.map_det]
  rfl

lemma compoundMatrix_one (R : Type*) [CommRing R] {n : ℕ} (d : ℕ) :
    compoundMatrix R d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext I J
  rw [compoundMatrix_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    have hsub : (1 : Matrix (Fin n) (Fin n) R).submatrix I.emb I.emb = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, I.emb.injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · simp only [hIJ, ↓reduceIte]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hnot : ¬ I.1 ⊆ J.1 := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨a, haI, haJ⟩ := Finset.not_subset.mp hnot
    have ha_img : a ∈ Finset.image I.emb Finset.univ := by rwa [I.range_emb]
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp ha_img
    apply Matrix.det_eq_zero_of_row_eq_zero i₀
    intro j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, hi₀]
    have hne_aj : a ≠ J.emb j := fun h => haJ (h ▸ J.emb_mem j)
    simp [hne_aj]

/-- Coordinate projection `e_I : (Fin n → R) [⋀^Fin d]→ₗ[R] R` sending `v ↦ det (v_i (I j))`. -/
private def altCoord {R : Type*} [CommRing R] {n d : ℕ} (I : PowCard n d) :
    (Fin n → R) [⋀^Fin d]→ₗ[R] R :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v j => v (I.emb j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma altCoord_apply {R : Type*} [CommRing R] {n d : ℕ} (I : PowCard n d)
    (v : Fin d → Fin n → R) :
    altCoord I v = (Matrix.of fun i j => v i (I.emb j)).det :=
  rfl

/-- Every alternating `d`-form on `Fin n → R` expands uniquely in the standard basis `altCoord I`. -/
private lemma alternatingMap_eq_sum_altCoord {R : Type*} [CommRing R] {n d : ℕ}
    (α : (Fin n → R) [⋀^Fin d]→ₗ[R] R) (v : Fin d → Fin n → R) :
    α v = ∑ I : PowCard n d, α (fun i => Pi.single (I.emb i) (1 : R)) * altCoord I v := by
  classical
  have hv_eq : v = fun i => ∑ a : Fin n, v i a • (Pi.single a (1 : R) : Fin n → R) := by
    ext i b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  conv_lhs => rw [hv_eq]
  change α.toMultilinearMap (fun i => ∑ a : Fin n, v i a • (Pi.single a (1 : R) : Fin n → R)) = _
  rw [MultilinearMap.map_sum_finset]
  have hterm : ∀ f : Fin d → Fin n,
      α.toMultilinearMap (fun i => v i (f i) • (Pi.single (f i) (1 : R) : Fin n → R)) =
        (∏ i : Fin d, v i (f i)) * α (fun i => Pi.single (f i) (1 : R)) := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
  simp_rw [hterm]
  have hnoninj : ∀ f : Fin d → Fin n, ¬ Function.Injective f →
      (∏ i : Fin d, v i (f i)) * α (fun i => Pi.single (f i) (1 : R)) = 0 := by
    intro f hf
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i₁, i₂, heq, hne⟩ := hf
    have h0 : α (fun i => Pi.single (f i) (1 : R)) = 0 :=
      α.map_eq_zero_of_eq _ (by simp [heq]) hne
    rw [h0, mul_zero]
  let pairToFun : PowCard n d × Equiv.Perm (Fin d) → (Fin d → Fin n) :=
    fun p i => p.1.emb (p.2 i)
  have hpair_inj : Function.Injective pairToFun := by
    rintro ⟨I₁, σ₁⟩ ⟨I₂, σ₂⟩ h
    have himg : I₁.1 = I₂.1 := by
      rw [← I₁.range_emb, ← I₂.range_emb]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨σ₂ (σ₁.symm i), ?_⟩
        have h1 := congrFun h (σ₁.symm i)
        simp only [pairToFun, Equiv.apply_symm_apply] at h1
        exact h1.symm
      · rintro ⟨j, rfl⟩
        refine ⟨σ₁ (σ₂.symm j), ?_⟩
        have h1 := congrFun h (σ₂.symm j)
        simp only [pairToFun, Equiv.apply_symm_apply] at h1
        exact h1
    have hIeq : I₁ = I₂ := Subtype.ext himg
    subst hIeq
    congr 1
    apply Equiv.ext
    intro i
    exact I₁.emb.injective (congrFun h i)
  have hpair_mem : ∀ f : Fin d → Fin n, Function.Injective f →
      f ∈ Finset.image pairToFun Finset.univ := by
    intro f hf
    let s : Finset (Fin n) := Finset.image f Finset.univ
    have hcard : s.card = d := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let I : PowCard n d := ⟨s, hcard⟩
    have hbij : ∀ i : Fin d, ∃! j : Fin d, I.emb j = f i := by
      intro i
      have hfi : f i ∈ I.1 := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [← I.range_emb] at hfi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfi
      exact ⟨j, hj, fun j' hj' => I.emb.injective (hj'.trans hj.symm)⟩
    let σFun : Fin d → Fin d := fun i => (hbij i).choose
    have hσ_spec : ∀ i : Fin d, I.emb (σFun i) = f i := fun i => (hbij i).choose_spec.1
    have hσ_inj : Function.Injective σFun := fun i₁ i₂ h =>
      hf (by rw [← hσ_spec i₁, ← hσ_spec i₂, h])
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    exact Finset.mem_image.mpr ⟨(I, σ), Finset.mem_univ _, funext hσ_spec⟩
  have hsum_sub :
      (∑ f ∈ (Finset.univ : Finset (Fin d → Fin n)),
          (∏ i : Fin d, v i (f i)) * α (fun i => Pi.single (f i) (1 : R))) =
      ∑ f ∈ Finset.image pairToFun Finset.univ,
        (∏ i : Fin d, v i (f i)) * α (fun i => Pi.single (f i) (1 : R)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf_not => ?_
    apply hnoninj f
    intro hinj
    exact hf_not (hpair_mem f hinj)
  rw [Fintype.piFinset_univ, hsum_sub, Finset.sum_image (fun a _ b _ h => hpair_inj h),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [altCoord_apply, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hperm : α (fun i => Pi.single (I.emb (σ i)) (1 : R)) =
      Equiv.Perm.sign σ • α (fun i => Pi.single (I.emb i) (1 : R)) := by
    exact α.map_perm (fun i => Pi.single (I.emb i) (1 : R)) σ
  have hprod : (∏ i : Fin d, (Matrix.of fun r j => v r (I.emb j))ᵀ (σ i) i) =
      ∏ i : Fin d, v i (I.emb (σ i)) := rfl
  rw [hprod]
  change (∏ i : Fin d, v i (I.emb (σ i))) * α (fun i => Pi.single (I.emb (σ i)) (1 : R)) =
    α (fun i => Pi.single (I.emb i) (1 : R)) *
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin d, v i (I.emb (σ i)))
  rw [hperm, Units.smul_def, zsmul_eq_mul]
  ring

/-- **Cauchy–Binet Formula** (over any commutative ring `R`, in all characteristics):
`compoundMatrix R d (M₁ * M₂) = compoundMatrix R d M₁ * compoundMatrix R d M₂`. -/
theorem compoundMatrix_mul (R : Type*) [CommRing R] {n : ℕ} (d : ℕ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    compoundMatrix R d (M₁ * M₂) = compoundMatrix R d M₁ * compoundMatrix R d M₂ := by
  ext I J
  -- Apply `alternatingMap_eq_sum_altCoord` to `altCoord J ∘ M₂ᵀ`, then compose with `M₁ᵀ`!
  let L₁ : (Fin n → R) →ₗ[R] (Fin n → R) := Matrix.mulVecLin M₁ᵀ
  let L₂ : (Fin n → R) →ₗ[R] (Fin n → R) := Matrix.mulVecLin M₂ᵀ
  have heval : ∀ (M : Matrix (Fin n) (Fin n) R) (A B : PowCard n d),
      (altCoord B).compLinearMap (Matrix.mulVecLin Mᵀ) (fun i => Pi.single (A.emb i) (1 : R)) =
        compoundMatrix R d M A B := by
    intro M A B
    rw [AlternatingMap.compLinearMap_apply, altCoord_apply, compoundMatrix_apply]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply]
  have hcomp : L₂ ∘ₗ L₁ = Matrix.mulVecLin (M₁ * M₂)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mulVecLin_mul]
  calc compoundMatrix R d (M₁ * M₂) I J
      = (altCoord J).compLinearMap (Matrix.mulVecLin (M₁ * M₂)ᵀ)
          (fun i => Pi.single (I.emb i) (1 : R)) := (heval (M₁ * M₂) I J).symm
    _ = ((altCoord J).compLinearMap L₂).compLinearMap L₁
          (fun i => Pi.single (I.emb i) (1 : R)) := by
        rw [AlternatingMap.compLinearMap_assoc, hcomp]
    _ = ((altCoord J).compLinearMap L₂) (fun i => L₁ (Pi.single (I.emb i) (1 : R))) := rfl
    _ = ∑ K : PowCard n d,
          ((altCoord J).compLinearMap L₂) (fun i => Pi.single (K.emb i) (1 : R)) *
            altCoord K (fun i => L₁ (Pi.single (I.emb i) (1 : R))) :=
        alternatingMap_eq_sum_altCoord _ _
    _ = ∑ K : PowCard n d, compoundMatrix R d M₂ K J * compoundMatrix R d M₁ I K := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [heval M₂ K J]
        congr 1
        exact heval M₁ I K
    _ = (compoundMatrix R d M₁ * compoundMatrix R d M₂) I J := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun K _ => mul_comm _ _

/-- Construct a right `A`-comodule on `κ → k` from a matrix `C : Matrix κ κ A` satisfying
`ε(C) = 1` and `Δ(C) = C ⊗ C`. -/
noncomputable def comoduleOfMatrix {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ A)
    (hcounit : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix κ κ k) i j)
    (hcomul : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l : κ, C i l ⊗ₜ[k] C l j) :
    Comodule k A (κ → k) where
  coact :=
    { toFun := fun v => ∑ j : κ, ∑ i : κ, (v j • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] Matrix.of.symm C i j
      map_add' := fun u v => by
        simp_rw [Pi.add_apply, add_smul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul, TensorProduct.smul_tmul'] }
  coassoc := by
    let f : κ → κ → A := Matrix.of.symm C
    have hfcomul : ∀ i j, Coalgebra.comul (R := k) (f i j) = ∑ l : κ, f i l ⊗ₜ[k] f l j := hcomul
    have hcoact_single : ∀ a : κ,
        (∑ l : κ, ∑ i : κ, ((Pi.single a (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l) =
          ∑ i : κ, (Pi.single i (1 : k) : κ → k) ⊗ₜ[k] f i a := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro l _ hla; simp [hla]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    apply (Pi.basisFun k κ).ext; intro j
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    change (TensorProduct.assoc k (κ → k) A A)
        ((LinearMap.rTensor A _)
          (∑ l : κ, ∑ i : κ, ((Pi.single j (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l)) =
      (Coalgebra.comul (R := k) (A := A)).lTensor (κ → k)
        (∑ l : κ, ∑ i : κ, ((Pi.single j (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l)
    rw [hcoact_single j, map_sum, map_sum, map_sum]
    simp_rw [LinearMap.lTensor_tmul, hfcomul, TensorProduct.tmul_sum, LinearMap.rTensor_tmul]
    change (∑ x : κ, (TensorProduct.assoc k (κ → k) A A)
        ((∑ l : κ, ∑ i : κ, ((Pi.single x (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l) ⊗ₜ[k] f x j)) =
      ∑ i : κ, ∑ l : κ, (Pi.single i (1 : k) : κ → k) ⊗ₜ[k] (f i l ⊗ₜ[k] f l j)
    simp_rw [hcoact_single, TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
  counit := by
    let f : κ → κ → A := Matrix.of.symm C
    have hfcounit : ∀ i j, Coalgebra.counit (R := k) (f i j) = (1 : Matrix κ κ k) i j := hcounit
    have hcoact_single : ∀ a : κ,
        (∑ l : κ, ∑ i : κ, ((Pi.single a (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l) =
          ∑ i : κ, (Pi.single i (1 : k) : κ → k) ⊗ₜ[k] f i a := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro l _ hla; simp [hla]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    apply (Pi.basisFun k κ).ext; intro j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
    change (TensorProduct.rid k (κ → k))
      ((Coalgebra.counit (R := k) (A := A)).lTensor (κ → k)
        (∑ l : κ, ∑ i : κ, ((Pi.single j (1 : k) : κ → k) l • (Pi.single i (1 : k) : κ → k)) ⊗ₜ[k] f i l)) = _
    rw [hcoact_single j, map_sum, map_sum]
    simp_rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hfcounit, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj

lemma comoduleOfMatrix_matrixCoeff {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ A)
    (hcounit : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix κ κ k) i j)
    (hcomul : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l : κ, C i l ⊗ₜ[k] C l j)
    (i j : κ) :
    (comoduleOfMatrix C hcounit hcomul).matrixCoeff (Pi.basisFun k κ) i j = C i j := by
  let f : κ → κ → A := Matrix.of.symm C
  rw [Comodule.matrixCoeff, Pi.basisFun_apply]
  have hcoact : (comoduleOfMatrix C hcounit hcomul).coact (Pi.single j (1 : k)) =
      ∑ l : κ, ∑ r : κ, ((Pi.single j (1 : k) : κ → k) l • (Pi.single r (1 : k) : κ → k)) ⊗ₜ[k] f r l := rfl
  rw [hcoact, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, one_smul, map_sum, LinearMap.rTensor_tmul]
    rw [Finset.sum_eq_single i]
    · simp [Module.Basis.coord_apply, f]
    · intro r _ hri
      simp [Module.Basis.coord_apply, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj; simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma comoduleOfMatrix_toAutHom_apply {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ A)
    (hcounit : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix κ κ k) i j)
    (hcomul : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l : κ, C i l ⊗ₜ[k] C l j)
    (g : WithConv (A →ₐ[k] k)) (v : κ → k) (i : κ) :
    (comoduleOfMatrix C hcounit hcomul).toAutHom g v i = ∑ j : κ, g.ofConv (C i j) * v j := by
  let f : κ → κ → A := Matrix.of.symm C
  change (TensorProduct.rid k (κ → k))
    (g.ofConv.toLinearMap.lTensor (κ → k)
      (∑ j : κ, ∑ r : κ, (v j • (Pi.single r (1 : k) : κ → k)) ⊗ₜ[k] f r j)) i =
    ∑ j : κ, g.ofConv (f i j) * v j
  simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro r _ hri; simp [hri.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exterior Power Comodule `Λ^d W`**: given any finite-dimensional `A`-comodule `ρ` with basis
`b : Basis (Fin n) k V`, its `d`-th exterior power is the comodule on `PowCard n d → k` with
matrix coefficients `compoundMatrix A d M`! -/
noncomputable def extPowComodule {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) {n : ℕ} (b : Module.Basis (Fin n) k V) (d : ℕ) :
    Comodule k A (PowCard n d → k) :=
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ρ.matrixCoeff b i j
  comoduleOfMatrix (compoundMatrix A d M)
    (by
      intro I J
      have hmap : (compoundMatrix A d M).map (Bialgebra.counitAlgHom k A).toRingHom =
          compoundMatrix k d (M.map (Bialgebra.counitAlgHom k A).toRingHom) :=
        compoundMatrix_map (Bialgebra.counitAlgHom k A).toRingHom d M
      have hM1 : M.map (Bialgebra.counitAlgHom k A).toRingHom = 1 := by
        ext i j
        change Coalgebra.counit (R := k) (ρ.matrixCoeff b i j) = (1 : Matrix (Fin n) (Fin n) k) i j
        rw [Matrix.one_apply]
        exact ρ.counit_matrixCoeff b i j
      have h1 := congrFun (congrFun hmap I) J
      rw [hM1, compoundMatrix_one] at h1
      exact h1)
    (by
      intro I J
      have hmap : (compoundMatrix A d M).map (Bialgebra.comulAlgHom k A).toRingHom =
          compoundMatrix (A ⊗[k] A) d (M.map (Bialgebra.comulAlgHom k A).toRingHom) :=
        compoundMatrix_map (Bialgebra.comulAlgHom k A).toRingHom d M
      let inclL : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeLeft
      let inclR : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeRight
      let M₁ : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M.map inclL.toRingHom
      let M₂ : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M.map inclR.toRingHom
      have hM_mul : M.map (Bialgebra.comulAlgHom k A).toRingHom = M₁ * M₂ := by
        ext i j
        change Coalgebra.comul (R := k) (ρ.matrixCoeff b i j) =
          ∑ l : Fin n, inclL (ρ.matrixCoeff b i l) * inclR (ρ.matrixCoeff b l j)
        rw [ρ.comul_matrixCoeff b i j]
        refine Finset.sum_congr rfl fun l _ => ?_
        change ρ.matrixCoeff b i l ⊗ₜ[k] ρ.matrixCoeff b l j =
          (ρ.matrixCoeff b i l ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] ρ.matrixCoeff b l j)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 := congrFun (congrFun hmap I) J
      rw [hM_mul, compoundMatrix_mul, Matrix.mul_apply] at h1
      change (Bialgebra.comulAlgHom k A) (compoundMatrix A d M I J) = _
      rw [show (Bialgebra.comulAlgHom k A) (compoundMatrix A d M I J) =
          (compoundMatrix A d M).map (Bialgebra.comulAlgHom k A).toRingHom I J from rfl, h1]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hL : compoundMatrix (A ⊗[k] A) d M₁ I K =
          (compoundMatrix A d M I K) ⊗ₜ[k] (1 : A) := by
        have := congrFun (congrFun (compoundMatrix_map inclL.toRingHom d M) I) K
        exact this.symm
      have hR : compoundMatrix (A ⊗[k] A) d M₂ K J =
          (1 : A) ⊗ₜ[k] (compoundMatrix A d M K J) := by
        have := congrFun (congrFun (compoundMatrix_map inclR.toRingHom d M) K) J
        exact this.symm
      rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

lemma extPowComodule_matrixCoeff {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) {n : ℕ} (b : Module.Basis (Fin n) k V) (d : ℕ)
    (I J : PowCard n d) :
    (extPowComodule ρ b d).matrixCoeff (Pi.basisFun k (PowCard n d)) I J =
      compoundMatrix A d (Matrix.of fun i j => ρ.matrixCoeff b i j) I J := by
  rw [extPowComodule]
  exact comoduleOfMatrix_matrixCoeff _ _ _ I J

/-- **Conjugation / Endomorphism Comodule `End(V)`**: given a finite-dimensional `A`-comodule `ρ`
with basis `b : Basis (Fin n) k V`, `endComodule ρ b` is the comodule on `Fin n × Fin n → k`
(representing `n × n` matrices) with action `(g · T) = M(g) * T * M(g)⁻¹`! -/
noncomputable def endComodule {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) {n : ℕ} (b : Module.Basis (Fin n) k V) :
    Comodule k A (Fin n × Fin n → k) :=
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ρ.matrixCoeff b i j
  let C : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
    Matrix.of fun p q => ρ.matrixCoeff b p.1 q.1 * HopfAlgebra.antipode k (ρ.matrixCoeff b q.2 p.2)
  comoduleOfMatrix C
    (by
      intro ⟨i, j⟩ ⟨p, q⟩
      change Coalgebra.counit (R := k) (ρ.matrixCoeff b i p * HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) = _
      have h1 : Coalgebra.counit (R := k) (ρ.matrixCoeff b i p * HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
          Coalgebra.counit (R := k) (ρ.matrixCoeff b i p) *
            Coalgebra.counit (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) :=
        map_mul (Bialgebra.counitAlgHom k A) _ _
      rw [h1]
      have hS : Coalgebra.counit (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
          Coalgebra.counit (R := k) (ρ.matrixCoeff b q j) :=
        LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) (ρ.matrixCoeff b q j)
      rw [hS, ρ.counit_matrixCoeff b i p, ρ.counit_matrixCoeff b q j, Matrix.one_apply]
      by_cases hip : i = p <;> by_cases hjq : j = q <;> simp [hip, hjq, eq_comm])
    (by
      intro ⟨i, j⟩ ⟨p, q⟩
      change Coalgebra.comul (R := k) (ρ.matrixCoeff b i p * HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
        ∑ l : Fin n × Fin n,
          (ρ.matrixCoeff b i l.1 * HopfAlgebra.antipode k (ρ.matrixCoeff b l.2 j)) ⊗ₜ[k]
            (ρ.matrixCoeff b l.1 p * HopfAlgebra.antipode k (ρ.matrixCoeff b q l.2))
      have hcom_mul : Coalgebra.comul (R := k) (ρ.matrixCoeff b i p * HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
          Coalgebra.comul (R := k) (ρ.matrixCoeff b i p) *
            Coalgebra.comul (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) :=
        map_mul (Bialgebra.comulAlgHom k A) _ _
      have hcom_S : Coalgebra.comul (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
          ∑ r : Fin n, HopfAlgebra.antipode k (ρ.matrixCoeff b r j) ⊗ₜ[k]
            HopfAlgebra.antipode k (ρ.matrixCoeff b q r) := by
        let M_S : Matrix (Fin n) (Fin n) A := M.map (HopfAlgebra.antipodeAlgHom k A).toRingHom
        have hM_mul_MS : M * M_S = 1 := by
          ext a c
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hanti := LinearMap.congr_fun
            (congrArg WithConv.ofConv (LinearMap.id_mul_antipode (R := k) (C := A))) (ρ.matrixCoeff b a c)
          have h1 : (WithConv.toConv (LinearMap.id (R := k) (M := A)) *
              WithConv.toConv (HopfAlgebra.antipode k (A := A))).ofConv (ρ.matrixCoeff b a c) =
              ∑ l : Fin n, ρ.matrixCoeff b a l * HopfAlgebra.antipode k (ρ.matrixCoeff b l c) := by
            rw [LinearMap.convMul_def]
            change (LinearMap.mul' k A)
              ((TensorProduct.map LinearMap.id (HopfAlgebra.antipode k))
                (Coalgebra.comul (R := k) (ρ.matrixCoeff b a c))) = _
            rw [ρ.comul_matrixCoeff b a c, map_sum, map_sum]
            simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
          rw [h1] at hanti
          have h2 : (1 : WithConv (A →ₗ[k] A)).ofConv (ρ.matrixCoeff b a c) =
              algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff b a c)) := rfl
          rw [h2, ρ.counit_matrixCoeff b a c] at hanti
          simpa [M, M_S, Matrix.map_apply] using hanti
        have hMS_mul_M : M_S * M = 1 := by
          ext a c
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hanti := LinearMap.congr_fun
            (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (ρ.matrixCoeff b a c)
          have h1 : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
              WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (ρ.matrixCoeff b a c) =
              ∑ l : Fin n, HopfAlgebra.antipode k (ρ.matrixCoeff b a l) * ρ.matrixCoeff b l c := by
            rw [LinearMap.convMul_def]
            change (LinearMap.mul' k A)
              ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
                (Coalgebra.comul (R := k) (ρ.matrixCoeff b a c))) = _
            rw [ρ.comul_matrixCoeff b a c, map_sum, map_sum]
            simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
          rw [h1] at hanti
          have h2 : (1 : WithConv (A →ₗ[k] A)).ofConv (ρ.matrixCoeff b a c) =
              algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff b a c)) := rfl
          rw [h2, ρ.counit_matrixCoeff b a c] at hanti
          simpa [M, M_S, Matrix.map_apply] using hanti
        let ΔM : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M.map (Bialgebra.comulAlgHom k A).toRingHom
        let ΔMS : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M_S.map (Bialgebra.comulAlgHom k A).toRingHom
        let inclL : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeLeft
        let inclR : A →ₐ[k] A ⊗[k] A := Algebra.TensorProduct.includeRight
        let L : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M.map inclL.toRingHom
        let R_mat : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M.map inclR.toRingHom
        let LS : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M_S.map inclL.toRingHom
        let RS : Matrix (Fin n) (Fin n) (A ⊗[k] A) := M_S.map inclR.toRingHom
        have hΔM_eq : ΔM = L * R_mat := by
          ext a c
          change Coalgebra.comul (R := k) (ρ.matrixCoeff b a c) =
            ∑ l : Fin n, inclL (ρ.matrixCoeff b a l) * inclR (ρ.matrixCoeff b l c)
          rw [ρ.comul_matrixCoeff b a c]
          refine Finset.sum_congr rfl fun l _ => ?_
          change ρ.matrixCoeff b a l ⊗ₜ[k] ρ.matrixCoeff b l c =
            (ρ.matrixCoeff b a l ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] ρ.matrixCoeff b l c)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hΔ_inv : ΔMS * ΔM = 1 := by
          rw [← Matrix.map_mul, hMS_mul_M, Matrix.map_one _ (map_zero _) (map_one _)]
        have hL_inv : L * LS = 1 := by
          rw [← Matrix.map_mul, hM_mul_MS, Matrix.map_one _ (map_zero _) (map_one _)]
        have hR_inv : R_mat * RS = 1 := by
          rw [← Matrix.map_mul, hM_mul_MS, Matrix.map_one _ (map_zero _) (map_one _)]
        have hΔMS_eq : ΔMS = RS * LS := by
          calc ΔMS = ΔMS * 1 := (Matrix.mul_one _).symm
            _ = ΔMS * ((L * (R_mat * RS)) * LS) := by rw [hR_inv, Matrix.mul_one L, hL_inv]
            _ = (ΔMS * (L * R_mat)) * (RS * LS) := by simp [Matrix.mul_assoc]
            _ = (ΔMS * ΔM) * (RS * LS) := by rw [← hΔM_eq]
            _ = RS * LS := by rw [hΔ_inv, Matrix.one_mul]
        have hEntry := congrFun (congrFun hΔMS_eq q) j
        change Coalgebra.comul (R := k) (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
          ∑ r : Fin n, inclR (HopfAlgebra.antipode k (ρ.matrixCoeff b q r)) *
            inclL (HopfAlgebra.antipode k (ρ.matrixCoeff b r j)) at hEntry
        rw [hEntry]
        refine Finset.sum_congr rfl fun r _ => ?_
        change ((1 : A) ⊗ₜ[k] HopfAlgebra.antipode k (ρ.matrixCoeff b q r)) *
            (HopfAlgebra.antipode k (ρ.matrixCoeff b r j) ⊗ₜ[k] (1 : A)) =
          HopfAlgebra.antipode k (ρ.matrixCoeff b r j) ⊗ₜ[k] HopfAlgebra.antipode k (ρ.matrixCoeff b q r)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [hcom_mul, ρ.comul_matrixCoeff b i p, hcom_S, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      rw [Fintype.sum_prod_type])

lemma endComodule_toAutHom_apply {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) {n : ℕ} (b : Module.Basis (Fin n) k V)
    (g : WithConv (A →ₐ[k] k)) (T : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (endComodule ρ b).toAutHom g (fun p : Fin n × Fin n => T p.1 p.2) (i, j) =
      ((LinearMap.toMatrix b b (ρ.toAutHom g).toLinearMap) * T *
        (LinearMap.toMatrix b b (ρ.toAutHom g⁻¹).toLinearMap)) i j := by
  rw [endComodule, comoduleOfMatrix_toAutHom_apply]
  have hM : ∀ (h : WithConv (A →ₐ[k] k)) (a c : Fin n),
      h.ofConv (ρ.matrixCoeff b a c) = LinearMap.toMatrix b b (ρ.toAutHom h).toLinearMap a c := by
    intro h a c
    rw [LinearMap.toMatrix_apply]
    change h.ofConv (ρ.matrixCoeff b a c) =
      b.repr ((TensorProduct.rid k V) (h.ofConv.toLinearMap.lTensor V (ρ.coact (b c)))) a
    rw [ρ.coact_basis b c, map_sum, map_sum, map_sum]
    simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]
  change (∑ p : Fin n × Fin n,
      g.ofConv (ρ.matrixCoeff b i p.1 * HopfAlgebra.antipode k (ρ.matrixCoeff b p.2 j)) * T p.1 p.2) = _
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have h1 := hM g i p
  have h2 : g.ofConv (HopfAlgebra.antipode k (ρ.matrixCoeff b q j)) =
      LinearMap.toMatrix b b (ρ.toAutHom g⁻¹).toLinearMap q j := hM g⁻¹ q j
  rw [h1, h2]
  ring

/-- **Subcomodule criterion via `k`-points**: over `k = k̄`, if `A` is a reduced finitely generated
Hopf algebra and `U ≤ V` is a `k`-subspace of a right `A`-comodule `ρ` that is invariant under
`ρ.toAutHom g` for every `g ∈ G(k)`, then `U` is a subcomodule! -/
theorem subcomodule_of_invariant_kPoints {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Comodule k A V) (U : Submodule k V)
    (hinv : ∀ (g : WithConv (A →ₐ[k] k)), ∀ u ∈ U, ρ.toAutHom g u ∈ U) :
    ∀ u ∈ U, ρ.coact u ∈ LinearMap.range (U.subtype.rTensor A) := by
  classical
  -- Extend a basis of `U` to a basis of `V` (via `U ⊕ W = V`, using `Submodule.exists_isCompl`)!
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let e : (U × W) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl U W hUW
  let projW : V →ₗ[k] W := LinearMap.snd k U W ∘ₗ e.symm.toLinearMap
  let projU : V →ₗ[k] U := LinearMap.fst k U W ∘ₗ e.symm.toLinearMap
  have hdecomp : ∀ v : V, U.subtype (projU v) + W.subtype (projW v) = v := fun v => by
    have h1 := e.apply_symm_apply v
    simpa [e, projU, projW] using h1
  have hprojW_U : ∀ u ∈ U, projW u = 0 := fun u hu => by
    have he : e (⟨u, hu⟩, (0 : W)) = u := by simp [e]
    rw [← he]
    simp [projW]
  intro u hu
  -- Show `(projW.rTensor A) (ρ.coact u) = 0` by checking every `φ : W →ₗ[k] k` and `g : A →ₐ[k] k`!
  have hWzero : projW.rTensor A (ρ.coact u) = 0 := by
    let bW := Module.Basis.ofVectorSpace k W
    let bA := Module.Basis.ofVectorSpace k A
    -- Actually, apply `tensor_eq_zero` via `(φ.rTensor A)` into `k ⊗ A ≃ A`!
    have hkill : ∀ φ : W →ₗ[k] k, (TensorProduct.lid k A) (φ.rTensor A (projW.rTensor A (ρ.coact u))) = 0 := by
      intro φ
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := _) ?_).eq_zero
      intro gAlg
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv gAlg
      have hcomm : gAlg ((TensorProduct.lid k A) (φ.rTensor A (projW.rTensor A (ρ.coact u)))) =
          φ (projW (ρ.toAutHom g u)) := by
        have hm : gAlg.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
              (φ ∘ₗ projW).rTensor A =
            (φ ∘ₗ projW) ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ gAlg.toLinearMap.lTensor V := by
          apply TensorProduct.ext'; intro v a
          simp [TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul, Algebra.smul_def, mul_comm]
        have h1 := LinearMap.congr_fun hm (ρ.coact u)
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
        have hr : (φ ∘ₗ projW).rTensor A = φ.rTensor A ∘ₗ projW.rTensor A := by
          apply TensorProduct.ext'; intro v a; rfl
        rw [hr] at h1
        exact h1
      rw [hcomm, hprojW_U _ (hinv g u hu), map_zero]
    -- Deduce `z = projW.rTensor A (ρ.coact u) = 0` in `W ⊗[k] A` using `bW`!
    obtain ⟨s, hs⟩ := eq_sum_tensorBasisCoord bA (projW.rTensor A (ρ.coact u))
    rw [hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    -- Show `tensorBasisCoord bA i z = 0` in `W` by checking every `φ : W →ₗ[k] k`!
    have hw0 : tensorBasisCoord bA i (projW.rTensor A (ρ.coact u)) = 0 := by
      by_contra hne
      let bW' := Module.Basis.ofVectorSpace k W
      have hrepr : bW'.repr (tensorBasisCoord bA i (projW.rTensor A (ρ.coact u))) ≠ 0 :=
        fun h => hne (bW'.repr.injective (h.trans (map_zero _).symm))
      obtain ⟨j, hj⟩ : ∃ j, bW'.repr (tensorBasisCoord bA i (projW.rTensor A (ρ.coact u))) j ≠ 0 := by
        by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
      let φ : W →ₗ[k] k := bW'.coord j
      have h0 := hkill φ
      rw [hs, map_sum, map_sum] at h0
      have h0' : ∑ r ∈ s, φ (tensorBasisCoord bA r (projW.rTensor A (ρ.coact u))) • bA r = 0 := by
        simpa [TensorProduct.lid_tmul] using h0
      have hi_mem : i ∈ s := by
        by_contra hnot
        have := congrArg (tensorBasisCoord bA i) hs
        rw [map_sum] at this
        have hsum0 : ∑ r ∈ s, tensorBasisCoord bA i (tensorBasisCoord bA r (projW.rTensor A (ρ.coact u)) ⊗ₜ[k] bA r) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hne_ri : i ≠ r := fun h => hnot (h ▸ hr)
          simp [tensorBasisCoord_tmul, Module.Basis.coord_apply, bA.repr_self,
            Finsupp.single_eq_of_ne hne_ri]
        rw [hsum0] at this
        exact hne this
      exact hj ((linearIndependent_iff'.mp bA.linearIndependent) s _ h0' i hi_mem)
    rw [hw0, TensorProduct.zero_tmul]
  -- Now `ρ.coact u = (U.subtype.rTensor A) ((projU.rTensor A) (ρ.coact u))`!
  refine ⟨projU.rTensor A (ρ.coact u), ?_⟩
  have hsum_id : U.subtype.rTensor A ∘ₗ projU.rTensor A + W.subtype.rTensor A ∘ₗ projW.rTensor A =
      LinearMap.id := by
    apply TensorProduct.ext'; intro v a
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.id_apply, ← TensorProduct.add_tmul, hdecomp v]
  have h1 := LinearMap.congr_fun hsum_id (ρ.coact u)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hWzero,
    map_zero, add_zero] at h1
  exact h1

/-- Cramer's rule helper: if `A : Matrix (Fin d) (Fin d) T` has unit determinant and replacing
any single row of `A` by `v : Fin d → T` produces determinant `0`, then `v = 0`. -/
private lemma vec_eq_zero_of_det_updateRow_eq_zero {T : Type*} [CommRing T] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) T) (hunit : IsUnit A.det) (v : Fin d → T)
    (hdet : ∀ i : Fin d, (A.updateRow i v).det = 0) :
    v = 0 := by
  have hcramer : Aᵀ.cramer v = 0 := by
    ext i
    rw [Matrix.cramer_transpose_apply, hdet i]; rfl
  rw [Matrix.cramer_eq_adjugate_mulVec] at hcramer
  have hmul := congrArg (Aᵀ.mulVec) hcramer
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  obtain ⟨u, hu⟩ := hunit
  ext j
  have hj := congrFun hmul j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hu] at hj
  have := congrArg (fun x => (u⁻¹ : Tˣ).1 * x) hj
  simpa [← mul_assoc] using this

/-- **Chevalley's Semi-Invariant Theorem (Scheme-Theoretic)**:
for any finitely generated Hopf algebra `A` over a field `k` and any Hopf ideal `J` of `A`
(cutting out a closed subgroup scheme `H = Spec (A ⧸ J)` of `G = Spec A`), there exist `N : ℕ`
with `0 < N` and a rational `G`-representation `ρ : Comodule k A (Fin N → k)` such that,
setting `v₀ := Pi.single (0 : Fin N) (1 : k)`:
1. For EVERY commutative `k`-algebra `T` and EVERY `T`-point `g : WithConv (A →ₐ[k] T)`:
   `KillsIdeal k A J g ↔ ∀ i : Fin N, i ≠ 0 → g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin N)) i 0) = 0`.
2. In particular, on `k`-points `g : WithConv (A →ₐ[k] k)`:
   `KillsIdeal k A J g ↔ ∃ c : k, ρ.toAutHom g v₀ = c • v₀` (and then `c = g.ofConv (ρ.matrixCoeff _ 0 0) ≠ 0`). -/
theorem chevalley_semi_invariant {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k] :
    ∃ (N : ℕ) (ρ : Comodule k A (Fin (N + 1) → k)),
      (∀ (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)),
        KillsIdeal k A J g ↔
          ∀ i : Fin (N + 1), i ≠ 0 →
            g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i 0) = 0) ∧
      (∀ (g : WithConv (A →ₐ[k] k)),
        KillsIdeal k A J g ↔
          ∃ c : k, ρ.toAutHom g (Pi.single (0 : Fin (N + 1)) (1 : k)) =
            c • (Pi.single (0 : Fin (N + 1)) (1 : k))) := by
  classical
  -- Step 1: `A` is Noetherian, so `J` has a finite generating set `S`. Embed `S` into a finite-dim
  -- subcomodule `W ⊆ regularComodule k A`!
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hJfg : J.FG := IsNoetherian.noetherian J
  obtain ⟨S, hS⟩ := hJfg
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have : Module.Finite k W.toSubmodule := hWfin
  -- Step 2: Let `W₀ = W ∩ J` inside `W`. Pick a basis `b : Fin n → W` whose first `d` vectors span `W₀`!
  let W₀ : Submodule k W.toSubmodule := (J.restrictScalars k).comap W.toSubmodule.subtype
  obtain ⟨W₁, hWcompl⟩ := Submodule.exists_isCompl W₀
  have : Module.Free k W₀ := Module.Free.of_divisionRing k W₀
  have : Module.Free k W₁ := Module.Free.of_divisionRing k W₁
  let b₀ := Module.finBasis k W₀
  let b₁ := Module.finBasis k W₁
  let d : ℕ := Module.finrank k W₀
  let d₁ : ℕ := Module.finrank k W₁
  let n : ℕ := d + d₁
  let eProd : (W₀ × W₁) ≃ₗ[k] W.toSubmodule := Submodule.prodEquivOfIsCompl W₀ W₁ hWcompl
  let b : Module.Basis (Fin n) k W.toSubmodule := ((b₀.prod b₁).map eProd).reindex finSumFinEquiv
  have hb_lt : ∀ i : Fin d, (b (Fin.castAdd d₁ i)).1 ∈ J := fun i => by
    have hsymm : finSumFinEquiv.symm (Fin.castAdd d₁ i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm
    have h1 : b (Fin.castAdd d₁ i) = (b₀ i : W.toSubmodule) := by
      simp [b, eProd, hsymm]
    rw [h1]
    exact (b₀ i).2
  have hW₀_eq : ∀ w : W.toSubmodule, w.1 ∈ J ↔ ∀ r : Fin d₁, b.repr w (Fin.natAdd d r) = 0 := by
    intro w
    let x := eProd.symm w
    have hx : w = (x.1 : W.toSubmodule) + (x.2 : W.toSubmodule) := (eProd.apply_symm_apply w).symm
    have hrepr_r : ∀ r : Fin d₁, b.repr w (Fin.natAdd d r) = b₁.repr x.2 r := fun r => by
      have hsymm : finSumFinEquiv.symm (Fin.natAdd d r) = Sum.inr r :=
        finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right r).symm
      simp [b, x, hsymm]
    constructor
    · intro hw r
      rw [hrepr_r]
      have hx2_mem : x.2.1 ∈ W₀ := by
        have hsub : (x.2 : W.toSubmodule) = w - (x.1 : W.toSubmodule) := eq_sub_of_add_eq' hx.symm
        change (x.2 : W.toSubmodule).1 ∈ J
        rw [hsub, Submodule.coe_sub]
        exact J.sub_mem hw x.1.2
      have hx2_zero : x.2 = 0 := Subtype.ext (hWcompl.disjoint.le_bot ⟨hx2_mem, x.2.2⟩)
      rw [hx2_zero, map_zero, Finsupp.zero_apply]
    · intro hall
      have hx2_zero : x.2 = 0 := by
        apply b₁.repr.injective; rw [map_zero]; ext r
        rw [← hrepr_r r, hall r]; rfl
      rw [hx, hx2_zero, ZeroMemClass.coe_zero, add_zero]
      exact x.1.2
  -- Step 3: For every `T` and `g ∈ G(T)`, `KillsIdeal k A J g` iff the lower-left `d₁ × d` block
  -- of `M_g = M.map g` vanishes!
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => W.toComodule.matrixCoeff b i j
  have hblock : ∀ (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)),
      KillsIdeal k A J g ↔
        ∀ (r : Fin d₁) (j : Fin d), g.ofConv (M (Fin.natAdd d r) (Fin.castAdd d₁ j)) = 0 := by
    intro T _ _ g
    constructor
    · intro hkill r j
      -- Push `Δ(b (castAdd j)) = ∑ i, b i ⊗ M i (castAdd j)` along `mk_J ⊗ g`!
      let gQ : (A ⧸ J) →ₐ[k] T := Ideal.Quotient.liftₐ J g.ofConv hkill
      have hzero_tens : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) g.ofConv)
          (Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1) = 0 := by
        have hcomp : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) g.ofConv =
            (Algebra.TensorProduct.map (AlgHom.id k (A ⧸ J)) gQ).comp
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J)) := by
          apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
        rw [hcomp, AlgHom.comp_apply]
        have hmk : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J))
            (Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk J (b (Fin.castAdd d₁ j)).1) :=
          (Bialgebra.Quotient.comul_mk J _).symm
        rw [hmk, Ideal.Quotient.eq_zero_iff_mem.mpr (hb_lt j), map_zero, map_zero]
      -- Expand `Coalgebra.comul (b (castAdd j)).1 = ∑ i, (b i).1 ⊗ M i (castAdd j)`!
      have hco : Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1 =
          ∑ i : Fin n, (b i).1 ⊗ₜ[k] M i (Fin.castAdd d₁ j) := by
        have h1 := W.toComodule_coact (b (Fin.castAdd d₁ j))
        rw [W.toComodule.coact_basis b (Fin.castAdd d₁ j), map_sum] at h1
        simpa [regularComodule, M] using h1.symm
      rw [hco, map_sum] at hzero_tens
      -- Build a `k`-linear functional `φ : (A ⧸ J) →ₗ[k] k` with `φ(mk J (b (natAdd r))) = 1`
      -- and `φ(mk J (b i)) = 0` for all `i ≠ natAdd r`!
      have hlin : LinearIndependent k (fun s : Fin d₁ => Ideal.Quotient.mk J (b (Fin.natAdd d s)).1) := by
        rw [linearIndependent_iff']
        intro finset c hsum s hs
        let w : W.toSubmodule := ∑ t ∈ finset, c t • b (Fin.natAdd d t)
        have hwJ : w.1 ∈ J := by
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          change (Ideal.Quotient.mkₐ k J) w.1 = 0
          simp only [w, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
          exact hsum
        have h0 := (hW₀_eq w).mp hwJ s
        simp only [w, map_sum, map_smul, b.repr_self] at h0
        rw [finsupp_finset_sum_apply] at h0
        simp only [Finsupp.smul_apply, Finsupp.single_apply] at h0
        rw [Finset.sum_eq_single s] at h0
        · simpa using h0
        · intro t _ hts
          have hne : Fin.natAdd d t ≠ Fin.natAdd d s := fun h => hts (Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega))
          simp [hne]
        · intro hnot; exact absurd hs hnot
      -- Extend `Submodule.span k (range ...)` to a functional `φ : (A ⧸ J) →ₗ[k] k`!
      let bQ : Module.Basis (Fin d₁) k (Submodule.span k (Set.range fun s : Fin d₁ =>
          Ideal.Quotient.mk J (b (Fin.natAdd d s)).1)) := Module.Basis.span hlin
      obtain ⟨Qcompl, hQcompl⟩ := Submodule.exists_isCompl
        (Submodule.span k (Set.range fun s : Fin d₁ => Ideal.Quotient.mk J (b (Fin.natAdd d s)).1))
      let eQ : (_ × Qcompl) ≃ₗ[k] (A ⧸ J) := Submodule.prodEquivOfIsCompl _ Qcompl hQcompl
      let φ : (A ⧸ J) →ₗ[k] k := (bQ.coord r) ∘ₗ LinearMap.fst k _ Qcompl ∘ₗ eQ.symm.toLinearMap
      have hφ_natAdd : ∀ s : Fin d₁, φ (Ideal.Quotient.mk J (b (Fin.natAdd d s)).1) =
          if s = r then 1 else 0 := fun s => by
        have hmem : Ideal.Quotient.mk J (b (Fin.natAdd d s)).1 =
            (bQ s : A ⧸ J) := congrArg Subtype.val (Module.Basis.span_apply hlin s).symm
        have he : eQ (bQ s, (0 : Qcompl)) = (bQ s : A ⧸ J) := by simp [eQ]
        rw [hmem, ← he]
        simp [φ, Module.Basis.coord_apply, Finsupp.single_apply]
      have hφ_castAdd : ∀ s : Fin d, φ (Ideal.Quotient.mk J (b (Fin.castAdd d₁ s)).1) = 0 := fun s => by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hb_lt s), map_zero]
      -- Apply `(TensorProduct.lid k T) ∘ (φ.rTensor T)` to `hzero_tens`!
      have hev := congrArg (fun z => (TensorProduct.lid k T) (φ.rTensor T z)) hzero_tens
      rw [map_zero, map_zero, map_sum, map_sum] at hev
      have hsum_split :
          (∑ i : Fin n, (TensorProduct.lid k T)
            (φ.rTensor T ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) g.ofConv)
              ((b i).1 ⊗ₜ[k] M i (Fin.castAdd d₁ j))))) =
          g.ofConv (M (Fin.natAdd d r) (Fin.castAdd d₁ j)) := by
        rw [Finset.sum_eq_single (Fin.natAdd d r)]
        · simp only [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
          change φ (Ideal.Quotient.mk J (b (Fin.natAdd d r)).1) • _ = _
          simp only [hφ_natAdd r, ↓reduceIte, one_smul]
        · intro i _ hir
          simp only [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
          change φ (Ideal.Quotient.mk J (b i).1) • _ = 0
          cases h : finSumFinEquiv.symm i with
          | inl s =>
            have hs : Fin.castAdd d₁ s = i := by
              simpa [h] using finSumFinEquiv.apply_symm_apply i
            rw [← hs, hφ_castAdd s, zero_smul]
          | inr s =>
            have hs : Fin.natAdd d s = i := by
              simpa [h] using finSumFinEquiv.apply_symm_apply i
            have hsr : s ≠ r := fun h' => hir (by rw [← hs, h'])
            simp only [← hs, hφ_natAdd s, hsr, ↓reduceIte, zero_smul]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      rw [hsum_split] at hev
      exact hev
    · intro hzero
      -- Prove `g.ofConv` vanishes on `J = Ideal.span S` by showing it vanishes on every `b (castAdd j)`!
      have hkill_b : ∀ j : Fin d, g.ofConv (b (Fin.castAdd d₁ j)).1 = 0 := by
        intro j
        have hco : Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1 =
            ∑ i : Fin n, (b i).1 ⊗ₜ[k] M i (Fin.castAdd d₁ j) := by
          have h1 := W.toComodule_coact (b (Fin.castAdd d₁ j))
          rw [W.toComodule.coact_basis b (Fin.castAdd d₁ j), map_sum] at h1
          simpa [regularComodule, M] using h1.symm
        -- Apply `(TensorProduct.lid k T) ∘ (counit ⊗ g)` to `Δ(b (castAdd j))`: LHS = `g(b (castAdd j))`!
        have hlhs : (TensorProduct.lid k T)
            ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) g.ofConv)
              (Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1)) =
            g.ofConv (b (Fin.castAdd d₁ j)).1 := by
          have hm : (TensorProduct.lid k T).toLinearMap ∘ₗ
                (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) g.ofConv).toLinearMap =
              g.ofConv.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
                (Coalgebra.counit (R := k) (A := A)).rTensor A := by
            apply TensorProduct.ext'; intro a₁ a₂
            simp [TensorProduct.lid_tmul, map_smul]
          have h1 := LinearMap.congr_fun hm (Coalgebra.comul (R := k) (b (Fin.castAdd d₁ j)).1)
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at h1
          rw [h1]
          have hc := congrArg (TensorProduct.lid k A).toLinearMap
            (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A))
              (b (Fin.castAdd d₁ j)).1)
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
            TensorProduct.lid_tmul, one_smul] at hc
          rw [hc]
        rw [← hlhs, hco, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Algebra.TensorProduct.map_tmul, TensorProduct.lid_tmul, Bialgebra.counitAlgHom_apply]
        cases h : finSumFinEquiv.symm i with
        | inl s =>
          have hs : Fin.castAdd d₁ s = i := by simpa [h] using finSumFinEquiv.apply_symm_apply i
          rw [← hs]
          have heps0 : Coalgebra.counit (R := k) (b (Fin.castAdd d₁ s)).1 = 0 :=
            Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) (hb_lt s)
          rw [heps0, zero_smul]
        | inr s =>
          have hs : Fin.natAdd d s = i := by simpa [h] using finSumFinEquiv.apply_symm_apply i
          rw [← hs, hzero s j, smul_zero]
      intro x hx
      rw [← hS] at hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro s hs
        let w : W.toSubmodule := ⟨s, hSW s hs⟩
        have hwJ : w.1 ∈ J := by rw [← hS]; exact Ideal.subset_span hs
        have hw_eq : w = ∑ j : Fin d, b.repr w (Fin.castAdd d₁ j) • b (Fin.castAdd d₁ j) := by
          conv_lhs => rw [← b.sum_repr w]
          have hsum_split : ∀ (f : Fin (d + d₁) → W.toSubmodule),
              (∑ i : Fin (d + d₁), f i) =
                (∑ j : Fin d, f (Fin.castAdd d₁ j)) + (∑ r : Fin d₁, f (Fin.natAdd d r)) :=
            Fin.sum_univ_add
          rw [hsum_split]
          have h2 : (∑ r : Fin d₁, b.repr w (Fin.natAdd d r) • b (Fin.natAdd d r)) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [(hW₀_eq w).mp hwJ r, zero_smul]
          rw [h2, add_zero]
        have hs_eq : s = ∑ j : Fin d, b.repr w (Fin.castAdd d₁ j) • (b (Fin.castAdd d₁ j)).1 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hw_eq
        rw [hs_eq, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, hkill_b j, smul_zero]
      · exact map_zero g.ofConv
      · intro x y _ _ hx' hy'; rw [map_add, hx', hy', add_zero]
      · intro r x _ hx'; rw [smul_eq_mul, map_mul, hx', mul_zero]
  -- Step 4: Pass to `extPowComodule W.toComodule b d` on `PowCard n d → k`, and reindex to `Fin N → k`
  -- sending `I₀ = {0, ..., d-1}` to `0 : Fin N`!
  let I₀ : PowCard n d :=
    ⟨Finset.image (Fin.castAdd d₁) Finset.univ, by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective d d₁), Finset.card_fin]⟩
  have hI₀_emb : ∀ i : Fin d, I₀.emb i = Fin.castAdd d₁ i := by
    have h1 : (Fin.castAdd d₁ : Fin d → Fin n) = I₀.emb :=
      Finset.orderEmbOfFin_unique I₀.2
        (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        (fun _ _ h => h)
    intro i
    exact (congrFun h1 i).symm
  let N_card : ℕ := Fintype.card (PowCard n d)
  have hN_pos : 0 < N_card := Fintype.card_pos_iff.mpr ⟨I₀⟩
  let N : ℕ := N_card - 1
  have hN_eq : Fintype.card (PowCard n d) = N + 1 := by omega
  let e0 : PowCard n d ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN_eq
  let swap0 : Equiv.Perm (Fin (N + 1)) := Equiv.swap (e0 I₀) 0
  let eIdx : PowCard n d ≃ Fin (N + 1) := e0.trans swap0
  have heIdx_I₀ : eIdx I₀ = 0 := by simp [eIdx, swap0]
  -- Transport `extPowComodule W.toComodule b d` along `eIdx : PowCard n d ≃ Fin (N + 1)`!
  let ρPow := extPowComodule W.toComodule b d
  let C_fin : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun i j => compoundMatrix A d M (eIdx.symm i) (eIdx.symm j)
  let ρ : Comodule k A (Fin (N + 1) → k) := comoduleOfMatrix C_fin
    (by
      intro i j
      have h1 := ρPow.counit_matrixCoeff (Pi.basisFun k (PowCard n d)) (eIdx.symm i) (eIdx.symm j)
      rw [extPowComodule_matrixCoeff] at h1
      change Coalgebra.counit (R := k) (compoundMatrix A d M (eIdx.symm i) (eIdx.symm j)) =
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) k) i j
      rw [h1, Matrix.one_apply]
      simp [eIdx.symm.injective.eq_iff])
    (by
      intro i j
      let compFn : PowCard n d → PowCard n d → A := Matrix.of.symm (compoundMatrix A d M)
      change Coalgebra.comul (R := k) (compFn (eIdx.symm i) (eIdx.symm j)) =
        ∑ l : Fin (N + 1), compFn (eIdx.symm i) (eIdx.symm l) ⊗ₜ[k]
          compFn (eIdx.symm l) (eIdx.symm j)
      have h1 := ρPow.comul_matrixCoeff (Pi.basisFun k (PowCard n d)) (eIdx.symm i) (eIdx.symm j)
      have hLHS : ρPow.matrixCoeff (Pi.basisFun k (PowCard n d)) (eIdx.symm i) (eIdx.symm j) =
          compFn (eIdx.symm i) (eIdx.symm j) :=
        extPowComodule_matrixCoeff W.toComodule b d (eIdx.symm i) (eIdx.symm j)
      rw [hLHS] at h1
      rw [h1]
      trans (∑ K : PowCard n d, compFn (eIdx.symm i) K ⊗ₜ[k] compFn K (eIdx.symm j))
      · refine Finset.sum_congr rfl fun K _ => ?_
        rw [show ρPow.matrixCoeff (Pi.basisFun k (PowCard n d)) (eIdx.symm i) K =
              compFn (eIdx.symm i) K from extPowComodule_matrixCoeff W.toComodule b d (eIdx.symm i) K,
            show ρPow.matrixCoeff (Pi.basisFun k (PowCard n d)) K (eIdx.symm j) =
              compFn K (eIdx.symm j) from extPowComodule_matrixCoeff W.toComodule b d K (eIdx.symm j)]
      · symm
        exact Equiv.sum_comp eIdx.symm (fun K => compFn (eIdx.symm i) K ⊗ₜ[k] compFn K (eIdx.symm j)))
  -- Step 5: Prove the equivalence `lower-left block = 0 ↔ off-diagonal column I₀ of compoundMatrix = 0`!
  have hchevalley_T : ∀ (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)),
      KillsIdeal k A J g ↔
        ∀ i : Fin (N + 1), i ≠ 0 →
          g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i 0) = 0 := by
    intro T _ _ g
    rw [hblock T g]
    have hcoeff : ∀ i : Fin (N + 1),
        g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i 0) =
          compoundMatrix T d (M.map g.ofConv.toRingHom) (eIdx.symm i) I₀ := fun i => by
      rw [comoduleOfMatrix_matrixCoeff]
      have h0 : eIdx.symm (0 : Fin (N + 1)) = I₀ := by
        apply eIdx.injective; rw [eIdx.apply_symm_apply, heIdx_I₀]
      rw [show C_fin i 0 = compoundMatrix A d M (eIdx.symm i) I₀ by simp [C_fin, h0]]
      exact congrFun (congrFun (compoundMatrix_map g.ofConv.toRingHom d M) (eIdx.symm i)) I₀
    simp_rw [hcoeff]
    have hiff_I : (∀ i : Fin (N + 1), i ≠ 0 →
          compoundMatrix T d (M.map g.ofConv.toRingHom) (eIdx.symm i) I₀ = 0) ↔
        (∀ I : PowCard n d, I ≠ I₀ →
          compoundMatrix T d (M.map g.ofConv.toRingHom) I I₀ = 0) := by
      constructor
      · intro h I hI
        have hi0 : eIdx I ≠ (0 : Fin (N + 1)) := fun h0 => hI (by
          apply eIdx.injective; rw [h0, heIdx_I₀])
        simpa using h (eIdx I) hi0
      · intro h i hi0
        apply h (eIdx.symm i)
        intro hI
        exact hi0 (by
          have := congrArg eIdx hI
          rw [eIdx.apply_symm_apply, heIdx_I₀] at this
          exact this)
    rw [hiff_I]
    let Mg : Matrix (Fin n) (Fin n) T := M.map g.ofConv.toRingHom
    constructor
    · intro hzero I hI
      rw [compoundMatrix_apply]
      -- Since `I ≠ I₀` and both have cardinality `d`, `I` contains some element `Fin.natAdd d r`!
      have hne : I.1 ≠ I₀.1 := fun h => hI (Subtype.ext h)
      have hnot : ¬ I.1 ⊆ I₀.1 := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I₀.2]))
      obtain ⟨a, haI, haI₀⟩ := Finset.not_subset.mp hnot
      have ha_img : a ∈ Finset.image I.emb Finset.univ := by rwa [I.range_emb]
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp ha_img
      cases h : finSumFinEquiv.symm a with
      | inl s =>
        have hs : Fin.castAdd d₁ s = a := by simpa [h] using finSumFinEquiv.apply_symm_apply a
        exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩) haI₀
      | inr r =>
        have hr : Fin.natAdd d r = a := by simpa [h] using finSumFinEquiv.apply_symm_apply a
        apply Matrix.det_eq_zero_of_row_eq_zero i₀
        intro j
        simp only [Matrix.submatrix_apply, hi₀, hI₀_emb, ← hr, Matrix.map_apply]
        exact hzero r j
    · intro hcomp_zero r j
      -- First show `A₀ = Mg.submatrix I₀ I₀` has unit determinant using `Mg⁻¹ = M.map g⁻¹`!
      let Mginv : Matrix (Fin n) (Fin n) T := M.map g⁻¹.ofConv.toRingHom
      have hMg_inv : Mginv * Mg = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        have h1 : (g⁻¹ * g).ofConv (W.toComodule.matrixCoeff b a c) =
            ∑ l : Fin n, g⁻¹.ofConv (W.toComodule.matrixCoeff b a l) *
              g.ofConv (W.toComodule.matrixCoeff b l c) := by
          rw [AlgHom.convMul_def]
          change (Algebra.TensorProduct.lmul' k)
            ((Algebra.TensorProduct.map g⁻¹.ofConv g.ofConv)
              (Coalgebra.comul (R := k) (W.toComodule.matrixCoeff b a c))) = _
          rw [W.toComodule.comul_matrixCoeff b a c, map_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ => by simp
        rw [inv_mul_cancel] at h1
        have h2 : (1 : WithConv (A →ₐ[k] T)).ofConv (W.toComodule.matrixCoeff b a c) =
            algebraMap k T (Coalgebra.counit (R := k) (W.toComodule.matrixCoeff b a c)) := rfl
        rw [h2, W.toComodule.counit_matrixCoeff b a c] at h1
        change (∑ l : Fin n, g⁻¹.ofConv (W.toComodule.matrixCoeff b a l) *
          g.ofConv (W.toComodule.matrixCoeff b l c)) = if a = c then 1 else 0
        rw [← h1]
        by_cases hac : a = c <;> simp [hac]
      have hcomp_inv : compoundMatrix T d Mginv * compoundMatrix T d Mg = 1 := by
        rw [← compoundMatrix_mul, hMg_inv, compoundMatrix_one]
      have hdet_unit : IsUnit (Mg.submatrix I₀.emb I₀.emb).det := by
        have h1 := congrFun (congrFun hcomp_inv I₀) I₀
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single I₀] at h1
        · exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1)
        · intro I _ hI; rw [hcomp_zero I hI, mul_zero]
        · intro h; exact absurd (Finset.mem_univ I₀) h
      -- Now apply Cramer's rule to `A₀ = Mg.submatrix I₀ I₀` and row vector `v(l) = Mg (natAdd r) (castAdd l)`!
      let A₀ : Matrix (Fin d) (Fin d) T := Mg.submatrix I₀.emb I₀.emb
      let v : Fin d → T := fun l => Mg (Fin.natAdd d r) (Fin.castAdd d₁ l)
      have hv0 : v = 0 := by
        apply vec_eq_zero_of_det_updateRow_eq_zero A₀ hdet_unit v
        intro k₀
        -- Replace `Fin.castAdd d₁ k₀` by `Fin.natAdd d r` inside `I₀.1`!
        let s' : Finset (Fin n) := insert (Fin.natAdd d r) (I₀.1.erase (Fin.castAdd d₁ k₀))
        have hmem_k₀ : Fin.castAdd d₁ k₀ ∈ I₀.1 :=
          Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩
        have hnot_r : Fin.natAdd d r ∉ I₀.1 := by
          intro h
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
          have : (Fin.castAdd d₁ s).1 = (Fin.natAdd d r).1 := congrArg Fin.val hs
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        have hcard' : s'.card = d := by
          rw [Finset.card_insert_of_notMem (fun h => hnot_r (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem hmem_k₀, I₀.2]
          have hd_pos : 0 < d := Fin.pos k₀
          omega
        let I' : PowCard n d := ⟨s', hcard'⟩
        have hI'_ne : I' ≠ I₀ := fun h => hnot_r (by
          have : Fin.natAdd d r ∈ I'.1 := Finset.mem_insert_self _ _
          rwa [h] at this)
        have hdet_I' : (Mg.submatrix I'.emb I₀.emb).det = 0 := hcomp_zero I' hI'_ne
        -- Show `A₀.updateRow k₀ v` is a row-permutation of `Mg.submatrix I'.emb I₀.emb`!
        let f : Fin d → Fin n := Function.update (fun i : Fin d => Fin.castAdd d₁ i) k₀ (Fin.natAdd d r)
        have hf_mem : ∀ i : Fin d, f i ∈ I'.1 := fun i => by
          by_cases hik : i = k₀
          · subst hik; simp [f, I', s']
          · simp only [f, Function.update_of_ne hik, I', s', Finset.mem_insert, Finset.mem_erase]
            right
            exact ⟨fun h => hik (Fin.castAdd_injective d d₁ h),
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ h
          dsimp only [f] at h
          by_cases h1 : i₁ = k₀ <;> by_cases h2 : i₂ = k₀
          · exact h1.trans h2.symm
          · rw [h1, Function.update_self, Function.update_of_ne h2] at h
            have := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            omega
          · rw [h2, Function.update_self, Function.update_of_ne h1] at h
            have := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            omega
          · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
            exact Fin.castAdd_injective d d₁ h
        have hbij : ∀ i : Fin d, ∃! l : Fin d, I'.emb l = f i := fun i => by
          have hfi : f i ∈ Finset.image I'.emb Finset.univ := by rw [I'.range_emb]; exact hf_mem i
          obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hfi
          exact ⟨l, hl, fun l' hl' => I'.emb.injective (hl'.trans hl.symm)⟩
        let σFun : Fin d → Fin d := fun i => (hbij i).choose
        have hσ_spec : ∀ i : Fin d, I'.emb (σFun i) = f i := fun i => (hbij i).choose_spec.1
        have hσ_inj : Function.Injective σFun := fun i₁ i₂ h =>
          hf_inj (by rw [← hσ_spec i₁, ← hσ_spec i₂, h])
        let σ : Equiv.Perm (Fin d) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
        have hσ_val : ∀ i : Fin d, I'.emb (σ i) = f i := hσ_spec
        have hmat_eq : A₀.updateRow k₀ v = (Mg.submatrix I'.emb I₀.emb).submatrix σ id := by
          ext i l
          simp only [Matrix.submatrix_apply, id_eq, hσ_val, A₀, v, hI₀_emb]
          by_cases hik : i = k₀
          · subst hik; simp [Matrix.updateRow_self, f]
          · simp [Matrix.updateRow_ne hik, f, Function.update_of_ne hik, hI₀_emb]
        rw [hmat_eq, Matrix.det_permute, hdet_I', mul_zero]
      exact congrFun hv0 j
  refine ⟨N, ρ, hchevalley_T, fun g => ?_⟩
  rw [hchevalley_T k g]
  have hact_v₀ : ∀ i : Fin (N + 1),
      ρ.toAutHom g (Pi.single (0 : Fin (N + 1)) (1 : k)) i =
        g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i 0) := fun i => by
    rw [comoduleOfMatrix_toAutHom_apply, comoduleOfMatrix_matrixCoeff, Finset.sum_eq_single 0]
    · simp
    · intro l _ hl0; simp [hl0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  constructor
  · intro hall
    refine ⟨g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (N + 1))) 0 0), ?_⟩
    ext i
    rw [hact_v₀ i, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, hall i hi]
  · rintro ⟨c, hc⟩ i hi
    have hi' := congrFun hc i
    rw [hact_v₀ i, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi, mul_zero] at hi'
    exact hi'


end CompoundAndChevalley

/-! ### 2. Affine Quotient Groups `G / N` for Normal Closed Subgroups `N ◁ G` (Humphreys §11.5) -/

section AffineQuotientGroup

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Helper: distinct characters `ψ : H →* kˣ` have linearly independent eigenspaces in any
representation `ρ : H →* (V ≃ₗ[k] V)` over a field `k`. -/
private lemma charEigenspace_sum_eq_zero {H : Type*} [Group H] {V : Type*} [AddCommGroup V]
    [Module k V] (ρ : H →* (V ≃ₗ[k] V))
    (s : Finset (H →* kˣ)) (v : (H →* kˣ) → V)
    (hv : ∀ ψ ∈ s, ∀ h : H, ρ h (v ψ) = (ψ h : k) • v ψ)
    (hsum : ∑ ψ ∈ s, v ψ = 0) :
    ∀ ψ ∈ s, v ψ = 0 := by
  classical
  suffices h : ∀ (n : ℕ) (s : Finset (H →* kˣ)), s.card = n →
      ∀ (v : (H →* kˣ) → V),
        (∀ ψ ∈ s, ∀ h : H, ρ h (v ψ) = (ψ h : k) • v ψ) →
        (∑ ψ ∈ s, v ψ = 0) → ∀ ψ ∈ s, v ψ = 0 from h s.card s rfl v hv hsum
  intro n
  induction n with
  | zero =>
    intro s hs _ _ _ ψ hψ
    exact absurd (Finset.card_eq_zero.mp hs ▸ hψ) (Finset.notMem_empty ψ)
  | succ n ih =>
    intro s hs v hv hsum
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨ψ₀, hψ₀⟩ := hne
    let t := s.erase ψ₀
    have ht_card : t.card = n := by
      dsimp only [t]; rw [Finset.card_erase_of_mem hψ₀, hs]; omega
    have ht0 : ∀ ψ ∈ t, v ψ = 0 := by
      intro ψ hψ
      have hne_ψ : ψ ≠ ψ₀ := (Finset.mem_erase.mp hψ).1
      obtain ⟨h, hh⟩ : ∃ h : H, (ψ h : k) ≠ (ψ₀ h : k) := by
        by_contra hall; push Not at hall
        exact hne_ψ (MonoidHom.ext fun x => Units.ext (hall x))
      -- Apply `ρ h - (ψ₀ h) • id` to `∑ χ ∈ s, v χ = 0`!
      have h1 : ∑ χ ∈ t, ((χ h : k) - (ψ₀ h : k)) • v χ = 0 := by
        have hact := congrArg (fun w => ρ h w - (ψ₀ h : k) • w) hsum
        rw [map_sum, Finset.smul_sum, map_zero, smul_zero, sub_self, ← Finset.sum_sub_distrib] at hact
        have hrew : ∀ χ ∈ s, ρ h (v χ) - (ψ₀ h : k) • v χ = ((χ h : k) - (ψ₀ h : k)) • v χ :=
          fun χ hχ => by rw [hv χ hχ h, sub_smul]
        rw [Finset.sum_congr rfl hrew, ← Finset.add_sum_erase s _ hψ₀, sub_self, zero_smul,
          zero_add] at hact
        exact hact
      have h2 := ih t ht_card (fun χ => ((χ h : k) - (ψ₀ h : k)) • v χ)
        (fun χ hχ x => by
          rw [map_smul, hv χ (Finset.mem_of_mem_erase hχ) x, smul_comm])
        h1 ψ hψ
      exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hh)
    have hvψ₀ : v ψ₀ = 0 := by
      rw [← Finset.add_sum_erase s v hψ₀] at hsum
      have hrest : ∑ ψ ∈ t, v ψ = 0 := Finset.sum_eq_zero ht0
      rw [hrest, add_zero] at hsum
      exact hsum
    intro ψ hψ
    by_cases h : ψ = ψ₀
    · exact h ▸ hvψ₀
    · exact ht0 ψ (Finset.mem_erase.mpr ⟨h, hψ⟩)

private lemma comodule_toMatrix_toAutHom {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {V : Type u} [AddCommGroup V] [Module k V] {r : ℕ}
    (C : Comodule k A V) (b : Module.Basis (Fin r) k V)
    (g : WithConv (A →ₐ[k] k)) (i j : Fin r) :
    g.ofConv (C.matrixCoeff b i j) =
      LinearMap.toMatrix b b (C.toAutHom g).toLinearMap i j := by
  rw [LinearMap.toMatrix_apply]
  change g.ofConv (C.matrixCoeff b i j) =
    b.repr ((TensorProduct.rid k V)
      (g.ofConv.toLinearMap.lTensor V (C.coact (b j)))) i
  rw [C.coact_basis b j, map_sum, map_sum, map_sum]
  simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]

set_option maxHeartbeats 800000 in
/-- **Affine Quotient Group `G / N` (Humphreys §11.5)**:
given a reduced finitely generated Hopf algebra `A` over `k = k̄` and a Hopf ideal `J` of `A`
that is normal on `k`-points (`∀ g h ∈ G(k), h ∈ N(k) → g h g⁻¹ ∈ N(k)`), there exist a
finitely generated reduced Hopf algebra `B` over `k` and an injective bialgebra homomorphism
`incl : B →ₐc[k] A` such that:
1. `Function.Injective incl` (so `[IsDomain A] → IsDomain B`).
2. Surjectivity on `k`-points: every `y ∈ (Spec B)(k)` is the image of some `g ∈ (Spec A)(k)`.
3. Exact kernel on `k`-points: `g ∘ incl = 1 ↔ KillsIdeal k A J g`.
4. Dimension formula: if `A ⧸ J` is reduced, `algDim (A ⧸ J) + algDim B = algDim A`. -/
theorem exists_affine_quotient_of_normal {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
    (J : Ideal A) [J.IsHopfIdeal k]
    (hnorm : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A J (g * h * g⁻¹)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (incl : B →ₐc[k] A),
      Function.Injective incl ∧
      (∀ y : WithConv (B →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y) ∧
      (∀ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ KillsIdeal k A J g) ∧
      (∀ [_root_.IsReduced (A ⧸ J)], algDim (A ⧸ J) + algDim B = algDim A) := by
  classical
  -- Step 1: Apply Chevalley's theorem to get `(N, ρ)` with `Stab(k · v₀)(k) = N(k)`!
  obtain ⟨N, ρ, _, hk⟩ := chevalley_semi_invariant (k := k) (A := A) J
  let v₀ : Fin (N + 1) → k := Pi.single (0 : Fin (N + 1)) (1 : k)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrFun h0 (0 : Fin (N + 1))
    simp [v₀] at this
  -- Subgroup `H_pts = N(k)` of `G(k)`
  let H_pts : Subgroup (WithConv (A →ₐ[k] k)) :=
    { carrier := { h | KillsIdeal k A J h }
      one_mem' := fun a ha => by
        change algebraMap k k (Coalgebra.counit (R := k) a) = 0
        rw [Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha, map_zero]
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ a ha => by
        rw [AlgHom.convMul_def]
        let f₁ : (A ⧸ J) →ₐ[k] k := Ideal.Quotient.liftₐ J h₁.ofConv hh₁
        let f₂ : (A ⧸ J) →ₐ[k] k := Ideal.Quotient.liftₐ J h₂.ofConv hh₂
        have hcomp : (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map h₁.ofConv h₂.ofConv) =
            ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map f₁ f₂)).comp
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J)) := by
          apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
        change ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map h₁.ofConv h₂.ofConv))
          (Coalgebra.comul (R := k) a) = 0
        rw [hcomp, AlgHom.comp_apply]
        have hmk : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J))
            (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (Ideal.Quotient.mk J a) :=
          (Bialgebra.Quotient.comul_mk J a).symm
        rw [hmk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
      inv_mem' := fun {h} hh a ha => by
        change h.ofConv (HopfAlgebra.antipode k a) = 0
        exact hh _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha) }
  -- Step 2: `V₀ = span { ρ(g) v₀ | g ∈ G(k) }` is a `G(k)`-invariant subcomodule of `ρ`!
  let V₀ : Submodule k (Fin (N + 1) → k) :=
    Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => ρ.toAutHom g v₀)
  have hV₀_inv : ∀ g : WithConv (A →ₐ[k] k), ∀ u ∈ V₀, ρ.toAutHom g u ∈ V₀ := by
    intro g u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨g * x, ?_⟩
      dsimp only
      rw [map_mul]; rfl
    · rw [map_zero]; exact V₀.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact V₀.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact V₀.smul_mem c hx
  let W₀ : ρ.Subcomodule :=
    { toSubmodule := V₀
      coact_mem := subcomodule_of_invariant_kPoints ρ V₀ hV₀_inv }
  have hv₀_mem : v₀ ∈ W₀.toSubmodule :=
    Submodule.subset_span ⟨1, by dsimp only; rw [map_one]; rfl⟩
  let m : ℕ := Module.finrank k W₀.toSubmodule
  let bW₀ : Module.Basis (Fin m) k W₀.toSubmodule := Module.finBasis k W₀.toSubmodule
  -- Character `χ : H_pts →* kˣ` on the line `k · v₀`!
  have hχ_exists : ∀ h : H_pts, ∃ c : kˣ, ρ.toAutHom h.1 v₀ = (c : k) • v₀ := by
    intro h
    obtain ⟨c, hc⟩ := (hk h.1).mp h.2
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc
      exact hv₀_ne ((ρ.toAutHom h.1).injective (hc.trans (map_zero _).symm))
    exact ⟨Units.mk0 c hc0, hc⟩
  let χ : H_pts →* kˣ :=
    { toFun := fun h => (hχ_exists h).choose
      map_one' := by
        apply Units.ext
        let c1 : kˣ := (hχ_exists 1).choose
        have h1 : ρ.toAutHom (1 : WithConv (A →ₐ[k] k)) v₀ = (c1 : k) • v₀ := (hχ_exists 1).choose_spec
        rw [map_one] at h1
        change v₀ = (c1 : k) • v₀ at h1
        change (c1 : k) = 1
        by_contra hne
        have h0 : (1 - (c1 : k)) • v₀ = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        exact hv₀_ne ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
      map_mul' := fun h₁ h₂ => by
        apply Units.ext
        let c₁ : kˣ := (hχ_exists h₁).choose
        let c₂ : kˣ := (hχ_exists h₂).choose
        let c₁₂ : kˣ := (hχ_exists (h₁ * h₂)).choose
        have h1 : ρ.toAutHom h₁.1 v₀ = (c₁ : k) • v₀ := (hχ_exists h₁).choose_spec
        have h2 : ρ.toAutHom h₂.1 v₀ = (c₂ : k) • v₀ := (hχ_exists h₂).choose_spec
        have h12 : ρ.toAutHom (h₁.1 * h₂.1) v₀ = (c₁₂ : k) • v₀ := (hχ_exists (h₁ * h₂)).choose_spec
        have hmul : ρ.toAutHom (h₁.1 * h₂.1) v₀ = ((c₁ : k) * (c₂ : k)) • v₀ := by
          rw [map_mul, mul_apply_eq_comp, h2, map_smul, h1, smul_smul, mul_comm]
        have heq : ((c₁₂ : k) - (c₁ : k) * (c₂ : k)) • v₀ = 0 := by
          rw [sub_smul, ← h12, ← hmul, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hv₀_ne) }
  have hχ_spec : ∀ h : H_pts, ρ.toAutHom h.1 v₀ = (χ h : k) • v₀ := fun h => (hχ_exists h).choose_spec
  -- Step 3: Eigenspaces `E_ψ ≤ W₀.toSubmodule` for every character `ψ : H_pts →* kˣ`!
  let ρH : H_pts →* (W₀.toSubmodule ≃ₗ[k] W₀.toSubmodule) :=
    W₀.toComodule.toAutHom.comp H_pts.subtype
  have hW₀_aut : ∀ (g : WithConv (A →ₐ[k] k)) (w : W₀.toSubmodule),
      ((W₀.toComodule.toAutHom g w) : Fin (N + 1) → k) = ρ.toAutHom g w.1 := by
    intro g w
    have hco := W₀.toComodule_coact w
    have hm : W₀.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W₀.toSubmodule).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor W₀.toSubmodule =
        (TensorProduct.rid k (Fin (N + 1) → k)).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor (Fin (N + 1) → k) ∘ₗ
          W₀.toSubmodule.subtype.rTensor A := by
      apply TensorProduct.ext'; intro u a
      simp [TensorProduct.rid_tmul]
    have h1 := LinearMap.congr_fun hm (W₀.toComodule.coact w)
    simp only [LinearMap.comp_apply, hco] at h1
    exact h1
  let E : (H_pts →* kˣ) → Submodule k W₀.toSubmodule := fun ψ =>
    { carrier := { w | ∀ h : H_pts, ρH h w = (ψ h : k) • w }
      add_mem' := fun {u v} hu hv h => by rw [map_add, hu h, hv h, smul_add]
      zero_mem' := fun h => by rw [map_zero, smul_zero]
      smul_mem' := fun c {v} hv h => by rw [map_smul, hv h, smul_comm] }
  -- Conjugation of characters by `g ∈ G(k)`: `conjChar g ψ (h) = ψ(g⁻¹ h g)`!
  have hnorm_inv : ∀ g : WithConv (A →ₐ[k] k), ∀ h : H_pts, g⁻¹ * h.1 * g ∈ H_pts := fun g h => by
    change KillsIdeal k A J (g⁻¹ * h.1 * g)
    simpa [inv_inv] using hnorm g⁻¹ h.1 h.2
  let conjChar (g : WithConv (A →ₐ[k] k)) (ψ : H_pts →* kˣ) : H_pts →* kˣ :=
    { toFun := fun h => ψ ⟨g⁻¹ * h.1 * g, hnorm_inv g h⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : H_pts).1 * g, hnorm_inv g 1⟩ : H_pts) = 1 := by
          ext : 1; change g⁻¹ * 1 * g = 1; group
        rw [h1, map_one]
      map_mul' := fun h₁ h₂ => by
        have h1 : (⟨g⁻¹ * (h₁ * h₂).1 * g, hnorm_inv g (h₁ * h₂)⟩ : H_pts) =
            ⟨g⁻¹ * h₁.1 * g, hnorm_inv g h₁⟩ * ⟨g⁻¹ * h₂.1 * g, hnorm_inv g h₂⟩ := by
          ext : 1; change g⁻¹ * (h₁.1 * h₂.1) * g = (g⁻¹ * h₁.1 * g) * (g⁻¹ * h₂.1 * g); group
        rw [h1, map_mul] }
  have hE_conj : ∀ (g : WithConv (A →ₐ[k] k)) (ψ : H_pts →* kˣ) (w : W₀.toSubmodule),
      w ∈ E ψ → W₀.toComodule.toAutHom g w ∈ E (conjChar g ψ) := by
    intro g ψ w hw h
    apply Subtype.ext
    dsimp only [ρH, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [hW₀_aut, hW₀_aut]
    have hconj : h.1 * g = g * (g⁻¹ * h.1 * g) := by group
    have hact : ρ.toAutHom h.1 (ρ.toAutHom g w.1) =
        ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) w.1) := by
      rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
    rw [hact]
    have hw' := congrArg Subtype.val (hw ⟨g⁻¹ * h.1 * g, hnorm_inv g h⟩)
    dsimp only [ρH, MonoidHom.comp_apply, Subgroup.coe_subtype] at hw'
    rw [hW₀_aut] at hw'
    change ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) w.1) = _
    rw [hw', Submodule.coe_smul_of_tower, map_smul]
    simp [conjChar, hW₀_aut]
  -- `W₀ = ⨆ ψ, E ψ` because every generator `ρ(g) v₀` lies in `E (conjChar g χ)`!
  have hE_span : (⨆ ψ : H_pts →* kˣ, E ψ) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw_mem : w.1 ∈ V₀ := w.2
    -- Induct on `w.1 ∈ V₀ = span { ρ(g) v₀ }`!
    have hgen : ∀ x : Fin (N + 1) → k, (hx : x ∈ V₀) → (⟨x, hx⟩ : W₀.toSubmodule) ∈ ⨆ ψ : H_pts →* kˣ, E ψ := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, rfl⟩
        have hv₀_E : (⟨v₀, hv₀_mem⟩ : W₀.toSubmodule) ∈ E χ := fun h => by
          apply Subtype.ext
          dsimp only [ρH, MonoidHom.comp_apply, Subgroup.coe_subtype]
          rw [hW₀_aut]; exact hχ_spec h
        have hgv₀ : (⟨ρ.toAutHom g v₀, hV₀_inv g v₀ hv₀_mem⟩ : W₀.toSubmodule) =
            W₀.toComodule.toAutHom g ⟨v₀, hv₀_mem⟩ := by
          apply Subtype.ext; exact (hW₀_aut g ⟨v₀, hv₀_mem⟩).symm
        rw [hgv₀]
        exact Submodule.mem_iSup_of_mem (conjChar g χ) (hE_conj g χ ⟨v₀, hv₀_mem⟩ hv₀_E)
      · exact Submodule.zero_mem _
      · intro x y hx hy ihx ihy
        exact Submodule.add_mem _ ihx ihy
      · intro c x hx ihx
        exact Submodule.smul_mem _ c ihx
    exact hgen w.1 hw_mem
  -- Step 4: Inside `endComodule W₀.toComodule bW₀`, let `S₀` be the subspace of matrices preserving every `E ψ`!
  let toMat : Module.End k W₀.toSubmodule ≃ₗ[k] (Fin m × Fin m → k) :=
    (LinearMap.toMatrixAlgEquiv bW₀).toLinearEquiv.trans
      { toFun := fun M p => M p.1 p.2
        invFun := fun f i j => f (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let S₀_sub : Submodule k (Fin m × Fin m → k) :=
    { carrier := { f | ∀ ψ : H_pts →* kˣ, ∀ w ∈ E ψ, toMat.symm f w ∈ E ψ }
      add_mem' := fun {f₁ f₂} h₁ h₂ ψ w hw => by
        rw [map_add, LinearMap.add_apply]; exact (E ψ).add_mem (h₁ ψ w hw) (h₂ ψ w hw)
      zero_mem' := fun ψ w _ => by rw [map_zero, LinearMap.zero_apply]; exact (E ψ).zero_mem
      smul_mem' := fun c {f} hf ψ w hw => by
        rw [map_smul, LinearMap.smul_apply]; exact (E ψ).smul_mem c (hf ψ w hw) }
  -- Prove `endComodule W₀.toComodule bW₀` acts on `toMat T` as `toMat (ρ(g) ∘ T ∘ ρ(g)⁻¹)`!
  have hend_act : ∀ (g : WithConv (A →ₐ[k] k)) (f : Fin m × Fin m → k),
      toMat.symm ((endComodule W₀.toComodule bW₀).toAutHom g f) =
        (W₀.toComodule.toAutHom g).toLinearMap ∘ₗ toMat.symm f ∘ₗ
          (W₀.toComodule.toAutHom g⁻¹).toLinearMap := by
    intro g f
    apply toMat.injective
    rw [toMat.apply_symm_apply]
    ext ⟨i, j⟩
    have h1 := endComodule_toAutHom_apply W₀.toComodule bW₀ g (Matrix.of fun a c => f (a, c)) i j
    change ((endComodule W₀.toComodule bW₀).toAutHom g f) (i, j) = _ at h1
    rw [h1]
    change ((LinearMap.toMatrix bW₀ bW₀ (W₀.toComodule.toAutHom g).toLinearMap) *
        (Matrix.of fun a c => f (a, c)) *
        (LinearMap.toMatrix bW₀ bW₀ (W₀.toComodule.toAutHom g⁻¹).toLinearMap)) i j =
      (LinearMap.toMatrixAlgEquiv bW₀
        ((W₀.toComodule.toAutHom g).toLinearMap * toMat.symm f *
          (W₀.toComodule.toAutHom g⁻¹).toLinearMap)) i j
    rw [map_mul, map_mul]
    have hf_mat : LinearMap.toMatrixAlgEquiv bW₀ (toMat.symm f) = Matrix.of fun a c => f (a, c) := by
      ext a c
      have := congrFun (toMat.apply_symm_apply f) (a, c)
      exact this
    rw [hf_mat]; rfl
  -- `S₀_sub` is `G(k)`-invariant, hence a subcomodule `S₀` of `endComodule W₀.toComodule bW₀`!
  have hS₀_inv : ∀ g : WithConv (A →ₐ[k] k), ∀ f ∈ S₀_sub,
      (endComodule W₀.toComodule bW₀).toAutHom g f ∈ S₀_sub := by
    intro g f hf ψ w hw
    rw [hend_act g f]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hw1 : W₀.toComodule.toAutHom g⁻¹ w ∈ E (conjChar g⁻¹ ψ) := hE_conj g⁻¹ ψ w hw
    have hw2 : toMat.symm f (W₀.toComodule.toAutHom g⁻¹ w) ∈ E (conjChar g⁻¹ ψ) :=
      hf (conjChar g⁻¹ ψ) _ hw1
    have hw3 := hE_conj g (conjChar g⁻¹ ψ) _ hw2
    have hchar_eq : conjChar g (conjChar g⁻¹ ψ) = ψ := by
      ext h : 1
      change ψ ⟨(g⁻¹)⁻¹ * (g⁻¹ * h.1 * g) * g⁻¹, _⟩ = ψ h
      congr 1; ext : 1; simp [mul_assoc]
    rwa [hchar_eq] at hw3
  let S₀ : (endComodule W₀.toComodule bW₀).Subcomodule :=
    { toSubmodule := S₀_sub
      coact_mem := subcomodule_of_invariant_kPoints (endComodule W₀.toComodule bW₀) S₀_sub hS₀_inv }
  -- Step 5: Show `S₀.toComodule.toAutHom g = 1 ↔ KillsIdeal k A J g`!
  have hker_S₀ : ∀ g : WithConv (A →ₐ[k] k), S₀.toComodule.toAutHom g = 1 ↔ KillsIdeal k A J g := by
    intro g
    have hS₀_aut : ∀ f : S₀.toSubmodule,
        ((S₀.toComodule.toAutHom g f) : Fin m × Fin m → k) =
          (endComodule W₀.toComodule bW₀).toAutHom g f.1 := by
      intro f
      have hco := S₀.toComodule_coact f
      have hm : S₀.toSubmodule.subtype ∘ₗ (TensorProduct.rid k S₀.toSubmodule).toLinearMap ∘ₗ
            g.ofConv.toLinearMap.lTensor S₀.toSubmodule =
          (TensorProduct.rid k (Fin m × Fin m → k)).toLinearMap ∘ₗ
            g.ofConv.toLinearMap.lTensor (Fin m × Fin m → k) ∘ₗ
            S₀.toSubmodule.subtype.rTensor A := by
        apply TensorProduct.ext'; intro u a
        simp [TensorProduct.rid_tmul]
      have h1 := LinearMap.congr_fun hm (S₀.toComodule.coact f)
      simp only [LinearMap.comp_apply, hco] at h1
      exact h1
    constructor
    · intro htriv
      -- Build the rank-1 operator `T(w) = φ(P_χ(w)) • v₀` in `S₀`!
      -- First decompose `W₀ = E χ ⊕ (⨆ ψ ≠ χ, E ψ)`!
      let E_rest : Submodule k W₀.toSubmodule := ⨆ (ψ : H_pts →* kˣ) (_ : ψ ≠ χ), E ψ
      have hcompl : IsCompl (E χ) E_rest := by
        rw [isCompl_iff]
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff, eq_bot_iff]
          intro w ⟨hw1, hw2⟩
          -- Write `w ∈ E_rest` as a finite sum `∑ ψ ∈ s, u ψ` with `ψ ≠ χ` and `u ψ ∈ E ψ`!
          have hmem_span : ∀ x ∈ E_rest, ∃ (s : Finset (H_pts →* kˣ)) (u : (H_pts →* kˣ) → W₀.toSubmodule),
              (∀ ψ ∈ s, ψ ≠ χ ∧ u ψ ∈ E ψ) ∧ x = ∑ ψ ∈ s, u ψ := by
            intro x hx
            have hle : E_rest ≤ Submodule.span k (⋃ (ψ : H_pts →* kˣ) (_ : ψ ≠ χ), (E ψ : Set W₀.toSubmodule)) := by
              refine iSup₂_le fun ψ hψ => ?_
              intro y hy
              exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨ψ, hψ, hy⟩)
            refine Submodule.span_induction ?_ ?_ ?_ ?_ (hle hx)
            · intro y hy
              obtain ⟨ψ, hψ, hyE⟩ := Set.mem_iUnion₂.mp hy
              exact ⟨{ψ}, fun _ => y, fun ψ' hψ' => by
                rw [Finset.mem_singleton.mp hψ']; exact ⟨hψ, hyE⟩, by simp⟩
            · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
            · rintro x₁ x₂ _ _ ⟨s₁, u₁, hu₁, rfl⟩ ⟨s₂, u₂, hu₂, rfl⟩
              refine ⟨s₁ ∪ s₂, fun ψ => (if ψ ∈ s₁ then u₁ ψ else 0) + (if ψ ∈ s₂ then u₂ ψ else 0),
                fun ψ hψ => ?_, ?_⟩
              · rcases Finset.mem_union.mp hψ with h1 | h2
                · refine ⟨(hu₁ ψ h1).1, (E ψ).add_mem (by simp [h1, (hu₁ ψ h1).2]) ?_⟩
                  by_cases h2' : ψ ∈ s₂
                  · simp [h2', (hu₂ ψ h2').2]
                  · simp [h2']
                · refine ⟨(hu₂ ψ h2).1, (E ψ).add_mem ?_ (by simp [h2, (hu₂ ψ h2).2])⟩
                  by_cases h1' : ψ ∈ s₁
                  · simp [h1', (hu₁ ψ h1').2]
                  · simp [h1']
              · rw [Finset.sum_add_distrib]
                congr 1
                · rw [← Finset.sum_subset Finset.subset_union_left]
                  · refine Finset.sum_congr rfl fun ψ hψ => by simp [hψ]
                  · intro ψ _ hnot; simp [hnot]
                · rw [← Finset.sum_subset Finset.subset_union_right]
                  · refine Finset.sum_congr rfl fun ψ hψ => by simp [hψ]
                  · intro ψ _ hnot; simp [hnot]
            · rintro c x₁ _ ⟨s₁, u₁, hu₁, rfl⟩
              exact ⟨s₁, fun ψ => c • u₁ ψ, fun ψ hψ => ⟨(hu₁ ψ hψ).1, (E ψ).smul_mem c (hu₁ ψ hψ).2⟩,
                by rw [Finset.smul_sum]⟩
          obtain ⟨s, u, hu, hweq⟩ := hmem_span w hw2
          have hχ_not : χ ∉ s := fun h => (hu χ h).1 rfl
          let s' := insert χ s
          let u' : (H_pts →* kˣ) → W₀.toSubmodule := fun ψ => if ψ = χ then -w else u ψ
          have hsum0 : ∑ ψ ∈ s', u' ψ = 0 := by
            rw [Finset.sum_insert hχ_not]
            simp only [u', ↓reduceIte]
            have hrest : ∑ ψ ∈ s, (if ψ = χ then -w else u ψ) = w := by
              rw [hweq]; refine Finset.sum_congr rfl fun ψ hψ => by simp [(hu ψ hψ).1]
            rw [hrest, neg_add_cancel]
          have h0 := charEigenspace_sum_eq_zero ρH s' u' (fun ψ hψ => by
            rcases Finset.mem_insert.mp hψ with rfl | hmem
            · simp only [u', ↓reduceIte]; exact (E χ).neg_mem hw1
            · simp only [u', (hu ψ hmem).1, ↓reduceIte]; exact (hu ψ hmem).2) hsum0 χ
            (Finset.mem_insert_self χ s)
          simp only [u', ↓reduceIte, neg_eq_zero] at h0
          exact h0
        · rw [codisjoint_iff, eq_top_iff, ← hE_span]
          refine iSup_le fun ψ => ?_
          by_cases hψ : ψ = χ
          · subst hψ; exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun ψ (_ : ψ ≠ χ) => E ψ) ψ hψ) le_sup_right
      let eCompl : (E χ × E_rest) ≃ₗ[k] W₀.toSubmodule := Submodule.prodEquivOfIsCompl (E χ) E_rest hcompl
      let Pχ : W₀.toSubmodule →ₗ[k] E χ := LinearMap.fst k (E χ) E_rest ∘ₗ eCompl.symm.toLinearMap
      let v₀W : W₀.toSubmodule := ⟨v₀, hv₀_mem⟩
      have hv₀E : v₀W ∈ E χ := fun h => by
        apply Subtype.ext
        dsimp only [ρH, MonoidHom.comp_apply, Subgroup.coe_subtype]
        rw [hW₀_aut]; exact hχ_spec h
      have hv₀E_ne : (⟨v₀W, hv₀E⟩ : E χ) ≠ 0 := fun h => hv₀_ne (congrArg (fun x : E χ => x.1.1) h)
      -- Pick a linear functional `φ : E χ →ₗ[k] k` with `φ ⟨v₀W, hv₀E⟩ = 1`!
      let bE := Module.Basis.ofVectorSpace k (E χ)
      have hrepr_ne : bE.repr ⟨v₀W, hv₀E⟩ ≠ 0 := fun h =>
        hv₀E_ne (bE.repr.injective (h.trans (map_zero _).symm))
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, bE.repr ⟨v₀W, hv₀E⟩ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
      let φ : E χ →ₗ[k] k := (bE.repr ⟨v₀W, hv₀E⟩ j₀)⁻¹ • bE.coord j₀
      have hφ_v₀ : φ ⟨v₀W, hv₀E⟩ = 1 := by
        simp [φ, Module.Basis.coord_apply, inv_mul_cancel₀ hj₀]
      -- Define `T : W₀ →ₗ[k] W₀` by `T w = φ (Pχ w) • v₀W`!
      let T : Module.End k W₀.toSubmodule :=
        (LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) v₀W).comp (φ.comp Pχ)
      have hT_apply : ∀ w : W₀.toSubmodule, T w = φ (Pχ w) • v₀W := fun _ => rfl
      have hT_mem : toMat T ∈ S₀_sub := by
        intro ψ w hw
        rw [toMat.symm_apply_apply, hT_apply]
        by_cases hψ : ψ = χ
        · subst hψ; exact (E χ).smul_mem _ hv₀E
        · have hP0 : Pχ w = 0 := by
            have hwR : w ∈ E_rest := Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hψ hw)
            have he : eCompl ((0 : E χ), ⟨w, hwR⟩) = w := by simp [eCompl]
            rw [← he]; simp [Pχ]
          rw [hP0, map_zero, zero_smul]; exact (E ψ).zero_mem
      -- Since `S₀.toComodule.toAutHom g = 1`, `g` fixes `toMat T`, so `ρ(g) ∘ T = T ∘ ρ(g)`!
      have hfix : (endComodule W₀.toComodule bW₀).toAutHom g (toMat T) = toMat T := by
        have h1 := congrArg (fun E => (E ⟨toMat T, hT_mem⟩).1) htriv
        rw [hS₀_aut] at h1
        exact h1
      have hconj_T : (W₀.toComodule.toAutHom g).toLinearMap ∘ₗ T ∘ₗ
          (W₀.toComodule.toAutHom g⁻¹).toLinearMap = T := by
        have h1 := congrArg toMat.symm hfix
        rw [hend_act g (toMat T), toMat.symm_apply_apply] at h1
        exact h1
      have hTv₀ : T v₀W = v₀W := by
        rw [hT_apply]
        have hPv₀ : Pχ v₀W = ⟨v₀W, hv₀E⟩ := by
          have he : eCompl (⟨v₀W, hv₀E⟩, (0 : E_rest)) = v₀W := by simp [eCompl]
          conv_lhs => rw [← he]
          simp [Pχ]
        rw [hPv₀, hφ_v₀, one_smul]
      have heval := LinearMap.congr_fun hconj_T (W₀.toComodule.toAutHom g v₀W)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at heval
      have hcancel : W₀.toComodule.toAutHom g⁻¹ (W₀.toComodule.toAutHom g v₀W) = v₀W := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hcancel, hTv₀, hT_apply] at heval
      rw [hk g]
      refine ⟨φ (Pχ (W₀.toComodule.toAutHom g v₀W)), ?_⟩
      have := congrArg Subtype.val heval
      rw [hW₀_aut] at this
      exact this
    · intro hkill
      apply LinearEquiv.ext
      rintro ⟨f, hf⟩
      apply Subtype.ext
      rw [hS₀_aut]
      apply toMat.symm.injective
      rw [hend_act g f]
      -- Show `ρ(g) ∘ T ∘ ρ(g)⁻¹ = T` on every `E ψ`, hence on `W₀ = ⨆ ψ, E ψ`!
      have hle : (⊤ : Submodule k W₀.toSubmodule) ≤
          LinearMap.ker ((W₀.toComodule.toAutHom g).toLinearMap ∘ₗ toMat.symm f ∘ₗ
            (W₀.toComodule.toAutHom g⁻¹).toLinearMap - toMat.symm f) := by
        rw [← hE_span]
        refine iSup_le fun ψ => ?_
        intro w hw
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
        let hg : H_pts := ⟨g, hkill⟩
        have hginv : W₀.toComodule.toAutHom g⁻¹ w = ((χ : H_pts →* kˣ) 1 : k) • W₀.toComodule.toAutHom g⁻¹ w := by
          simp
        have hw1 : W₀.toComodule.toAutHom g⁻¹ w = (ψ hg⁻¹ : k) • w := hw hg⁻¹
        rw [hw1, map_smul, map_smul]
        have hTw : toMat.symm f w ∈ E ψ := hf ψ w hw
        have hw2 : W₀.toComodule.toAutHom g (toMat.symm f w) = (ψ hg : k) • toMat.symm f w := hTw hg
        rw [hw2, smul_smul, map_inv]
        change ((ψ hg)⁻¹.1 * (ψ hg).1) • toMat.symm f w = toMat.symm f w
        rw [Units.inv_mul, one_smul]
      apply LinearMap.ext; intro w
      have h0 := hle (Submodule.mem_top : w ∈ ⊤)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h0
      exact h0
  -- Step 6: Build `Φ : GLHopf k (Fin r) →ₐc[k] A` from `S₀`, let `B = GLHopf / ker Φ` and `incl : B ↪ A`!
  let r : ℕ := Module.finrank k S₀.toSubmodule
  let bS₀ : Module.Basis (Fin r) k S₀.toSubmodule := Module.finBasis k S₀.toSubmodule
  let Φ : GLHopf k (Fin r) →ₐc[k] A := S₀.toComodule.glBialgHom bS₀
  let KΦ : Ideal (GLHopf k (Fin r)) := RingHom.ker Φ.toAlgHom.toRingHom
  have : KΦ.IsHopfIdeal k := isHopfIdeal_ker_bialgHom Φ
  let B := GLHopf k (Fin r) ⧸ KΦ
  let ιAlg : B →ₐ[k] A := Ideal.Quotient.liftₐ KΦ Φ.toAlgHom (fun _ h => h)
  have hι_inj : Function.Injective ιAlg := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change Φ (u - v) = 0; rw [map_sub, sub_eq_zero]; exact hxy
  have hred_B : _root_.IsReduced B := by
    refine ⟨fun x hx => ?_⟩
    apply hι_inj; rw [map_zero]
    exact (hx.map ιAlg).eq_zero
  let incl : B →ₐc[k] A :=
    { __ := ιAlg
      map_smul' := fun c x => map_smul ιAlg c x
      counit_comp := by
        apply LinearMap.ext; intro x
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Φ u) = Coalgebra.counit (R := k) (Ideal.Quotient.mk KΦ u)
        rw [Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun Φ.counit_comp u
      map_comp_comul := by
        apply LinearMap.ext; intro x
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        change TensorProduct.map ιAlg.toLinearMap ιAlg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk KΦ u)) =
          Coalgebra.comul (R := k) (Φ u)
        rw [Bialgebra.Quotient.comul_mk]
        have hm : TensorProduct.map ιAlg.toLinearMap ιAlg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k KΦ).toLinearMap (Ideal.Quotient.mkₐ k KΦ).toLinearMap =
            TensorProduct.map Φ.toLinearMap Φ.toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        rw [← LinearMap.comp_apply, hm]
        exact LinearMap.congr_fun Φ.map_comp_comul u }
  -- Step 7: Exact kernel on `k`-points: `g ∘ incl = 1 ↔ S₀.toComodule.toAutHom g = 1 ↔ KillsIdeal k A J g`!
  have hker_ι : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ KillsIdeal k A J g := by
    intro g
    rw [← hker_S₀ g]
    have hmat_S₀ : ∀ i j : Fin r,
        g.ofConv (Φ (glX k (Fin r) i j)) =
          LinearMap.toMatrix bS₀ bS₀ (S₀.toComodule.toAutHom g).toLinearMap i j := fun i j => by
      rw [S₀.toComodule.glBialgHom_glX]
      exact comodule_toMatrix_toAutHom S₀.toComodule bS₀ g i j
    constructor
    · intro h1
      apply LinearEquiv.toLinearMap_injective
      apply (LinearMap.toMatrixAlgEquiv bS₀).injective
      ext i j
      change LinearMap.toMatrix bS₀ bS₀ (S₀.toComodule.toAutHom g).toLinearMap i j =
        LinearMap.toMatrix bS₀ bS₀ (LinearMap.id : Module.End k S₀.toSubmodule) i j
      rw [LinearMap.toMatrix_id, ← hmat_S₀ i j]
      have hev := AlgHom.congr_fun (congrArg WithConv.ofConv h1) (Ideal.Quotient.mk KΦ (glX k (Fin r) i j))
      change g.ofConv (Φ (glX k (Fin r) i j)) =
        Coalgebra.counit (R := k) (Ideal.Quotient.mk KΦ (glX k (Fin r) i j)) at hev
      rw [hev, Bialgebra.Quotient.counit_mk]
      change glCounit k (Fin r) (glX k (Fin r) i j) = _
      rw [glCounit_glX, Matrix.one_apply]
    · intro h1
      apply WithConv.ofConv_injective
      apply Ideal.Quotient.algHom_ext k
      apply glHopf_algHom_ext k (Fin r)
      intro i j
      change g.ofConv (Φ (glX k (Fin r) i j)) =
        Coalgebra.counit (R := k) (Ideal.Quotient.mk KΦ (glX k (Fin r) i j))
      rw [hmat_S₀ i j, h1, Bialgebra.Quotient.counit_mk]
      change (LinearMap.toMatrix bS₀ bS₀ (LinearMap.id : Module.End k S₀.toSubmodule)) i j =
        glCounit k (Fin r) (glX k (Fin r) i j)
      rw [LinearMap.toMatrix_id, glCounit_glX, Matrix.one_apply]
  -- Step 8: Surjectivity on `k`-points via `image_pointsSubgroup_eq_imageClosure` (`Dimension.lean`)!
  have hsurj_k : ∀ y : WithConv (B →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y := by
    intro y
    let φ : ((Spec ↧A).asOver (Spec ↧k)) ⟶ ((Spec ↧B).asOver (Spec ↧k)) := ofBialgHom incl
    have hcomorph : comorph φ = incl := by
      have hspec : Spec.map (CommRingCat.ofHom (comorph φ).toAlgHom.toRingHom) =
          Spec.map (CommRingCat.ofHom incl.toAlgHom.toRingHom) := specMap_comorph φ
      have hring := Spec.map_injective hspec
      apply BialgHom.coe_toAlgHom_injective; apply AlgHom.ext; intro b
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hring) b
    have himg := image_pointsSubgroup_eq_imageClosure (k := k) (A := A) (B := B) φ
    have hy_mem : affinePointsEquiv y ∈
        (ClosedSubgroupScheme.imageClosure (k := k) (A := A) (B := B) φ).pointsSubgroup (baseSpec k) := by
      rw [ClosedSubgroupScheme.imageClosure,
        ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro b hb
      have hb0 : b = 0 := hι_inj (by rw [map_zero]; change incl b = 0; rw [← hcomorph]; exact hb)
      rw [hb0, map_zero]
    rw [← himg] at hy_mem
    obtain ⟨x, hx⟩ := hy_mem
    let g := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
    have hg_eq : x = affinePointsEquiv g := by simp [g]
    refine ⟨g, ?_⟩
    apply affinePointsEquiv.injective
    rw [← hx, hg_eq]
    ext1
    change Spec.map (CommRingCat.ofHom (g.ofConv.comp incl.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ Spec.map (CommRingCat.ofHom incl.toAlgHom.toRingHom)
    rw [← Spec.map_comp]; rfl
  -- Step 9: Dimension formula when `A ⧸ J` is reduced!
  have hdim : ∀ [_root_.IsReduced (A ⧸ J)], algDim (A ⧸ J) + algDim B = algDim A := by
    intro hredJ
    have hformula := algDim_eq_algDim_ker_add_algDim_image (k := k) incl
    -- Notice `ker incl = ⊥`, so `B ⧸ ker incl ≃+* B`!
    let K : Ideal A := Ideal.map incl.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
    let Jι : Ideal B := RingHom.ker incl.toAlgHom.toRingHom
    have hJι_bot : Jι = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hι_inj
    have hdimB : algDim (B ⧸ Jι) = algDim B :=
      algDim_eq_of_ringEquiv ((Ideal.quotientEquivAlgOfEq k hJι_bot).toRingEquiv.trans
        (RingEquiv.quotientBot B))
    -- Show `K.radical = J` via Nullstellensatz (`J` is radical since `A ⧸ J` is reduced, and `K`, `J`
    -- have the exact same `k`-points)!
    have hK_rad : K.radical = J := by
      have hJ_rad : J.radical = J := by
        ext a
        rw [Ideal.mem_radical_iff]
        constructor
        · rintro ⟨n, hn⟩
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]⟩
        · intro ha; exact ⟨1, by simpa using ha⟩
      -- Show `K ≤ J` and `J ≤ K.radical`!
      have hK_le_J : K ≤ J := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        change incl b ∈ J
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J) (a := _) ?_).eq_zero
        intro gQ
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (gQ.comp (Ideal.Quotient.mkₐ k J))
        have hgJ : KillsIdeal k A J g := fun a ha => by
          change gQ (Ideal.Quotient.mk J a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        have hg1 := (hker_ι g).mpr hgJ
        have hev := AlgHom.congr_fun (congrArg WithConv.ofConv hg1) b
        change gQ (Ideal.Quotient.mk J (incl b)) = Coalgebra.counit (R := k) b at hev
        exact hev.trans hb
      have hJ_le_Krad : J ≤ K.radical := by
        intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk K a) := by
          apply isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ K)
          intro gQ
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (gQ.comp (Ideal.Quotient.mkₐ k K))
          have hg1 : WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
            let b0 : B := b - algebraMap k B (Coalgebra.counit (R := k) b)
            have hb0 : b0 ∈ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
              change (Bialgebra.counitAlgHom k B) (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0
              rw [map_sub, AlgHom.commutes]
              simp [Bialgebra.counitAlgHom_apply]
            have hKmem : incl b0 ∈ K := Ideal.mem_map_of_mem _ hb0
            have h0 : g.ofConv (incl b0) = 0 := by
              change gQ (Ideal.Quotient.mk K (incl b0)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hKmem, map_zero]
            have hsub : g.ofConv (incl b) - Coalgebra.counit (R := k) b = 0 := by
              have h1 : incl b0 = incl b - algebraMap k A (Coalgebra.counit (R := k) b) := by
                simp only [b0, map_sub]
                congr 1
                exact AlgHom.commutes incl.toAlgHom _
              rw [h1, map_sub, AlgHom.commutes g.ofConv] at h0
              exact h0
            exact sub_eq_zero.mp hsub
          exact (hker_ι g).mp hg1 a ha
        obtain ⟨n, hn⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        exact ⟨n, hn⟩
      exact le_antisymm (by rw [← hJ_rad]; exact Ideal.radical_mono hK_le_J) hJ_le_Krad
    have hdimK : algDim (A ⧸ K) = algDim (A ⧸ J) := by
      rw [← hK_rad]
      exact (algDim_quotient_radical K).symm
    rw [← hdimK, ← hdimB]
    exact hformula
  exact ⟨B, inferInstance, inferInstance, inferInstance, hred_B, incl, hι_inj, hsurj_k, hker_ι, hdim⟩

/-- Any quotient of a unipotent group is unipotent! -/
theorem isUnipotent_quotient_of_isUnipotent {A B : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
    (incl : B →ₐc[k] A)
    (hsurj : ∀ y : WithConv (B →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y)
    (hU : IsUnipotent k ((Spec ↧A).asOver (Spec ↧k))) :
    IsUnipotent k ((Spec ↧B).asOver (Spec ↧k)) := by
  rw [isUnipotent_iff_forall_isUnipotentPoint] at hU ⊢
  intro y
  obtain ⟨g, rfl⟩ := hsurj y
  have hmap := (jordan_map_bialgHom incl g).2
  have hg : jordanUnipotent g = g := (hU g).symm
  rw [hg] at hmap
  exact hmap.symm

/-- An extension of a unipotent group by a unipotent group is unipotent! -/
theorem isUnipotent_of_quotient_and_ker_unipotent {A B : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
    (J : Ideal A) [J.IsHopfIdeal k] [_root_.IsReduced (A ⧸ J)]
    (incl : B →ₐc[k] A)
    (hker : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ KillsIdeal k A J g)
    (hU_ker : IsUnipotent k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (hU_quot : IsUnipotent k ((Spec ↧B).asOver (Spec ↧k))) :
    IsUnipotent k ((Spec ↧A).asOver (Spec ↧k)) := by
  rw [isUnipotent_iff_forall_isUnipotentPoint] at hU_ker hU_quot ⊢
  intro g
  -- Show `g_s = 1`, hence `g = g_u` is unipotent!
  have hgs_ker : KillsIdeal k A J (jordanSemisimple g) := by
    rw [← hker]
    have hmap := (jordan_map_bialgHom incl g).1
    have hq_unip : IsUnipotentPoint (WithConv.toConv (g.ofConv.comp incl.toAlgHom)) := hU_quot _
    have hqs1 : jordanSemisimple (WithConv.toConv (g.ofConv.comp incl.toAlgHom)) = 1 :=
      (jordan_unique isSemisimplePoint_one hq_unip (Commute.one_left _) (one_mul _).symm).1.symm
    rw [hqs1] at hmap
    exact hmap.symm
  -- Lift `g_s` to `A ⧸ J`: it is BOTH semisimple AND unipotent, hence `1`!
  let gsQ : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ J (jordanSemisimple g).ofConv hgs_ker)
  have hgsQ_unip : IsUnipotentPoint gsQ := hU_ker gsQ
  have hgsQ_ss : IsSemisimplePoint gsQ := by
    have hmap := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) J) gsQ).1
    have hlift : WithConv.toConv (gsQ.ofConv.comp (Bialgebra.Quotient.mkBialgHom (R := k) J).toAlgHom) =
        jordanSemisimple g := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rw [hlift] at hmap
    have hss := (isSemisimplePoint_jordanSemisimple g).symm
    rw [hss, ← hlift] at hmap
    apply WithConv.ofConv_injective; apply Ideal.Quotient.algHom_ext k
    apply AlgHom.ext; intro a
    exact AlgHom.congr_fun (congrArg WithConv.ofConv hmap) a
  have hgsQ_1 : gsQ = 1 := by
    have h1 := (jordan_unique hgsQ_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm).1
    have h2 := (jordan_unique isSemisimplePoint_one hgsQ_unip (Commute.one_left _) (one_mul _).symm).1
    exact h1.trans h2.symm
  have hgs_1 : jordanSemisimple g = 1 := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hgsQ_1) (Ideal.Quotient.mk J a)
    change (jordanSemisimple g).ofConv a = Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) at h1
    rw [Bialgebra.Quotient.counit_mk] at h1
    exact h1
  have hg_eq : g = jordanUnipotent g := by
    have := jordan_mul g
    rw [hgs_1, one_mul] at this
    exact this
  rw [hg_eq]
  exact isUnipotentPoint_jordanUnipotent g

/-- **Quotient by the Unipotent Radical is Connected Reductive**:
for any connected smooth affine algebraic group `G = Spec A` (`IsDomain A`, `FiniteType k A`)
over `k = k̄`, the affine quotient `G / R_u(G) = Spec B` exists, is connected reductive, has
`G(k) → (G / R_u(G))(k)` surjective with kernel `R_u(G)(k)`, and satisfies
`algDim (A ⧸ unipotentRadicalIdeal k A) + algDim B = algDim A`! -/
theorem isReductive_quotient_unipotentRadical {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (incl : B →ₐc[k] A),
      Function.Injective incl ∧
      (∀ y : WithConv (B →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y) ∧
      (∀ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔
          KillsIdeal k A (unipotentRadicalIdeal k A) g) ∧
      algDim (A ⧸ unipotentRadicalIdeal k A) + algDim B = algDim A ∧
      IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := by
  let J := unipotentRadicalIdeal k A
  have hnorm_J : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A J (g * h * g⁻¹) := by
    intro g h hh
    have hRu_norm := ((unipotentRadical_spec (k := k) (A := A)).2.1).normal_points (baseSpec k)
    have hh_mem : affinePointsEquiv h ∈ (unipotentRadical k A).pointsSubgroup (baseSpec k) := by
      rw [unipotentRadical, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv h)).ofConv) a = 0
      rw [MulEquiv.symm_apply_apply]
      exact hh a ha
    have hconj_mem : affinePointsEquiv (g * h * g⁻¹) ∈
        (unipotentRadical k A).pointsSubgroup (baseSpec k) := by
      have heq : affinePointsEquiv (g * h * g⁻¹) =
          affinePointsEquiv g * affinePointsEquiv h * (affinePointsEquiv g)⁻¹ := by
        simp
      rw [heq]
      exact hRu_norm.conj_mem _ hh_mem (affinePointsEquiv g)
    intro a ha
    have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff J _).mp hconj_mem a ha
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (g * h * g⁻¹))).ofConv) a = 0 at h1
    rwa [MulEquiv.symm_apply_apply] at h1
  obtain ⟨B, _, _, _, _, incl, hι_inj, hsurj, hker, hdim⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) J hnorm_J
  have hdom_B : IsDomain B := by
    have hinj : Function.Injective incl.toAlgHom.toRingHom := hι_inj
    exact Function.Injective.isDomain incl.toAlgHom.toRingHom hinj
  have hdom_J : IsDomain (A ⧸ J) := (unipotentRadical_spec (k := k) (A := A)).1
  have hred_J : _root_.IsReduced (A ⧸ J) := inferInstance
  -- Prove `Spec B` is reductive: let `U` be any smooth connected unipotent normal subgroup of `Spec B`!
  have hreductive : IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := by
    rw [isReductive_iff_unipotentRadical_trivial (k := k) (A := B)]
    -- Show `unipotentRadicalIdeal k B = ker ε_B`, i.e., every `y ∈ R_u(B)(k)` equals `1`!
    let JB := unipotentRadicalIdeal k B
    have hdom_JB : IsDomain (B ⧸ JB) := (unipotentRadical_spec (k := k) (A := B)).1
    have hJB_triv : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B JB y → y = 1 := by
      -- Pull back `R_u(B)` along `incl` to a normal subgroup `Γ ≤ G(k)`, take its Zariski closure `K_pre`!
      let Γ : Subgroup (WithConv (A →ₐ[k] k)) :=
        { carrier := { g | KillsIdeal k B JB (WithConv.toConv (g.ofConv.comp incl.toAlgHom)) }
          one_mem' := fun b hb => by
            have hc := LinearMap.congr_fun incl.counit_comp b
            change Coalgebra.counit (R := k) (incl b) = Coalgebra.counit (R := k) b at hc
            change Coalgebra.counit (R := k) (incl b) = 0
            rw [hc]
            exact Submodule.IsCoideal.counit_eq_zero (I := JB.restrictScalars k) hb
          mul_mem' := fun {g₁ g₂} h₁ h₂ b hb => by
            have hcomp : WithConv.toConv ((g₁ * g₂).ofConv.comp incl.toAlgHom) =
                WithConv.toConv (g₁.ofConv.comp incl.toAlgHom) * WithConv.toConv (g₂.ofConv.comp incl.toAlgHom) := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
              rw [AlgHom.convMul_def, AlgHom.convMul_def]
              have hcom : TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) x) =
                  Coalgebra.comul (R := k) (incl x) := LinearMap.congr_fun incl.map_comp_comul x
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
                (Coalgebra.comul (R := k) (incl x))) = _
              rw [← hcom]
              have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).toLinearMap ∘ₗ
                    TensorProduct.map incl.toLinearMap incl.toLinearMap =
                  (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom) (g₂.ofConv.comp incl.toAlgHom)).toLinearMap := by
                apply TensorProduct.ext'; intro u v; rfl
              exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) x)
            rw [hcomp, AlgHom.convMul_def]
            let f₁ := Ideal.Quotient.liftₐ JB (g₁.ofConv.comp incl.toAlgHom) h₁
            let f₂ := Ideal.Quotient.liftₐ JB (g₂.ofConv.comp incl.toAlgHom) h₂
            have hm : (Algebra.TensorProduct.lmul' k).comp
                  (Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom) (g₂.ofConv.comp incl.toAlgHom)) =
                ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map f₁ f₂)).comp
                  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k JB) (Ideal.Quotient.mkₐ k JB)) := by
              apply Algebra.TensorProduct.ext'; intro u v; rfl
            change ((Algebra.TensorProduct.lmul' k).comp
              (Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom) (g₂.ofConv.comp incl.toAlgHom)))
              (Coalgebra.comul (R := k) b) = 0
            rw [hm, AlgHom.comp_apply]
            have hmk : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k JB) (Ideal.Quotient.mkₐ k JB))
                (Coalgebra.comul (R := k) b) = Coalgebra.comul (R := k) (Ideal.Quotient.mk JB b) :=
              (Bialgebra.Quotient.comul_mk JB b).symm
            rw [hmk, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero, map_zero]
          inv_mem' := fun {g} hg b hb => by
            have hinv : WithConv.toConv (g⁻¹.ofConv.comp incl.toAlgHom) =
                (WithConv.toConv (g.ofConv.comp incl.toAlgHom))⁻¹ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
              change g.ofConv (HopfAlgebra.antipode k (incl x)) = g.ofConv (incl (HopfAlgebra.antipode k x))
              exact congrArg g.ofConv (bialgHom_map_antipode incl x).symm
            rw [hinv]
            exact hg _ (Ideal.IsHopfIdeal.antipode_mem (R := k) hb) }
      -- Every element `g ∈ Γ` is unipotent (because `g_s` maps to `(incl* g)_s = 1`, so `g_s ∈ R_u(G)` is
      -- both semisimple and unipotent, hence `g_s = 1`)!
      have hΓ_unip : ∀ g ∈ Γ, IsUnipotentPoint g := by
        intro g hg
        let y := WithConv.toConv (g.ofConv.comp incl.toAlgHom)
        have hy_unip : IsUnipotentPoint y := by
          have hRuB_unip : IsUnipotent k ((Spec ↧(B ⧸ JB)).asOver (Spec ↧k)) :=
            (unipotentRadical_spec (k := k) (A := B)).2.2.1
          rw [isUnipotent_iff_forall_isUnipotentPoint] at hRuB_unip
          let yQ : WithConv ((B ⧸ JB) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ JB y.ofConv hg)
          have hmap := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) JB) yQ).2
          have hlift : WithConv.toConv (yQ.ofConv.comp (Bialgebra.Quotient.mkBialgHom (R := k) JB).toAlgHom) = y := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro b; rfl
          rw [hlift, (hRuB_unip yQ).symm, hlift] at hmap
          exact hmap.symm
        have hgs_ker : KillsIdeal k A J (jordanSemisimple g) := by
          rw [← hker]
          have hmap := (jordan_map_bialgHom incl g).1
          have hys1 : jordanSemisimple y = 1 :=
            (jordan_unique isSemisimplePoint_one hy_unip (Commute.one_left _) (one_mul _).symm).1.symm
          rw [hys1] at hmap
          exact hmap.symm
        -- `g_s ∈ R_u(G)` is both semisimple and unipotent, hence `1`!
        have hRuA_unip : IsUnipotent k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
          (unipotentRadical_spec (k := k) (A := A)).2.2.1
        rw [isUnipotent_iff_forall_isUnipotentPoint] at hRuA_unip
        let gsQ : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ J (jordanSemisimple g).ofConv hgs_ker)
        have hgs_unip : IsUnipotentPoint (jordanSemisimple g) := by
          have hmap := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) J) gsQ).2
          have hlift : WithConv.toConv (gsQ.ofConv.comp (Bialgebra.Quotient.mkBialgHom (R := k) J).toAlgHom) =
              jordanSemisimple g := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          rw [hlift, (hRuA_unip gsQ).symm, hlift] at hmap
          exact hmap.symm
        have hgs_1 : jordanSemisimple g = 1 := by
          have h1 := (jordan_unique (isSemisimplePoint_jordanSemisimple g) isUnipotentPoint_one
            (Commute.one_right _) (mul_one _).symm).1
          have h2 := (jordan_unique isSemisimplePoint_one hgs_unip
            (Commute.one_left _) (one_mul _).symm).1
          exact h1.trans h2.symm
        have hge : g = jordanUnipotent g := by
          have := jordan_mul g; rw [hgs_1, one_mul] at this; exact this
        rw [hge]; exact isUnipotentPoint_jordanUnipotent g
      -- `Γ` is normal in `G(k)` (since `R_u(B)` is normal in `B(k)`!)!
      have hΓ_norm : Γ.Normal := by
        refine ⟨fun h hh g => ?_⟩
        have hRuB_norm := ((unipotentRadical_spec (k := k) (A := B)).2.1).normal_points (baseSpec k)
        have hcomp_conj : WithConv.toConv ((g * h * g⁻¹).ofConv.comp incl.toAlgHom) =
            WithConv.toConv (g.ofConv.comp incl.toAlgHom) *
              WithConv.toConv (h.ofConv.comp incl.toAlgHom) *
              (WithConv.toConv (g.ofConv.comp incl.toAlgHom))⁻¹ := by
          have hmul : ∀ x y : WithConv (A →ₐ[k] k),
              WithConv.toConv ((x * y).ofConv.comp incl.toAlgHom) =
                WithConv.toConv (x.ofConv.comp incl.toAlgHom) * WithConv.toConv (y.ofConv.comp incl.toAlgHom) := by
            intro x y; apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
            rw [AlgHom.convMul_def, AlgHom.convMul_def]
            have hcom : TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) b) =
                Coalgebra.comul (R := k) (incl b) := LinearMap.congr_fun incl.map_comp_comul b
            change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
              (Coalgebra.comul (R := k) (incl b))) = _
            rw [← hcom]
            have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map x.ofConv y.ofConv).toLinearMap ∘ₗ
                  TensorProduct.map incl.toLinearMap incl.toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map (x.ofConv.comp incl.toAlgHom) (y.ofConv.comp incl.toAlgHom)).toLinearMap := by
              apply TensorProduct.ext'; intro u v; rfl
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) b)
          have hinv : WithConv.toConv (g⁻¹.ofConv.comp incl.toAlgHom) =
              (WithConv.toConv (g.ofConv.comp incl.toAlgHom))⁻¹ := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
            exact congrArg g.ofConv (bialgHom_map_antipode incl b).symm
          rw [hmul, hmul, hinv]
        change KillsIdeal k B JB (WithConv.toConv ((g * h * g⁻¹).ofConv.comp incl.toAlgHom))
        rw [hcomp_conj]
        have hh_mem : affinePointsEquiv (WithConv.toConv (h.ofConv.comp incl.toAlgHom)) ∈
            (unipotentRadical k B).pointsSubgroup (baseSpec k) := by
          rw [unipotentRadical, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
          intro b hb
          change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv _)).ofConv) b = 0
          rw [MulEquiv.symm_apply_apply]; exact hh b hb
        have hc_mem := hRuB_norm.conj_mem _ hh_mem (affinePointsEquiv (WithConv.toConv (g.ofConv.comp incl.toAlgHom)))
        have heq : affinePointsEquiv (WithConv.toConv (g.ofConv.comp incl.toAlgHom)) *
              affinePointsEquiv (WithConv.toConv (h.ofConv.comp incl.toAlgHom)) *
              (affinePointsEquiv (WithConv.toConv (g.ofConv.comp incl.toAlgHom)))⁻¹ =
            affinePointsEquiv (WithConv.toConv (g.ofConv.comp incl.toAlgHom) *
              WithConv.toConv (h.ofConv.comp incl.toAlgHom) *
              (WithConv.toConv (g.ofConv.comp incl.toAlgHom))⁻¹) := by
          simp
        rw [heq] at hc_mem
        intro b hb
        have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff JB _).mp hc_mem b hb
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv _)).ofConv) b = 0 at h1
        rwa [MulEquiv.symm_apply_apply] at h1
      -- Take the identity component `H0 = (zariskiClosure k A Γ)°`: it is smooth, connected, normal,
      -- unipotent, hence `H0 ≤ R_u(G)`! Since `Γ / H0` is finite and `R_u(B)` is connected, `R_u(B) = 1`!
      let IΓ := vanishingIdeal k A Γ
      let AΓ := A ⧸ IΓ
      let p₀ := identityComponentIdeal k AΓ
      let K0 : Ideal A := Ideal.comap (Ideal.Quotient.mk IΓ) p₀
      have hK0_hopf : K0.IsHopfIdeal k := by
        let mk0 : A →ₐc[k] (AΓ ⧸ p₀) :=
          (Bialgebra.Quotient.mkBialgHom p₀).comp (Bialgebra.Quotient.mkBialgHom IΓ)
        have hker_eq : K0 = RingHom.ker mk0.toAlgHom.toRingHom := by
          ext a
          change Ideal.Quotient.mk IΓ a ∈ p₀ ↔ Ideal.Quotient.mk p₀ (Ideal.Quotient.mk IΓ a) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.symm
        rw [hker_eq]
        exact isHopfIdeal_ker_bialgHom mk0
      have hdom_K0 : IsDomain (A ⧸ K0) := by
        let e : (A ⧸ K0) ≃ₐ[k] (AΓ ⧸ p₀) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ K0 ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k IΓ))
              (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha))
            ⟨fun x y hxy => by
              obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
              obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
              apply Ideal.Quotient.eq.mpr
              change Ideal.Quotient.mk IΓ (u - v) ∈ p₀
              apply Ideal.Quotient.eq_zero_iff_mem.mp
              change Ideal.Quotient.mk p₀ (Ideal.Quotient.mk IΓ u) -
                Ideal.Quotient.mk p₀ (Ideal.Quotient.mk IΓ v) = 0
              exact sub_eq_zero.mpr hxy,
             fun z => by
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              exact ⟨Ideal.Quotient.mk K0 a, rfl⟩⟩
        exact MulEquiv.isDomain (AΓ ⧸ p₀) e.toRingEquiv.toMulEquiv
      -- Every `k`-point of `A ⧸ IΓ` lies in `Γ` (because `Γ` is already closed: cut out by `Ideal.map incl JB`)!
      have hΓ_closed : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A IΓ g → g ∈ Γ := by
        intro g hg b hb
        have hmem_IΓ : incl b ∈ IΓ := by
          intro x hx
          exact hx b hb
        exact hg _ hmem_IΓ
      -- Hence every `k`-point of `A ⧸ K0` lies in `Γ`, so `Spec (A ⧸ K0)` is UNIPOTENT!
      have hK0_unip : IsUnipotent k ((Spec ↧(A ⧸ K0)).asOver (Spec ↧k)) := by
        rw [isUnipotent_iff_forall_isUnipotentPoint]
        intro x
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k K0))
        have hg_IΓ : KillsIdeal k A IΓ g := fun a ha => by
          have haK0 : a ∈ K0 := by
            change Ideal.Quotient.mk IΓ a ∈ p₀
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
            exact p₀.zero_mem
          change x.ofConv (Ideal.Quotient.mk K0 a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr haK0, map_zero]
        have hg_unip : IsUnipotentPoint g := hΓ_unip g (hΓ_closed g hg_IΓ)
        have hmap := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) K0) x).2
        have hlift : WithConv.toConv (x.ofConv.comp (Bialgebra.Quotient.mkBialgHom (R := k) K0).toAlgHom) = g := rfl
        rw [hlift, hg_unip.symm] at hmap
        apply WithConv.ofConv_injective; apply Ideal.Quotient.algHom_ext k
        apply AlgHom.ext; intro a
        exact AlgHom.congr_fun (congrArg WithConv.ofConv hmap) a
      -- `Spec (A ⧸ K0)` is normal in `Spec A` (conjugation fixes `Γ`, hence `IΓ`, hence `identityComponentIdeal`)!
      have hK0_norm : (ClosedSubgroupScheme.ofHopfIdeal k A K0).IsNormal := by
        rw [ClosedSubgroupScheme.isNormal_ofHopfIdeal_iff_kPoints (k := k) (A := A) K0]
        refine ⟨fun p hp q => ?_⟩
        let g := (affinePointsEquiv (R := k) (A := A) (T := k)).symm q
        let h := (affinePointsEquiv (R := k) (A := A) (T := k)).symm p
        have hq : q = affinePointsEquiv g := by simp [g]
        have hp_eq : p = affinePointsEquiv h := by simp [h]
        rw [hq, hp_eq, ← map_mul, ← map_inv, ← map_mul,
          ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
        intro a ha
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (g * h * g⁻¹))).ofConv) a = 0
        rw [MulEquiv.symm_apply_apply]
        -- Conjugation by `g⁻¹` induces an algebra automorphism `cgA : A ≃ₐ[k] A` preserving `IΓ` and `p₀`!
        let cgA : A ≃ₐ[k] A := conjAlgEquiv g⁻¹
        have hcg_IΓ : ∀ x ∈ IΓ, cgA x ∈ IΓ := fun x hx u hu => by
          have h1 : u.ofConv (cgA x) = (g⁻¹ * u * g).ofConv x := by
            have hc := AlgHom.congr_fun (comp_conjAlgEquiv u g⁻¹) x
            simpa [cgA, inv_inv] using hc
          rw [h1]
          exact hx (g⁻¹ * u * g) (by
            have := hΓ_norm.conj_mem u hu g⁻¹
            simpa [inv_inv] using this)
        have hcg_inv_IΓ : ∀ x ∈ IΓ, cgA.symm x ∈ IΓ := fun x hx u hu => by
          have h1 : u.ofConv (cgA.symm x) = (g * u * g⁻¹).ofConv x := by
            have hc := AlgHom.congr_fun (comp_conjAlgEquiv_symm u g⁻¹) x
            simpa [cgA, inv_inv] using hc
          rw [h1]
          exact hx (g * u * g⁻¹) (hΓ_norm.conj_mem u hu g)
        let cgQ : AΓ ≃ₐ[k] AΓ :=
          AlgEquiv.ofAlgHom
            (Ideal.Quotient.liftₐ IΓ ((Ideal.Quotient.mkₐ k IΓ).comp cgA.toAlgHom)
              (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hcg_IΓ x hx)))
            (Ideal.Quotient.liftₐ IΓ ((Ideal.Quotient.mkₐ k IΓ).comp cgA.symm.toAlgHom)
              (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hcg_inv_IΓ x hx)))
            (by
              apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro x
              change Ideal.Quotient.mk IΓ (cgA (cgA.symm x)) = Ideal.Quotient.mk IΓ x
              rw [cgA.apply_symm_apply])
            (by
              apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro x
              change Ideal.Quotient.mk IΓ (cgA.symm (cgA x)) = Ideal.Quotient.mk IΓ x
              rw [cgA.symm_apply_apply])
        -- `cgQ` preserves `ker ε_AΓ` and minimal primes, hence fixes the unique minimal prime `p₀ ≤ ker ε`!
        have hp₀_img : Ideal.comap cgQ.toRingHom p₀ = p₀ := by
          have hmin : Ideal.comap cgQ.toRingHom p₀ ∈ minimalPrimes AΓ :=
            (comap_mem_minimalPrimes_iff cgQ.toRingEquiv p₀).mpr
              (identityComponentIdeal_mem_minimalPrimes k AΓ)
          have hle_eps : Ideal.comap cgQ.toRingHom p₀ ≤ RingHom.ker (Bialgebra.counitAlgHom k AΓ).toRingHom := by
            intro z hz
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            have hmem : Ideal.Quotient.mk IΓ (cgA x) ∈ p₀ := hz
            have heps := identityComponentIdeal_le_ker_counit k AΓ hmem
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk IΓ (cgA x)) = 0 at heps
            rw [Bialgebra.Quotient.counit_mk] at heps
            have hce : Coalgebra.counit (R := k) (cgA x) = Coalgebra.counit (R := k) x :=
              AlgHom.congr_fun (counit_comp_conjAlgEquiv g⁻¹) x
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk IΓ x) = 0
            rw [Bialgebra.Quotient.counit_mk, ← hce]
            exact heps
          exact eq_identityComponentIdeal_of_mem_minimalPrimes k AΓ hmin hle_eps
        have hha : h.ofConv (cgA.symm a) = (g * h * g⁻¹).ofConv a := by
          have hc := AlgHom.congr_fun (comp_conjAlgEquiv_symm h g⁻¹) a
          simpa [cgA, inv_inv] using hc
        have hmem_K0 : cgA.symm a ∈ K0 := by
          change Ideal.Quotient.mk IΓ (cgA.symm a) ∈ p₀
          have : cgQ (Ideal.Quotient.mk IΓ (cgA.symm a)) = Ideal.Quotient.mk IΓ a := by
            change Ideal.Quotient.mk IΓ (cgA (cgA.symm a)) = Ideal.Quotient.mk IΓ a
            rw [cgA.apply_symm_apply]
          rw [← hp₀_img]
          change cgQ (Ideal.Quotient.mk IΓ (cgA.symm a)) ∈ p₀
          rw [this]; exact ha
        rw [← hha]
        have hh1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff K0 _).mp
          (hp_eq ▸ hp) _ hmem_K0
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv h)).ofConv) (cgA.symm a) = 0 at hh1
        rwa [MulEquiv.symm_apply_apply] at hh1
      -- By maximality of `unipotentRadical k A`, `ofHopfIdeal k A K0 ≤ unipotentRadical k A`!
      have hK0_le_Ru : ClosedSubgroupScheme.ofHopfIdeal k A K0 ≤ unipotentRadical k A :=
        (unipotentRadical_spec (k := k) (A := A)).2.2.2 K0 hdom_K0 hK0_norm hK0_unip
      -- Therefore every `k`-point of `H0 = Spec (A ⧸ K0)` lies in `R_u(G)(k) = ker (G(k) → B(k))`,
      -- so `R_u(B)(k)` is a quotient of the FINITE group `Γ / H0(k)`, hence FINITE!
      have hfin_RuB : Finite { y : WithConv (B →ₐ[k] k) // KillsIdeal k B JB y } := by
        -- Surjection from `Points (Spec AΓ) (baseSpec k) ⧸ (identityComponent k AΓ).pointsSubgroup`
        -- onto `{ y // KillsIdeal k B JB y }`!
        let G0 := (identityComponent k AΓ).pointsSubgroup (baseSpec k)
        have hfin_q : Finite (Points ((Spec ↧AΓ).asOver (Spec ↧k)) (baseSpec k) ⧸ G0) :=
          finite_quotient_identityComponent k AΓ
        let toY : Points ((Spec ↧AΓ).asOver (Spec ↧k)) (baseSpec k) →
            { y : WithConv (B →ₐ[k] k) // KillsIdeal k B JB y } := fun x =>
          let xAΓ := (affinePointsEquiv (R := k) (A := AΓ) (T := k)).symm x
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (xAΓ.ofConv.comp (Ideal.Quotient.mkₐ k IΓ))
          have hgIΓ : KillsIdeal k A IΓ g := fun a ha => by
            change xAΓ.ofConv (Ideal.Quotient.mk IΓ a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
          ⟨WithConv.toConv (g.ofConv.comp incl.toAlgHom), hΓ_closed g hgIΓ⟩
        let qMap : (Points ((Spec ↧AΓ).asOver (Spec ↧k)) (baseSpec k) ⧸ G0) →
            { y : WithConv (B →ₐ[k] k) // KillsIdeal k B JB y } := fun q =>
          Quotient.liftOn' q toY fun x₁ x₂ hrel => by
            apply Subtype.ext
            have hmem : x₁⁻¹ * x₂ ∈ G0 := QuotientGroup.leftRel_apply.mp hrel
            let a₁ := (affinePointsEquiv (R := k) (A := AΓ) (T := k)).symm x₁
            let a₂ := (affinePointsEquiv (R := k) (A := AΓ) (T := k)).symm x₂
            have h12 : x₁⁻¹ * x₂ = affinePointsEquiv (a₁⁻¹ * a₂) := by simp [a₁, a₂]
            -- `a₁⁻¹ * a₂` kills `p₀`, so its lift `g₁⁻¹ * g₂` kills `K0`, hence lies in `R_u(G)(k) = ker incl*`!
            let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv (a₁.ofConv.comp (Ideal.Quotient.mkₐ k IΓ))
            let g₂ : WithConv (A →ₐ[k] k) := WithConv.toConv (a₂.ofConv.comp (Ideal.Quotient.mkₐ k IΓ))
            have hg12_K0 : KillsIdeal k A K0 (g₁⁻¹ * g₂) := by
              intro a ha
              have hkill := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff p₀ _).mp
                (h12 ▸ hmem) (Ideal.Quotient.mk IΓ a) ha
              change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (a₁⁻¹ * a₂))).ofConv)
                (Ideal.Quotient.mk IΓ a) = 0 at hkill
              rw [MulEquiv.symm_apply_apply] at hkill
              -- `(a₁⁻¹ * a₂) (mk IΓ a) = (g₁⁻¹ * g₂) a`!
              have heq : (g₁⁻¹ * g₂).ofConv a = (a₁⁻¹ * a₂).ofConv (Ideal.Quotient.mk IΓ a) := by
                rw [AlgHom.convMul_def, AlgHom.convMul_def]
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁⁻¹.ofConv g₂.ofConv)
                  (Coalgebra.comul (R := k) a)) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map a₁⁻¹.ofConv a₂.ofConv)
                    (Coalgebra.comul (R := k) (Ideal.Quotient.mk IΓ a)))
                rw [Bialgebra.Quotient.comul_mk]
                have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                      (Algebra.TensorProduct.map a₁⁻¹.ofConv a₂.ofConv).toLinearMap ∘ₗ
                      TensorProduct.map (Ideal.Quotient.mkₐ k IΓ).toLinearMap (Ideal.Quotient.mkₐ k IΓ).toLinearMap =
                    (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                      (Algebra.TensorProduct.map g₁⁻¹.ofConv g₂.ofConv).toLinearMap := by
                  apply TensorProduct.ext'; intro u v
                  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
                    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
                  have hu : a₁⁻¹.ofConv (Ideal.Quotient.mk IΓ u) = g₁⁻¹.ofConv u := by
                    change a₁.ofConv (HopfAlgebra.antipode k (Ideal.Quotient.mk IΓ u)) =
                      a₁.ofConv (Ideal.Quotient.mk IΓ (HopfAlgebra.antipode k u))
                    exact congrArg a₁.ofConv (bialgHom_map_antipode (Bialgebra.Quotient.mkBialgHom (R := k) IΓ) u)
                  change a₁⁻¹.ofConv (Ideal.Quotient.mk IΓ u) * a₂.ofConv (Ideal.Quotient.mk IΓ v) =
                    g₁⁻¹.ofConv u * g₂.ofConv v
                  rw [hu]; rfl
                exact (LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)).symm
              rw [heq]; exact hkill
            have hg12_J : KillsIdeal k A J (g₁⁻¹ * g₂) := by
              have hpts := ClosedSubgroupScheme.pointsSubgroup_mono hK0_le_Ru (baseSpec k)
              have hmem0 : affinePointsEquiv (g₁⁻¹ * g₂) ∈
                  (ClosedSubgroupScheme.ofHopfIdeal k A K0).pointsSubgroup (baseSpec k) := by
                rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
                intro a ha
                change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (g₁⁻¹ * g₂))).ofConv) a = 0
                rw [MulEquiv.symm_apply_apply]; exact hg12_K0 a ha
              have hmemRu := hpts hmem0
              intro a ha
              have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff J _).mp hmemRu a ha
              change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (g₁⁻¹ * g₂))).ofConv) a = 0 at h1
              rwa [MulEquiv.symm_apply_apply] at h1
            have h12_1 := (hker (g₁⁻¹ * g₂)).mpr hg12_J
            have hmul : WithConv.toConv ((g₁⁻¹ * g₂).ofConv.comp incl.toAlgHom) =
                (WithConv.toConv (g₁.ofConv.comp incl.toAlgHom))⁻¹ *
                  WithConv.toConv (g₂.ofConv.comp incl.toAlgHom) := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
              rw [AlgHom.convMul_def, AlgHom.convMul_def]
              have hcom : TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) b) =
                  Coalgebra.comul (R := k) (incl b) := LinearMap.congr_fun incl.map_comp_comul b
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁⁻¹.ofConv g₂.ofConv)
                (Coalgebra.comul (R := k) (incl b))) = _
              rw [← hcom]
              have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (Algebra.TensorProduct.map g₁⁻¹.ofConv g₂.ofConv).toLinearMap ∘ₗ
                    TensorProduct.map incl.toLinearMap incl.toLinearMap =
                  (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (Algebra.TensorProduct.map (WithConv.toConv (g₁.ofConv.comp incl.toAlgHom))⁻¹.ofConv
                      (g₂.ofConv.comp incl.toAlgHom)).toLinearMap := by
                apply TensorProduct.ext'; intro u v
                simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
                  Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
                have hu : g₁⁻¹.ofConv (incl u) = g₁.ofConv (incl (HopfAlgebra.antipode k u)) :=
                  congrArg g₁.ofConv (bialgHom_map_antipode incl u).symm
                change g₁⁻¹.ofConv (incl u) * g₂.ofConv (incl v) =
                  g₁.ofConv (incl (HopfAlgebra.antipode k u)) * g₂.ofConv (incl v)
                rw [hu]
              exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) b)
            rw [hmul] at h12_1
            exact (inv_mul_eq_one.mp h12_1)
        have hqSurj : Function.Surjective qMap := by
          rintro ⟨y, hy⟩
          obtain ⟨g, rfl⟩ := hsurj y
          have hgΓ : g ∈ Γ := hy
          let gQ : WithConv (AΓ →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ IΓ g.ofConv (fun a ha => ha g hgΓ))
          refine ⟨QuotientGroup.mk (affinePointsEquiv gQ), ?_⟩
          apply Subtype.ext
          change WithConv.toConv ((((affinePointsEquiv (R := k) (A := AΓ) (T := k)).symm
            (affinePointsEquiv gQ)).ofConv.comp (Ideal.Quotient.mkₐ k IΓ)).comp incl.toAlgHom) = _
          rw [MulEquiv.symm_apply_apply]; rfl
        exact Finite.of_surjective qMap hqSurj
      -- Now `A_RuB = B ⧸ JB` is an integral domain (`unipotentRadical` is connected!) with FINITELY MANY `k`-points!
      -- Hence `B ⧸ JB` has only 1 `k`-point (`1`), so every `y ∈ R_u(B)(k)` equals `1`!
      have hfin_pts : Finite ((B ⧸ JB) →ₐ[k] k) := by
        let f : ((B ⧸ JB) →ₐ[k] k) → { y : WithConv (B →ₐ[k] k) // KillsIdeal k B JB y } :=
          fun φ => ⟨WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k JB)), fun b hb => by
            change φ (Ideal.Quotient.mk JB b) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]⟩
        have hf_inj : Function.Injective f := fun φ₁ φ₂ h => by
          apply Ideal.Quotient.algHom_ext k
          exact congrArg (fun p => p.1.ofConv) h
        exact Finite.of_injective f hf_inj
      -- An integral domain finitely generated over `k = k̄` with finitely many `k`-points has `≤ 1` `k`-point!
      -- (Proof: any element `x ∈ B ⧸ JB` takes finitely many values `c_1, ..., c_m` on all `k`-points, so
      -- `∏ (x - c_i) = 0` by Nullstellensatz; since `B ⧸ JB` is a domain, `x = c_i` is constant!)
      have hconst : ∀ z : B ⧸ JB, ∃ c : k, z = algebraMap k (B ⧸ JB) c := by
        classical
        intro z
        let : Fintype ((B ⧸ JB) →ₐ[k] k) := Fintype.ofFinite _
        let vals : Finset k := Finset.univ.image fun φ : (B ⧸ JB) →ₐ[k] k => φ z
        have hprod0 : (∏ c ∈ vals, (z - algebraMap k (B ⧸ JB) c)) = 0 := by
          apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := B ⧸ JB) (a := _) ?_).eq_zero
          intro φ
          rw [map_prod]
          refine Finset.prod_eq_zero (i := φ z) (Finset.mem_image.mpr ⟨φ, Finset.mem_univ φ, rfl⟩) ?_
          rw [map_sub, AlgHom.commutes]
          simp
        obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp hprod0
        exact ⟨c, sub_eq_zero.mp hc⟩
      intro y hy
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      obtain ⟨c, hc⟩ := hconst (Ideal.Quotient.mk JB b)
      let yQ : (B ⧸ JB) →ₐ[k] k := Ideal.Quotient.liftₐ JB y.ofConv hy
      have h1 : y.ofConv b = c := by
        change yQ (Ideal.Quotient.mk JB b) = c
        rw [hc, AlgHom.commutes]; rfl
      have h2 : Coalgebra.counit (R := k) b = c := by
        have := congrArg (Bialgebra.counitAlgHom k (B ⧸ JB)) hc
        rw [AlgHom.commutes] at this
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk JB b) = c at this
        rwa [Bialgebra.Quotient.counit_mk] at this
      exact h1.trans h2.symm
    -- Finally deduce `unipotentRadical k B = ⊥` (i.e. `unipotentRadicalIdeal k B = ker ε_B`)!
    ext b
    constructor
    · intro hb
      exact Submodule.IsCoideal.counit_eq_zero (I := JB.restrictScalars k) hb
    · intro hb
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := B ⧸ JB) (a := _) ?_).eq_zero
      intro yQ
      let y : WithConv (B →ₐ[k] k) := WithConv.toConv (yQ.comp (Ideal.Quotient.mkₐ k JB))
      have hy : KillsIdeal k B JB y := fun x hx => by
        change yQ (Ideal.Quotient.mk JB x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hy1 := hJB_triv y hy
      have hev := AlgHom.congr_fun (congrArg WithConv.ofConv hy1) b
      exact hev.trans hb
  exact ⟨B, inferInstance, inferInstance, inferInstance, hdom_B, incl, hι_inj, hsurj, hker, hdim, hreductive⟩

end AffineQuotientGroup

/-! ### 3. Proper Varieties over `k = k̄`, Projective Space `ℙ^n_k`, `Proj.map` Actions/Orbits, and Subschemes -/

section ProperVarietiesAndProj

open scoped HomogeneousIdeal

noncomputable local instance instGradedAlgebraMvPolynomialHomogeneous (σ R : Type*) [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.weightedGradedAlgebra R (1 : σ → ℕ)

private lemma projMap_congr {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (h : f = g) (hf : ℬ₊ ≤ 𝒜₊.map f) (hg : ℬ₊ ≤ 𝒜₊.map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

/-- Over an algebraically closed field `k`, every integral scheme universally closed over `Spec k`
has global sections canonically isomorphic to `k` (`Γ(X, ⊤) ≃+* k`). -/
theorem algebraMap_globalSections_bijective_of_universallyClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec ↧k) [IsIntegral X] [UniversallyClosed f] :
    Function.Bijective ((Scheme.ΓSpecIso ↧k).inv ≫ f.appTop).hom := by
  have hfield : IsField Γ(X, ⊤) := isField_of_universallyClosed k f
  let _ : Field Γ(X, ⊤) := hfield.toField
  let F : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso ↧k).inv ≫ f.appTop).hom
  have hF_int : F.IsIntegral :=
    RingHom.isIntegral_respectsIso.2 f.appTop.hom
      (Scheme.ΓSpecIso ↧k).symm.commRingCatIsoToRingEquiv
      (isIntegral_appTop_of_universallyClosed f)
  algebraize [F]
  have : Algebra.IsIntegral k Γ(X, ⊤) := ⟨fun x => hF_int x⟩
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))

/-- Every morphism from an integral scheme universally closed over `Spec k` (`k = k̄`) to an affine
scheme `Spec A` over `Spec k` is constant, factoring through a unique `k`-point `c : A →ₐ[k] k`. -/
theorem exists_constant_factorization_of_universallyClosed {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A]
    {X : Scheme.{u}} (f : X ⟶ Spec ↧k) [IsIntegral X] [UniversallyClosed f]
    (φ : X ⟶ Spec ↧A)
    (hφ : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = f) :
    ∃ c : A →ₐ[k] k, φ = f ≫ Spec.map (CommRingCat.ofHom c.toRingHom) := by
  let F : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso ↧k).inv ≫ f.appTop).hom
  have hbij := algebraMap_globalSections_bijective_of_universallyClosed f
  let e : k ≃+* Γ(X, ⊤) := RingEquiv.ofBijective F hbij
  let cRing : A →+* k := e.symm.toRingHom.comp ((Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop).hom
  have hc_comm : ∀ r : k, cRing (algebraMap k A r) = r := by
    intro r
    apply e.injective
    have hL : e (cRing (algebraMap k A r)) =
        ((Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop).hom (algebraMap k A r) :=
      e.apply_symm_apply _
    rw [hL]
    change ((Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop).hom (algebraMap k A r) =
      ((Scheme.ΓSpecIso ↧k).inv ≫ f.appTop).hom r
    have happ : (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫ φ.appTop = f.appTop := by
      rw [← Scheme.Hom.comp_appTop, hφ]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
    have hcomp : CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop =
        (Scheme.ΓSpecIso ↧k).inv ≫ f.appTop := by
      rw [← Category.assoc, hnat, Category.assoc, happ]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcomp) r
  let c : A →ₐ[k] k :=
    { toRingHom := cRing
      commutes' := hc_comm }
  refine ⟨c, ?_⟩
  have happ_eq : φ.appTop = (f ≫ Spec.map (CommRingCat.ofHom c.toRingHom)).appTop := by
    rw [Scheme.Hom.comp_appTop, ← cancel_epi (Scheme.ΓSpecIso ↧A).inv]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom c.toRingHom)
    rw [← Category.assoc, ← hnat, Category.assoc]
    ext a
    change ((Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop).hom a =
      ((Scheme.ΓSpecIso ↧k).inv ≫ f.appTop).hom (c a)
    exact (e.apply_symm_apply (((Scheme.ΓSpecIso ↧A).inv ≫ φ.appTop).hom a)).symm
  apply (ΓSpec.adjunction.homEquiv X (Opposite.op ↧A)).symm.injective
  apply Quiver.Hom.unop_inj
  rw [← cancel_epi (Scheme.ΓSpecIso ↧A).hom]
  have h1 : ∀ (ψ : X ⟶ Spec ↧A),
      (Scheme.ΓSpecIso ↧A).hom ≫ ((ΓSpec.adjunction.homEquiv X (Opposite.op ↧A)).symm ψ).unop =
        ψ.appTop := fun ψ => by
    let f0 : ↧A ⟶ Γ(X, ⊤) := ((ΓSpec.adjunction.homEquiv X (Opposite.op ↧A)).symm ψ).unop
    have h := ΓSpec_adjunction_homEquiv_eq f0
    have hf0 : (ΓSpec.adjunction.homEquiv X (Opposite.op ↧A)) f0.op = ψ :=
      (ΓSpec.adjunction.homEquiv X (Opposite.op ↧A)).apply_symm_apply ψ
    rw [hf0] at h
    exact h.symm
  exact (h1 φ).trans (happ_eq.trans (h1 _).symm)

/-- Canonical ring isomorphism `R ≃+* MvPolynomial.homogeneousSubmodule σ R 0`. -/
noncomputable def projZeroEquiv (R : Type u) [CommRing R] (σ : Type*) :
    R ≃+* MvPolynomial.homogeneousSubmodule σ R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C σ r⟩
  invFun p := p.1.coeff 0
  left_inv r := by simp
  right_inv p := by
    apply Subtype.ext
    have hp : p.1.IsHomogeneous 0 := p.2
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous] at hp
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp).symm
  map_mul' r s := by apply Subtype.ext; exact map_mul MvPolynomial.C r s
  map_add' r s := by apply Subtype.ext; exact map_add MvPolynomial.C r s

/-- Projective `n`-space `ℙ^n_R = Proj R[X₀, ..., Xₙ]` over a commutative ring `R`. -/
noncomputable abbrev projSpace (R : Type u) [CommRing R] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- Structure morphism `ℙ^n_R ⟶ Spec R`. -/
noncomputable def projSpaceToSpec (R : Type u) [CommRing R] (n : ℕ) :
    projSpace R n ⟶ Spec ↧R :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫
    Spec.map (CommRingCat.ofHom (projZeroEquiv R (Fin (n + 1))).toRingHom)

/-- `MvPolynomial (Fin m) R` is of finite type over its degree-0 part `𝒜 0`. -/
instance instFiniteTypeHomogeneousSubmoduleZero (R : Type u) [CommRing R] (m : ℕ) :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin m) R 0) (MvPolynomial (Fin m) R) := by
  let e : R ≃+* MvPolynomial.homogeneousSubmodule (Fin m) R 0 := projZeroEquiv R (Fin m)
  have hring : (algebraMap (MvPolynomial.homogeneousSubmodule (Fin m) R 0)
      (MvPolynomial (Fin m) R)).comp e.toRingHom = MvPolynomial.C := by
    ext r; rfl
  have hC : (MvPolynomial.C : R →+* MvPolynomial (Fin m) R).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : ((algebraMap (MvPolynomial.homogeneousSubmodule (Fin m) R 0)
      (MvPolynomial (Fin m) R)).comp e.toRingHom).comp e.symm.toRingHom =
      algebraMap (MvPolynomial.homogeneousSubmodule (Fin m) R 0) (MvPolynomial (Fin m) R) := by
    ext x; simp
  rw [← RingHom.finiteType_algebraMap, ← hft, hring]
  exact RingHom.finiteType_respectsIso.2 MvPolynomial.C e.symm hC

/-- `ℙ^n_R ⟶ Spec R` is proper for every `n : ℕ` and commutative ring `R`. -/
instance instIsProperProjSpaceToSpec (R : Type u) [CommRing R] (n : ℕ) :
    IsProper (projSpaceToSpec R n) := by
  rw [projSpaceToSpec]
  have : IsIso (Spec.map (CommRingCat.ofHom (projZeroEquiv R (Fin (n + 1))).toRingHom)) := by
    change IsIso (Spec.map (projZeroEquiv R (Fin (n + 1))).toCommRingCatIso.hom)
    infer_instance
  infer_instance

/-- Every homogeneous polynomial of degree `d` in 1 variable `X 0` over `A` equals
`C (p.coeff (Finsupp.single 0 d)) * (X 0)^d`. -/
private lemma mvPolynomial_fin1_eq_C_mul_X_pow {A : Type*} [CommRing A] {d : ℕ}
    {p : MvPolynomial (Fin 1) A} (hp : p.IsHomogeneous d) :
    p = MvPolynomial.C (p.coeff (Finsupp.single 0 d)) * (MvPolynomial.X 0) ^ d := by
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have hm_eq : m = Finsupp.single 0 (m 0) := by
    apply Finsupp.ext; intro i; fin_cases i; simp
  have hdeg : m.degree = m 0 := by
    conv_lhs => rw [hm_eq]
    rw [Finsupp.degree_single]
  by_cases hmd : m 0 = d
  · have h1 : Finsupp.single (0 : Fin 1) d = m := by rw [← hmd, ← hm_eq]
    simp [h1]
  · have h1 : Finsupp.single (0 : Fin 1) d ≠ m := fun h => hmd (by
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
      simpa using this.symm)
    simp only [h1, ↓reduceIte, mul_zero]
    by_contra hne
    have hwt : (Finsupp.weight (fun _ : Fin 1 => (1 : ℕ))) m = d := hp hne
    rw [← Finsupp.degree_eq_weight_one] at hwt
    exact hmd (hdeg ▸ hwt)

/-- For any commutative ring `A`, `Proj A[T] ≅ Spec A` canonically via `projSpaceToSpec A 0`. -/
instance instIsIsoProjSpaceToSpecZero (A : Type u) [CommRing A] :
    IsIso (projSpaceToSpec A 0) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) A
  have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ∈ 𝒜 1 :=
    MvPolynomial.isHomogeneous_X A 0
  have hopen_top : Proj.basicOpen 𝒜 (MvPolynomial.X 0) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    change MvPolynomial.X 0 ∉ p.asHomogeneousIdeal
    intro hmem
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asHomogeneousIdeal.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi x hx
    have hx_eq := mvPolynomial_fin1_eq_C_mul_X_pow (d := i) hx
    rw [hx_eq]
    have hi_pow : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ^ i ∈ p.asHomogeneousIdeal.toIdeal := by
      have : i = (i - 1) + 1 := by omega
      rw [this, pow_succ]
      exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hmem
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hi_pow
  have haway_iso : IsIso (Proj.awayι 𝒜 (MvPolynomial.X 0) hX zero_lt_one) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [Proj.opensRange_awayι]
    exact hopen_top
  have hbij : Function.Bijective
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X 0))) := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hval := congrArg HomogeneousLocalization.val hxy
      change Localization.mk x.1 1 = Localization.mk y.1 1 at hval
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
      obtain ⟨⟨c, m, hm⟩, hceq⟩ := hval
      simp only [OneMemClass.coe_one] at hceq
      have hmul : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ^ m * x.1 =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ^ m * y.1 := by
        simpa [hm] using hceq
      have hx0 := mvPolynomial_fin1_eq_C_mul_X_pow (d := 0) x.2
      have hy0 := mvPolynomial_fin1_eq_C_mul_X_pow (d := 0) y.2
      simp only [pow_zero, mul_one] at hx0 hy0
      rw [hx0, hy0]
      congr 1
      have hcoeff := congrArg (fun q : MvPolynomial (Fin 1) A => q.coeff (Finsupp.single 0 m)) hmul
      rw [hx0, hy0, mul_comm _ (MvPolynomial.C _), mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hcoeff
      simpa using hcoeff
    · intro z
      obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hX z
      have ha_hom : a.IsHomogeneous n := by simpa [𝒜] using ha
      have ha_eq := mvPolynomial_fin1_eq_C_mul_X_pow (d := n) ha_hom
      refine ⟨⟨MvPolynomial.C (a.coeff (Finsupp.single 0 n)),
        MvPolynomial.isHomogeneous_C _ _⟩, ?_⟩
      ext
      rw [HomogeneousLocalization.Away.val_mk]
      change Localization.mk (MvPolynomial.C (a.coeff (Finsupp.single 0 n)))
          (1 : Submonoid.powers (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A)) =
        Localization.mk a
          (⟨(MvPolynomial.X (0 : Fin 1)) ^ n, ⟨n, rfl⟩⟩ :
            Submonoid.powers (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A))
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      rw [mul_comm]
      exact ha_eq.symm
  have hfrom_iso : IsIso (Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X 0))))) := by
    change IsIso (Spec.map (RingEquiv.ofBijective _ hbij).toCommRingCatIso.hom)
    infer_instance
  have hto_iso : IsIso (Proj.toSpecZero 𝒜) := by
    have hcomp := Proj.awayι_toSpecZero 𝒜 (MvPolynomial.X 0) hX zero_lt_one
    have : IsIso (Proj.awayι 𝒜 (MvPolynomial.X 0) hX zero_lt_one ≫ Proj.toSpecZero 𝒜) := by
      rw [hcomp]; exact hfrom_iso
    exact IsIso.of_isIso_comp_left (Proj.awayι 𝒜 (MvPolynomial.X 0) hX zero_lt_one) (Proj.toSpecZero 𝒜)
  have hzero_iso : IsIso (Spec.map (CommRingCat.ofHom (projZeroEquiv A (Fin 1)).toRingHom)) := by
    change IsIso (Spec.map (projZeroEquiv A (Fin 1)).toCommRingCatIso.hom)
    infer_instance
  rw [projSpaceToSpec]
  exact IsIso.comp_isIso

/-- Canonical isomorphism `ℙ^0_A = Proj A[T] ≅ Spec A`. -/
noncomputable def projSpaceUnitIso (A : Type u) [CommRing A] :
    projSpace A 0 ≅ Spec ↧A :=
  asIso (projSpaceToSpec A 0)

/-- Naturality of `Proj.toSpecZero` for any graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` satisfying
`ℬ₊ ≤ 𝒜₊.map f`. -/
@[reassoc]
lemma projMap_comp_toSpecZero {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom
        ({ toFun := fun x => ⟨f x.1, f.map_mem x.2⟩
           map_one' := Subtype.ext (map_one f)
           map_mul' := fun _ _ => Subtype.ext (map_mul f _ _)
           map_zero' := Subtype.ext (map_zero f)
           map_add' := fun _ _ => Subtype.ext (map_add f _ _) } : 𝒜 0 →+* ℬ 0)) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  let s' : (i : ℕ+) × 𝒜 i := s
  change Proj.awayι ℬ (f s'.2.val) (f.map_mem s'.2.property) (PNat.pos s'.1) ≫
      Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
    Proj.awayι ℬ (f s'.2.val) (f.map_mem s'.2.property) (PNat.pos s'.1) ≫
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom _)
  rw [Proj.awayι_comp_map_assoc f hf (PNat.pos s'.1) s'.2.val s'.2.property,
    Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  change HomogeneousLocalization.Away.map f s'.2.1
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s'.2.1) x) =
    HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (f s'.2.1)) ⟨f x.1, f.map_mem x.2⟩
  have hLHS : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s'.2.1) x =
      HomogeneousLocalization.mk ⟨0, x, 1, (Submonoid.powers s'.2.1).one_mem⟩ := rfl
  have hRHS : HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (f s'.2.1)) ⟨f x.1, f.map_mem x.2⟩ =
      HomogeneousLocalization.mk ⟨0, ⟨f x.1, f.map_mem x.2⟩, 1, (Submonoid.powers (f s'.2.1)).one_mem⟩ := rfl
  rw [hLHS, hRHS, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp

/-- Given a commutative `k`-algebra `A` and a unimodular tuple `w : Fin (n + 1) → A`
(`Ideal.span (Set.range w) = ⊤`), the graded ring homomorphism
`k[X₀, ..., Xₙ] →+*ᵍ A[T]` sending `Xᵢ ↦ wᵢ · T`. -/
noncomputable def projVecGradedHom {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) A where
  toRingHom := (MvPolynomial.aeval (R := k) (fun i : Fin (n + 1) =>
    MvPolynomial.C (w i) * MvPolynomial.X (0 : Fin 1))).toRingHom
  map_mem {d} {p} hp := by
    have h1 := MvPolynomial.IsHomogeneous.aeval (R := k) (S := A) hp
      (fun i => MvPolynomial.C (w i) * MvPolynomial.X (0 : Fin 1))
      (fun i => MvPolynomial.isHomogeneous_C_mul_X (w i) (0 : Fin 1))
    simpa [one_mul] using h1

lemma projVecGradedHom_apply {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) (p : MvPolynomial (Fin (n + 1)) k) :
    projVecGradedHom (k := k) w p =
      MvPolynomial.aeval (R := k) (fun i : Fin (n + 1) =>
        MvPolynomial.C (w i) * MvPolynomial.X (0 : Fin 1)) p := rfl

private lemma projVecGradedHom_irrelevant {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    (MvPolynomial.homogeneousSubmodule (Fin 1) A)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map (projVecGradedHom (k := k) w) := by
  change ((MvPolynomial.homogeneousSubmodule (Fin 1) A)₊).toIdeal ≤ _
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  have h1 : (1 : A) ∈ Ideal.span (Set.range w) := hw ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hX_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ∈
      ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map
        (projVecGradedHom (k := k) w)).toIdeal := by
    have hX_eq : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) =
        ∑ i : Fin (n + 1), MvPolynomial.C (c i) * (projVecGradedHom (k := k) w (MvPolynomial.X i)) := by
      have hsum : (∑ i : Fin (n + 1), MvPolynomial.C (c i) * (MvPolynomial.C (w i) * MvPolynomial.X (0 : Fin 1))) =
          MvPolynomial.C (∑ i : Fin (n + 1), c i * w i) * MvPolynomial.X (0 : Fin 1) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc]
      simp_rw [projVecGradedHom_apply, MvPolynomial.aeval_X]
      rw [hsum, hc, map_one, one_mul]
    rw [hX_eq]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one
      (MvPolynomial.isHomogeneous_X k i))
  intro d hd p hp
  rw [mvPolynomial_fin1_eq_C_mul_X_pow (d := d) hp]
  have hpow : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) ^ d ∈
      ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map
        (projVecGradedHom (k := k) w)).toIdeal := by
    have : d = (d - 1) + 1 := by omega
    rw [this, pow_succ]
    exact Ideal.mul_mem_left _ _ hX_mem
  exact Ideal.mul_mem_left _ _ hpow

/-- The `Spec k`-morphism `Spec A ⟶ ℙ^n_k` associated to a unimodular vector `w : Fin (n + 1) → A`. -/
noncomputable def projSpaceMorOfVec {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    Spec ↧A ⟶ projSpace k n :=
  (projSpaceUnitIso A).inv ≫
    Proj.map (projVecGradedHom (k := k) w) (projVecGradedHom_irrelevant w hw)

/-- `projSpaceMorOfVec w hw` is a morphism over `Spec k`. -/
@[reassoc (attr := simp)]
lemma projSpaceMorOfVec_toSpec {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    projSpaceMorOfVec (k := k) w hw ≫ projSpaceToSpec k n =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [projSpaceMorOfVec, projSpaceToSpec, Category.assoc, projMap_comp_toSpecZero_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  have h1 : (projSpaceUnitIso A).inv ≫
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 1) A) =
      Spec.map (CommRingCat.ofHom (projZeroEquiv A (Fin 1)).symm.toRingHom) := by
    rw [Iso.inv_comp_eq]
    symm
    change projSpaceToSpec A 0 ≫ Spec.map (CommRingCat.ofHom (projZeroEquiv A (Fin 1)).symm.toRingHom) = _
    rw [projSpaceToSpec, Category.assoc, ← Spec.map_comp]
    have hinv : CommRingCat.ofHom (projZeroEquiv A (Fin 1)).symm.toRingHom ≫
        CommRingCat.ofHom (projZeroEquiv A (Fin 1)).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      exact (projZeroEquiv A (Fin 1)).apply_symm_apply p
    rw [hinv, Spec.map_id, Category.comp_id]
  rw [h1, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  change ((projVecGradedHom (k := k) w) (MvPolynomial.C r)).coeff 0 = algebraMap k A r
  rw [projVecGradedHom_apply, MvPolynomial.aeval_C]
  change (MvPolynomial.C (algebraMap k A r) : MvPolynomial (Fin 1) A).coeff 0 = algebraMap k A r
  simp [MvPolynomial.coeff_C]

private lemma ideal_span_map_range_eq_top {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {n : ℕ} (φ : A →ₐ[k] B)
    (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    Ideal.span (Set.range (fun i => φ (w i))) = ⊤ := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range w) := hw ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun i => φ (c i), ?_⟩
  simpa only [map_sum, map_mul, map_one] using congrArg φ hc

/-- Base change / pullback compatibility: composing `Spec φ : Spec B ⟶ Spec A` with
`projSpaceMorOfVec w hw` equals `projSpaceMorOfVec (φ ∘ w) ...`. -/
lemma specMap_comp_projSpaceMorOfVec {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {n : ℕ} (φ : A →ₐ[k] B)
    (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤)
    (hw' : Ideal.span (Set.range (fun i => φ (w i))) = ⊤) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ projSpaceMorOfVec (k := k) w hw =
      projSpaceMorOfVec (k := k) (fun i => φ (w i)) hw' := by
  let fφ : MvPolynomial.homogeneousSubmodule (Fin 1) A →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) B :=
    { toRingHom := MvPolynomial.map φ.toRingHom
      map_mem := fun {d} {p} hp => MvPolynomial.IsHomogeneous.map hp φ.toRingHom }
  have hfφ_irr : (MvPolynomial.homogeneousSubmodule (Fin 1) B)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin 1) A)₊.map fφ := by
    change ((MvPolynomial.homogeneousSubmodule (Fin 1) B)₊).toIdeal ≤ _
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd p hp
    rw [mvPolynomial_fin1_eq_C_mul_X_pow (d := d) hp]
    have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) B) ∈
        ((MvPolynomial.homogeneousSubmodule (Fin 1) A)₊.map fφ).toIdeal := by
      change MvPolynomial.X 0 ∈ Ideal.map (MvPolynomial.map φ.toRingHom) _
      rw [← MvPolynomial.map_X φ.toRingHom 0]
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one
        (MvPolynomial.isHomogeneous_X A 0))
    have hpow : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) B) ^ d ∈
        ((MvPolynomial.homogeneousSubmodule (Fin 1) A)₊.map fφ).toIdeal := by
      have : d = (d - 1) + 1 := by omega
      rw [this, pow_succ]
      exact Ideal.mul_mem_left _ _ hX
    exact Ideal.mul_mem_left _ _ hpow
  have hnat : Proj.map fφ hfφ_irr ≫ (projSpaceUnitIso A).hom =
      (projSpaceUnitIso B).hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    change Proj.map fφ hfφ_irr ≫ projSpaceToSpec A 0 =
      projSpaceToSpec B 0 ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
    rw [projSpaceToSpec, projSpaceToSpec, projMap_comp_toSpecZero_assoc, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    apply Subtype.ext
    change MvPolynomial.map φ.toRingHom (MvPolynomial.C a) = MvPolynomial.C (φ a)
    exact MvPolynomial.map_C φ.toRingHom a
  have hnat_inv : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (projSpaceUnitIso A).inv =
      (projSpaceUnitIso B).inv ≫ Proj.map fφ hfφ_irr := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  rw [projSpaceMorOfVec, projSpaceMorOfVec, ← Category.assoc, hnat_inv, Category.assoc,
    ← Proj.map_comp]
  congr 1
  have hf_eq : fφ.comp (projVecGradedHom (k := k) w) = projVecGradedHom (k := k) (fun i => φ (w i)) := by
    apply GradedRingHom.ext
    intro p
    rw [GradedRingHom.comp_apply, projVecGradedHom_apply, projVecGradedHom_apply]
    change MvPolynomial.map φ.toRingHom
        (MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * MvPolynomial.X 0) p) =
      MvPolynomial.aeval (fun i => MvPolynomial.C (φ (w i)) * MvPolynomial.X 0) p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change MvPolynomial.map φ.toRingHom (MvPolynomial.C (algebraMap k A r)) =
        MvPolynomial.C (algebraMap k B r)
      rw [MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
      rfl
  exact projMap_congr hf_eq _ _

/-- Graded automorphism of `k[X₀, ..., Xₙ]` associated to `M : Matrix.GeneralLinearGroup (Fin (n + 1)) k`,
sending `Xᵢ ↦ ∑ j, M i j • Xⱼ`. -/
noncomputable def projActGradedHom {k : Type u} [CommRing k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k where
  toRingHom := (MvPolynomial.aeval (R := k) (fun i : Fin (n + 1) =>
    ∑ j : Fin (n + 1), MvPolynomial.C (M.1 i j) * MvPolynomial.X j)).toRingHom
  map_mem {d} {p} hp := by
    have h1 := MvPolynomial.IsHomogeneous.aeval (R := k) (S := k) hp
      (fun i => ∑ j : Fin (n + 1), MvPolynomial.C (M.1 i j) * MvPolynomial.X j)
      (fun i => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
        MvPolynomial.isHomogeneous_C_mul_X (M.1 i j) j)
    simpa [one_mul] using h1

lemma projActGradedHom_apply {k : Type u} [CommRing k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k) (p : MvPolynomial (Fin (n + 1)) k) :
    projActGradedHom M p =
      MvPolynomial.aeval (R := k) (fun i : Fin (n + 1) =>
        ∑ j : Fin (n + 1), MvPolynomial.C (M.1 i j) * MvPolynomial.X j) p := rfl

private lemma projActGradedHom_comp {k : Type u} [CommRing k] {n : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    (projActGradedHom M₂).comp (projActGradedHom M₁) = projActGradedHom (M₁ * M₂) := by
  let a₁ : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm M₁.1
  let a₂ : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm M₂.1
  let a₁₂ : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm (M₁ * M₂).1
  have ha₁₂ : ∀ i l, a₁₂ i l = ∑ j, a₁ i j * a₂ j l := fun i l => by
    change (M₁.1 * M₂.1) i l = ∑ j, M₁.1 i j * M₂.1 j l
    exact Matrix.mul_apply
  apply GradedRingHom.ext
  intro p
  rw [GradedRingHom.comp_apply, projActGradedHom_apply, projActGradedHom_apply, projActGradedHom_apply]
  induction p using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    congr 1
    rw [map_sum]
    simp_rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (∑ j : Fin (n + 1), MvPolynomial.C (a₁ i j) * (MvPolynomial.C (a₂ j l) * MvPolynomial.X l)) =
      MvPolynomial.C (a₁₂ i l) * MvPolynomial.X l
    rw [ha₁₂, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]

private lemma projActGradedHom_one {k : Type u} [CommRing k] {n : ℕ} :
    projActGradedHom (1 : Matrix.GeneralLinearGroup (Fin (n + 1)) k) = GradedRingHom.id _ := by
  apply GradedRingHom.ext
  intro p
  rw [projActGradedHom_apply, GradedRingHom.id_apply]
  have hX : (fun i : Fin (n + 1) => ∑ j : Fin (n + 1),
      MvPolynomial.C ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j) * MvPolynomial.X j) =
      MvPolynomial.X := by
    ext i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change MvPolynomial.aeval (fun i : Fin (n + 1) => ∑ j : Fin (n + 1),
      MvPolynomial.C ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j) * MvPolynomial.X j) p = p
  rw [hX, MvPolynomial.aeval_X_left_apply]

private lemma projActGradedHom_irrelevant {k : Type u} [CommRing k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊.map (projActGradedHom M) := by
  intro p hp
  have hcomp := projActGradedHom_comp M⁻¹ M
  rw [inv_mul_cancel, projActGradedHom_one] at hcomp
  have hp_eq : projActGradedHom M (projActGradedHom M⁻¹ p) = p :=
    congrArg (fun f => f p) hcomp
  rw [← hp_eq]
  have hmem : projActGradedHom M⁻¹ p ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)₊ := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hp ⊢
    have h0 := (projActGradedHom M⁻¹).map_directSumDecompose (x := p) (i := 0)
    have hhp : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) p 0 = 0 := by
      apply Subtype.ext; exact hp
    change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (projActGradedHom M⁻¹ p)) 0).1 = 0
    rw [← h0, hhp]
    change projActGradedHom M⁻¹ 0 = 0
    exact map_zero _
  exact Ideal.mem_map_of_mem _ hmem

/-- The linear automorphism `projSpaceAct M : ℙ^n_k ⟶ ℙ^n_k` induced by `M ∈ GL_{n+1}(k)`. -/
noncomputable def projSpaceAct {k : Type u} [CommRing k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    projSpace k n ⟶ projSpace k n :=
  Proj.map (projActGradedHom M) (projActGradedHom_irrelevant M)

lemma projSpaceAct_one {k : Type u} [CommRing k] {n : ℕ} :
    projSpaceAct (1 : Matrix.GeneralLinearGroup (Fin (n + 1)) k) = 𝟙 (projSpace k n) := by
  rw [projSpaceAct, projMap_congr (projActGradedHom_one (k := k) (n := n)) _ (by simp), Proj.map_id]

lemma projSpaceAct_mul {k : Type u} [CommRing k] {n : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    projSpaceAct (M₁ * M₂) = projSpaceAct M₂ ≫ projSpaceAct M₁ := by
  rw [projSpaceAct, projSpaceAct, projSpaceAct, ← Proj.map_comp]
  exact projMap_congr (projActGradedHom_comp M₁ M₂).symm _ _

@[reassoc (attr := simp)]
lemma projSpaceAct_toSpec {k : Type u} [CommRing k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k) :
    projSpaceAct M ≫ projSpaceToSpec k n = projSpaceToSpec k n := by
  rw [projSpaceAct, projSpaceToSpec, projMap_comp_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  apply Subtype.ext
  change (projActGradedHom M) (MvPolynomial.C r) = MvPolynomial.C r
  rw [projActGradedHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private lemma ideal_span_mulVec_eq_top {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k)
    (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤) :
    Ideal.span (Set.range ((M.1.map (algebraMap k A)).mulVec w)) = ⊤ := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range w) := hw ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  let a : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm M.1
  let b : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm M⁻¹.1
  refine ⟨fun j => ∑ i : Fin (n + 1), c i * algebraMap k A (b i j), ?_⟩
  have hsum : (∑ j : Fin (n + 1), (∑ i : Fin (n + 1), c i * algebraMap k A (b i j)) *
        ((M.1.map (algebraMap k A)).mulVec w j)) =
      ∑ i : Fin (n + 1), c i * w i := by
    have hmul : ∀ j, (M.1.map (algebraMap k A)).mulVec w j =
        ∑ l : Fin (n + 1), algebraMap k A (a j l) * w l := fun j => by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => rfl
    simp_rw [hmul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hdiag : (∑ j : Fin (n + 1), c i * algebraMap k A (b i j) *
          (algebraMap k A (a j i) * w i)) =
          c i * algebraMap k A ((M⁻¹.1 * M.1) i i) * w i := by
        rw [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change c i * algebraMap k A (b i j) * (algebraMap k A (a j i) * w i) =
          c i * algebraMap k A (b i j * a j i) * w i
        rw [map_mul]; ring
      rw [hdiag, show M⁻¹.1 * M.1 = 1 from congrArg Units.val (inv_mul_cancel M),
        Matrix.one_apply_eq, map_one, mul_one]
    · intro l _ hli
      have hoff : (∑ j : Fin (n + 1), c i * algebraMap k A (b i j) *
          (algebraMap k A (a j l) * w l)) =
          c i * algebraMap k A ((M⁻¹.1 * M.1) i l) * w l := by
        rw [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change c i * algebraMap k A (b i j) * (algebraMap k A (a j l) * w l) =
          c i * algebraMap k A (b i j * a j l) * w l
        rw [map_mul]; ring
      rw [hoff, show M⁻¹.1 * M.1 = 1 from congrArg Units.val (inv_mul_cancel M),
        Matrix.one_apply_ne (Ne.symm hli), map_zero, mul_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hc]

/-- Action of `M ∈ GL_{n+1}(k)` on a unimodular vector morphism `Spec A ⟶ ℙ^n_k`:
`projSpaceMorOfVec w ≫ projSpaceAct M = projSpaceMorOfVec ((M.map algebraMap) *ᵥ w)`. -/
lemma projSpaceMorOfVec_comp_projSpaceAct {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k)
    (w : Fin (n + 1) → A) (hw : Ideal.span (Set.range w) = ⊤)
    (hw' : Ideal.span (Set.range ((M.1.map (algebraMap k A)).mulVec w)) = ⊤) :
    projSpaceMorOfVec (k := k) w hw ≫ projSpaceAct M =
      projSpaceMorOfVec (k := k) ((M.1.map (algebraMap k A)).mulVec w) hw' := by
  rw [projSpaceMorOfVec, projSpaceMorOfVec, projSpaceAct, Category.assoc, ← Proj.map_comp]
  congr 1
  let a : Fin (n + 1) → Fin (n + 1) → k := Matrix.of.symm M.1
  have hcomp : (projVecGradedHom (k := k) w).comp (projActGradedHom M) =
      projVecGradedHom (k := k) ((M.1.map (algebraMap k A)).mulVec w) := by
    apply GradedRingHom.ext
    intro p
    rw [GradedRingHom.comp_apply, projVecGradedHom_apply, projActGradedHom_apply, projVecGradedHom_apply]
    induction p using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      have hmul : ((M.1.map (algebraMap k A)).mulVec w) i =
          ∑ j : Fin (n + 1), algebraMap k A (a i j) * w j := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => rfl
      rw [map_sum, hmul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change MvPolynomial.C (algebraMap k A (a i j)) * (MvPolynomial.C (w j) * MvPolynomial.X 0) =
        MvPolynomial.C (algebraMap k A (a i j) * w j) * MvPolynomial.X 0
      rw [map_mul, mul_assoc]
  exact projMap_congr hcomp _ _

/-- Unimodularity of a nonzero vector `v : Fin (n + 1) → k` over a field `k`. -/
lemma ideal_span_range_eq_top_of_ne_zero {k : Type u} [Field k] {n : ℕ}
    {v : Fin (n + 1) → k} (hv : v ≠ 0) :
    Ideal.span (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : k) = (v i)⁻¹ * v i := (inv_mul_cancel₀ hi).symm
  rw [h1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- A `k`-rational point `[v] : Spec k ⟶ ℙ^n_k` for any nonzero `v : Fin (n + 1) → k`. -/
noncomputable def projPoint (k : Type u) [Field k] (n : ℕ)
    (v : Fin (n + 1) → k) (hv : v ≠ 0) : Spec ↧k ⟶ projSpace k n :=
  projSpaceMorOfVec (k := k) v (ideal_span_range_eq_top_of_ne_zero hv)

/-- Action of `M ∈ GL_{n+1}(k)` on a `k`-point `[v]`: `[v] ≫ projSpaceAct M = [M *ᵥ v]`. -/
lemma projPoint_comp_projSpaceAct {k : Type u} [Field k] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin (n + 1)) k)
    (v : Fin (n + 1) → k) (hv : v ≠ 0)
    (hMv : M.1.mulVec v ≠ 0 := fun h => hv (by
      have := congrArg M⁻¹.1.mulVec h
      rw [Matrix.mulVec_mulVec, show M⁻¹.1 * M.1 = 1 from congrArg Units.val (inv_mul_cancel M),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this)) :
    projPoint k n v hv ≫ projSpaceAct M = projPoint k n (M.1.mulVec v) hMv := by
  have hmap : M.1.map (algebraMap k k) = M.1 := Matrix.ext fun i j => by
    rw [Matrix.map_apply]; rfl
  have h1 := projSpaceMorOfVec_comp_projSpaceAct (k := k) (A := k) M v
    (ideal_span_range_eq_top_of_ne_zero hv)
    (by rw [hmap]; exact ideal_span_range_eq_top_of_ne_zero hMv)
  rw [projPoint, projPoint]
  refine h1.trans ?_
  have hcongr : ∀ {u₁ u₂ : Fin (n + 1) → k} (h : u₁ = u₂)
      (h₁ : Ideal.span (Set.range u₁) = ⊤) (h₂ : Ideal.span (Set.range u₂) = ⊤),
      projSpaceMorOfVec (k := k) u₁ h₁ = projSpaceMorOfVec (k := k) u₂ h₂ := by
    rintro u _ rfl _ _; rfl
  exact hcongr (by rw [hmap]) _ _

/-- Two nonzero vectors `v, w : Fin (n + 1) → k` give the same topological point of `ℙ^n_k`
(and the same `k`-point `Spec k ⟶ ℙ^n_k`) iff they are nonzero scalar multiples of each other! -/
theorem projPoint_base_eq_iff {k : Type u} [Field k] {n : ℕ}
    (v w : Fin (n + 1) → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    (projPoint k n v hv).base (IsLocalRing.closedPoint k) =
      (projPoint k n w hw).base (IsLocalRing.closedPoint k) ↔
      ∃ c : kˣ, v = (c : k) • w := by
  let ptOf : ∀ (u : Fin (n + 1) → k), u ≠ 0 →
      ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    fun u hu => (projPoint k n u hu).base (IsLocalRing.closedPoint k)
  have hpoint : ∀ (u : Fin (n + 1) → k) (hu : u ≠ 0) (p : MvPolynomial (Fin (n + 1)) k),
      p ∈ (ptOf u hu).asHomogeneousIdeal ↔
        projVecGradedHom (k := k) u p = 0 := by
    intro u hu p
    let q0 : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 1) k) :=
      (projSpaceUnitIso k).inv.base (IsLocalRing.closedPoint k)
    have hq0_zero : q0.asHomogeneousIdeal.toIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      have hf_hom : ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ q0.asHomogeneousIdeal := fun d => by
        have h1 := q0.asHomogeneousIdeal.is_homogeneous' d hf
        have h2 : (((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 1) k) f) d :
            MvPolynomial (Fin 1) k)) = MvPolynomial.homogeneousComponent d f :=
          MvPolynomial.weightedDecomposition.decompose'_apply k (1 : Fin 1 → ℕ) f d
        rwa [h2] at h1
      ext m
      have hcomp := mvPolynomial_fin1_eq_C_mul_X_pow (d := m 0)
        (MvPolynomial.homogeneousComponent_isHomogeneous (m 0) f)
      have hmem : MvPolynomial.C ((MvPolynomial.homogeneousComponent (m 0) f).coeff
            (Finsupp.single 0 (m 0))) * (MvPolynomial.X 0) ^ (m 0) ∈
          q0.asHomogeneousIdeal.toIdeal := by
        rw [← hcomp]; exact hf_hom (m 0)
      have hX_not : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ∉ q0.asHomogeneousIdeal.toIdeal := by
        intro hX
        apply q0.not_irrelevant_le
        change ((MvPolynomial.homogeneousSubmodule (Fin 1) k)₊).toIdeal ≤ q0.asHomogeneousIdeal.toIdeal
        rw [HomogeneousIdeal.toIdeal_irrelevant_le]
        intro d hd g hg
        rw [mvPolynomial_fin1_eq_C_mul_X_pow (d := d) hg]
        have : d = (d - 1) + 1 := by omega
        rw [this, pow_succ]
        exact q0.asHomogeneousIdeal.toIdeal.mul_mem_left _ (q0.asHomogeneousIdeal.toIdeal.mul_mem_left _ hX)
      have hpow_not : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ (m 0) ∉
          q0.asHomogeneousIdeal.toIdeal := fun h => hX_not (q0.isPrime.mem_of_pow_mem (m 0) h)
      have hC_mem : MvPolynomial.C ((MvPolynomial.homogeneousComponent (m 0) f).coeff
            (Finsupp.single 0 (m 0))) ∈ q0.asHomogeneousIdeal.toIdeal :=
        (q0.isPrime.mem_or_mem hmem).resolve_right hpow_not
      have hcoeff0 : (MvPolynomial.homogeneousComponent (m 0) f).coeff
          (Finsupp.single 0 (m 0)) = 0 := by
        by_contra hne
        have h1 : (1 : MvPolynomial (Fin 1) k) ∈ q0.asHomogeneousIdeal.toIdeal := by
          have : (1 : MvPolynomial (Fin 1) k) = MvPolynomial.C ((MvPolynomial.homogeneousComponent (m 0) f).coeff
              (Finsupp.single 0 (m 0)))⁻¹ *
              MvPolynomial.C ((MvPolynomial.homogeneousComponent (m 0) f).coeff
                (Finsupp.single 0 (m 0))) := by
            rw [← map_mul, inv_mul_cancel₀ hne, map_one]
          rw [this]; exact q0.asHomogeneousIdeal.toIdeal.mul_mem_left _ hC_mem
        exact q0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hm_eq : m = Finsupp.single 0 (m 0) := by
        apply Finsupp.ext; intro i; fin_cases i; simp
      rw [hm_eq]
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by simp)] at hcoeff0
      simpa using hcoeff0
    change projVecGradedHom (k := k) u p ∈ q0.asHomogeneousIdeal.toIdeal ↔ _
    rw [hq0_zero, Ideal.mem_bot]
  change ptOf v hv = ptOf w hw ↔ _
  constructor
  · intro heq
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    have hrel : ∀ i : Fin (n + 1), w j₀ * v i = w i * v j₀ := by
      intro i
      let P : MvPolynomial (Fin (n + 1)) k :=
        MvPolynomial.C (w j₀) * MvPolynomial.X i - MvPolynomial.C (w i) * MvPolynomial.X j₀
      have hPw : projVecGradedHom (k := k) w P = 0 := by
        simp only [P, projVecGradedHom_apply, map_sub, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
        ring
      have hPv : projVecGradedHom (k := k) v P = 0 := by
        rw [← hpoint v hv P, heq, hpoint w hw P]
        exact hPw
      have hcoeff := congrArg (fun q : MvPolynomial (Fin 1) k => q.coeff (Finsupp.single 0 1)) hPv
      have hLHS : projVecGradedHom (k := k) v P =
          MvPolynomial.C (w j₀ * v i - w i * v j₀) * MvPolynomial.X 0 := by
        simp only [P, projVecGradedHom_apply, map_sub, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
        ring
      rw [hLHS, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hcoeff
      simpa [sub_eq_zero] using hcoeff
    have hvj₀ : v j₀ ≠ 0 := by
      intro h0
      apply hv; ext i
      have h1 := hrel i
      rw [h0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hj₀
    refine ⟨Units.mk0 (v j₀ * (w j₀)⁻¹) (mul_ne_zero hvj₀ (inv_ne_zero hj₀)), ?_⟩
    ext i
    simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    have h1 := hrel i
    calc v i = (w j₀)⁻¹ * (w j₀ * v i) := by rw [← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
      _ = (w j₀)⁻¹ * (w i * v j₀) := by rw [h1]
      _ = v j₀ * (w j₀)⁻¹ * w i := by ring
  · rintro ⟨c, rfl⟩
    apply ProjectiveSpectrum.ext
    ext p
    rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_iff, hpoint, hpoint]
    let scale : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k :=
      MvPolynomial.aeval (fun _ : Fin 1 => MvPolynomial.C (c : k) * MvPolynomial.X 0)
    let scaleInv : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k :=
      MvPolynomial.aeval (fun _ : Fin 1 => MvPolynomial.C (c⁻¹ : k) * MvPolynomial.X 0)
    have hscale_inv : ∀ q, scaleInv (scale q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => simp [scale, scaleInv]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q i hq =>
        fin_cases i
        simp only [map_mul, hq, scale, scaleInv, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc (MvPolynomial.C (c : k)), ← MvPolynomial.C_mul,
          mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        rfl
    have hscale_eq : ∀ q : MvPolynomial (Fin (n + 1)) k,
        projVecGradedHom (k := k) ((c : k) • w) q = scale (projVecGradedHom (k := k) w q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r =>
        simp only [projVecGradedHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          scale]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q i hq =>
        rw [map_mul, map_mul, hq, map_mul]
        simp only [projVecGradedHom_apply, MvPolynomial.aeval_X, Pi.smul_apply, smul_eq_mul,
          scale, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        ring
    rw [hscale_eq p]
    exact ⟨fun h => by simpa [hscale_inv] using congrArg scaleInv h, fun h => by rw [h, map_zero]⟩

private lemma projSpaceOrbit_span_eq_top {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin (n + 1) → k))
    (v : Fin (n + 1) → k) (hv : v ≠ 0) :
    Ideal.span (Set.range (fun i : Fin (n + 1) =>
      ∑ j : Fin (n + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j * algebraMap k A (v j))) = ⊤ := by
  let m : Fin (n + 1) → Fin (n + 1) → A :=
    fun i j => ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j
  let w : Fin (n + 1) → A := fun i => ∑ j : Fin (n + 1), m i j * algebraMap k A (v j)
  change Ideal.span (Set.range w) = ⊤
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, v l₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun i => algebraMap k A (v l₀)⁻¹ * HopfAlgebra.antipode k (m l₀ i), ?_⟩
  have hanti : ∑ i : Fin (n + 1), HopfAlgebra.antipode k (m l₀ i) * m i l₀ = 1 := by
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (m l₀ l₀)
    have hL : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
        WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (m l₀ l₀) =
        ∑ i : Fin (n + 1), HopfAlgebra.antipode k (m l₀ i) * m i l₀ := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ l₀))) = _
      rw [ρ.comul_matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ l₀, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, m]
    rw [hL] at h1
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (m l₀ l₀) = 1 := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ l₀)) = 1
      rw [ρ.counit_matrixCoeff]
      simp
    exact h1.trans hR
  have hanti_ne : ∀ j : Fin (n + 1), j ≠ l₀ →
      ∑ i : Fin (n + 1), HopfAlgebra.antipode k (m l₀ i) * m i j = 0 := by
    intro j hj
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (m l₀ j)
    have hL : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
        WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (m l₀ j) =
        ∑ i : Fin (n + 1), HopfAlgebra.antipode k (m l₀ i) * m i j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ j))) = _
      rw [ρ.comul_matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, m]
    rw [hL] at h1
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (m l₀ j) = 0 := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) l₀ j)) = 0
      rw [ρ.counit_matrixCoeff]
      simp [Ne.symm hj]
    exact h1.trans hR
  have hsum : (∑ i : Fin (n + 1), (algebraMap k A (v l₀)⁻¹ * HopfAlgebra.antipode k (m l₀ i)) * w i) =
      ∑ j : Fin (n + 1), algebraMap k A (v l₀)⁻¹ *
        (∑ i : Fin (n + 1), HopfAlgebra.antipode k (m l₀ i) * m i j) * algebraMap k A (v j) := by
    simp_rw [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Finset.sum_eq_single l₀]
  · rw [hanti, mul_one, ← map_mul, inv_mul_cancel₀ hl₀, map_one]
  · intro j _ hj; rw [hanti_ne j hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ l₀) h

/-- **Orbit Morphism `orb_v : Spec A ⟶ ℙ^n_k`** for a rational representation `ρ : Comodule k A (Fin (n + 1) → k)`
and a nonzero vector `v : Fin (n + 1) → k`: sends `g ↦ [ρ(g) v]`. -/
noncomputable def projSpaceOrbit {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin (n + 1) → k))
    (v : Fin (n + 1) → k) (hv : v ≠ 0) :
    Spec ↧A ⟶ projSpace k n :=
  projSpaceMorOfVec (k := k)
    (fun i : Fin (n + 1) =>
      ∑ j : Fin (n + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j * algebraMap k A (v j))
    (projSpaceOrbit_span_eq_top ρ v hv)

/-- Evaluating `projSpaceOrbit ρ v hv` on a `k`-point `g ∈ G(k)` gives `[ρ(g) v]`. -/
lemma projSpaceOrbit_kPoint {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin (n + 1) → k))
    (v : Fin (n + 1) → k) (hv : v ≠ 0) (g : WithConv (A →ₐ[k] k))
    (hgv : ρ.toAutHom g v ≠ 0 := fun h => hv ((ρ.toAutHom g).injective (h.trans (map_zero _).symm))) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ projSpaceOrbit ρ v hv =
      projPoint k n (ρ.toAutHom g v) hgv := by
  have hvec : (fun i : Fin (n + 1) =>
      g.ofConv (∑ j : Fin (n + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j * algebraMap k A (v j))) =
      ρ.toAutHom g v := by
    ext i
    rw [map_sum]
    have hv_sum : v = ∑ j : Fin (n + 1), v j • (Pi.basisFun k (Fin (n + 1)) j) := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    conv_rhs => rw [hv_sum, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ρ.toAutHom g (Pi.basisFun k (Fin (n + 1)) j) i =
        g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j) := by
      change (TensorProduct.rid k (Fin (n + 1) → k))
        (g.ofConv.toLinearMap.lTensor (Fin (n + 1) → k)
          (ρ.coact (Pi.basisFun k (Fin (n + 1)) j))) i = _
      rw [ρ.coact_basis (Pi.basisFun k (Fin (n + 1))) j, map_sum, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp [TensorProduct.rid_tmul]
      · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcoeff]; simp [mul_comm]
  rw [projSpaceOrbit, specMap_comp_projSpaceMorOfVec (hw' := by
    rw [hvec]; exact ideal_span_range_eq_top_of_ne_zero hgv)]
  simp only [projPoint]
  have hcongr : ∀ {u₁ u₂ : Fin (n + 1) → k} (h : u₁ = u₂)
      (h₁ : Ideal.span (Set.range u₁) = ⊤) (h₂ : Ideal.span (Set.range u₂) = ⊤),
      projSpaceMorOfVec (k := k) u₁ h₁ = projSpaceMorOfVec (k := k) u₂ h₂ := by
    rintro u _ rfl _ _; rfl
  exact hcongr hvec _ _

/-- **Equivariance of the orbit morphism `projSpaceOrbit ρ v hv`** under left translation `L_g`:
`Spec.map (leftTransAlgHom g) ≫ projSpaceOrbit ρ v hv = projSpaceOrbit ρ v hv ≫ projSpaceAct (toGL g)`! -/
lemma projSpaceOrbit_leftTrans {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {n : ℕ} (ρ : Comodule k A (Fin (n + 1) → k))
    (v : Fin (n + 1) → k) (hv : v ≠ 0) (g : WithConv (A →ₐ[k] k)) :
    let M_g : Matrix.GeneralLinearGroup (Fin (n + 1)) k :=
      ⟨LinearMap.toMatrix (Pi.basisFun k (Fin (n + 1))) (Pi.basisFun k (Fin (n + 1))) (ρ.toAutHom g).toLinearMap,
       LinearMap.toMatrix (Pi.basisFun k (Fin (n + 1))) (Pi.basisFun k (Fin (n + 1))) (ρ.toAutHom g⁻¹).toLinearMap,
       by
         rw [← LinearMap.toMatrix_mul]
         have h1 : (ρ.toAutHom g).toLinearMap * (ρ.toAutHom g⁻¹).toLinearMap = 1 := by
           apply LinearMap.ext; intro x
           change (ρ.toAutHom g * ρ.toAutHom g⁻¹) x = x
           rw [← map_mul, mul_inv_cancel, map_one]; rfl
         rw [h1, LinearMap.toMatrix_one],
       by
         rw [← LinearMap.toMatrix_mul]
         have h1 : (ρ.toAutHom g⁻¹).toLinearMap * (ρ.toAutHom g).toLinearMap = 1 := by
           apply LinearMap.ext; intro x
           change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) x = x
           rw [← map_mul, inv_mul_cancel, map_one]; rfl
         rw [h1, LinearMap.toMatrix_one]⟩
    Spec.map (CommRingCat.ofHom (leftTransAlgHom g).toRingHom) ≫ projSpaceOrbit ρ v hv =
      projSpaceOrbit ρ v hv ≫ projSpaceAct M_g := by
  intro M_g
  have hM_entry : ∀ a c : Fin (n + 1),
      M_g.1 a c = g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) a c) := by
    intro a c
    have h1 : M_g.1 a c = (Pi.basisFun k (Fin (n + 1))).repr (ρ.toAutHom g (Pi.basisFun k (Fin (n + 1)) c)) a :=
      LinearMap.toMatrix_apply _ _ _ a c
    rw [h1]
    change (TensorProduct.rid k (Fin (n + 1) → k))
      (g.ofConv.toLinearMap.lTensor (Fin (n + 1) → k)
        (ρ.coact (Pi.basisFun k (Fin (n + 1)) c))) a = _
    rw [ρ.coact_basis (Pi.basisFun k (Fin (n + 1))) c, map_sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [TensorProduct.rid_tmul]
    · intro l _ hla; simp [TensorProduct.rid_tmul, hla.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let w : Fin (n + 1) → A := fun i =>
    ∑ j : Fin (n + 1), ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j * algebraMap k A (v j)
  have hw : Ideal.span (Set.range w) = ⊤ := projSpaceOrbit_span_eq_top ρ v hv
  have hvec_eq : (fun i : Fin (n + 1) => leftTransAlgHom g (w i)) =
      (M_g.1.map (algebraMap k A)).mulVec w := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    dsimp only [w]
    rw [map_sum]
    simp_rw [map_mul, AlgHom.commutes, Matrix.map_apply, hM_entry, Finset.mul_sum]
    have hleft : ∀ j : Fin (n + 1),
        leftTransAlgHom g (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j) =
          ∑ l : Fin (n + 1), algebraMap k A (g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i l)) *
            ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) l j := by
      intro j
      change (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g.ofConv) (AlgHom.id k A)
        (fun _ _ => Commute.all _ _))
        (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j)) = _
      rw [ρ.comul_matrixCoeff (Pi.basisFun k (Fin (n + 1))) i j, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Algebra.TensorProduct.lift_tmul]
    simp_rw [hleft, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  rw [projSpaceOrbit]
  rw [specMap_comp_projSpaceMorOfVec (hw' := ideal_span_map_range_eq_top (leftTransAlgHom g) w hw),
    projSpaceMorOfVec_comp_projSpaceAct (hw' := ideal_span_mulVec_eq_top M_g w hw)]
  have hcongr : ∀ {u₁ u₂ : Fin (n + 1) → A} (h : u₁ = u₂)
      (h₁ : Ideal.span (Set.range u₁) = ⊤) (h₂ : Ideal.span (Set.range u₂) = ⊤),
      projSpaceMorOfVec (k := k) u₁ h₁ = projSpaceMorOfVec (k := k) u₂ h₂ := by
    rintro u _ rfl _ _; rfl
  exact hcongr hvec_eq _ _

/-- The reduced closed subscheme `(vanishingIdeal Z).subscheme` of any closed subset `Z ⊆ X`
is reduced (`IsReduced`). -/
instance isReduced_vanishingIdeal_subscheme {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  refine (IsReduced.iff_of_openCover I.subscheme I.subschemeCover.openCover).mpr fun U => ?_
  change IsReduced (Spec ↧(Γ(X, U.1) ⧸ I.ideal U))
  rw [affine_isReduced_iff]
  change _root_.IsReduced (Γ(X, U.1) ⧸ PrimeSpectrum.vanishingIdeal (U.property.fromSpec ⁻¹' Z))
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (PrimeSpectrum.isRadical_vanishingIdeal _ ⟨n, hn⟩)

/-- Any closed subscheme of a proper scheme over `S` is proper over `S`. -/
instance isProper_subschemeι_comp {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (I : X.IdealSheafData) : IsProper (I.subschemeι ≫ f) :=
  inferInstance

/-- **Reduced Lifting Property**: any morphism `g : Y ⟶ X` from a reduced scheme `Y` whose
set-theoretic image lies in a closed subset `Z ⊆ X` lifts uniquely to the reduced closed subscheme
`(vanishingIdeal Z).subscheme`. -/
noncomputable def lift_to_vanishingIdeal_subscheme {X Y : Scheme.{u}} [IsReduced Y]
    (Z : TopologicalSpace.Closeds X) (g : Y ⟶ X) (hg : Set.range g ⊆ Z) :
    Y ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
  IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι g (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    have hker : g.ker =
        Scheme.IdealSheafData.vanishingIdeal (.closure (g '' ((⊤ : TopologicalSpace.Closeds Y) : Set Y))) := by
      have hbot : (⊥ : Y.IdealSheafData) = Scheme.IdealSheafData.vanishingIdeal ⊤ := by
        rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
      rw [← Scheme.IdealSheafData.map_vanishingIdeal, ← hbot, Scheme.IdealSheafData.map_bot]
    rw [hker]
    refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
    change closure (g '' Set.univ) ⊆ Z
    rw [Set.image_univ]
    exact Z.isClosed.closure_subset_iff.mpr hg)

/-- Every scheme of finite type over a field `k` (`LocallyOfFiniteType` and `QuasiCompact`)
has a Noetherian underlying topological space (`TopologicalSpace.NoetherianSpace X`). -/
theorem noetherianSpace_of_locallyOfFiniteType_over_field {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec ↧k) [LocallyOfFiniteType f] [QuasiCompact f] :
    TopologicalSpace.NoetherianSpace X := by
  have : IsLocallyNoetherian (Spec ↧k) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hcomp : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := fun x _ => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨s, hs⟩ := hcomp.isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => (U.1 : Set X)) (fun U => U.1.2) hcov
  rw [TopologicalSpace.noetherianSpace_iff_opens]
  intro V
  have hV : (V : Set X) = ⋃ U ∈ s, ((V : Set X) ∩ (U.1 : Set X)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx => by
      obtain ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact ⟨U, hUs, hx, hxU⟩,
      fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hV]
  refine s.isCompact_biUnion fun U _ => ?_
  have hnoeth : TopologicalSpace.NoetherianSpace U.1 := by
    have := IsLocallyNoetherian.component_noetherian U
    exact noetherianSpace_of_isAffineOpen U.1 U.2
  exact (TopologicalSpace.noetherianSpace_set_iff _).mp hnoeth _ Set.inter_subset_right

end ProperVarietiesAndProj

end GroupScheme

end AlgebraicGeometry
