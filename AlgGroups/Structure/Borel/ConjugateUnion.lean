/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.ProjectiveQuotient

/-!
# The union of the conjugates of a Borel subgroup is closed

* `forall_exists_projFixed_of_basicOpen`: a fixed-point condition on a closed projective orbit which holds on a nonempty open subset of `G(k)` holds
  everywhere.
* `forall_exists_conj_mem_borel_of_basicOpen`: if the conjugates of a Borel subgroup cover a nonempty open subset, then they cover `G(k)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section CoveringTheoremAndSemisimpleInTorus

open scoped HomogeneousIdeal

attribute [local instance] instGradedAlgebraMvPolynomialHomogeneous

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Closedness of `⋃_{h ∈ G(k)} h B(k) h⁻¹` via `ℙ^N_A ⟶ Spec A` -/

omit [IsAlgClosed k] in
/-- Any nonempty closed subset of a Noetherian `T₀` topological space (e.g. a Noetherian scheme)
contains a closed point. -/
lemma exists_closedPoint_mem_of_isClosed_nonempty {X : Type u} [TopologicalSpace X]
    [T0Space X] [TopologicalSpace.NoetherianSpace X]
    {C : Set X} (hC_cl : IsClosed C) (hC_ne : C.Nonempty) :
    ∃ x₀ ∈ C, IsClosed ({x₀} : Set X) := by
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

omit [IsAlgClosed k] in
/-- Scaling a nonzero vector `v` by a nonzero scalar `c ∈ kˣ` leaves the scheme morphism
`projPoint k N v hv : Spec ↧k ⟶ projSpace k N` unchanged. -/
lemma projPoint_smul {N : ℕ} (c : k) (hc : c ≠ 0) (v : Fin (N + 1) → k) (hv : v ≠ 0)
    (hcv : c • v ≠ 0 := smul_ne_zero hc hv) :
    projPoint k N (c • v) hcv = projPoint k N v hv := by
  let Mc : Matrix.GeneralLinearGroup (Fin 1) k :=
    ⟨Matrix.of fun _ _ => c, Matrix.of fun _ _ => c⁻¹,
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hc],
      by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, inv_mul_cancel₀ hc]⟩
  have hsc_id : projSpaceAct (k := k) Mc = 𝟙 (projSpace k 0) := by
    have hspec : projSpaceAct (k := k) Mc ≫ projSpaceToSpec k 0 = 𝟙 (projSpace k 0) ≫ projSpaceToSpec k 0 := by
      rw [projSpaceAct_toSpec, Category.id_comp]
    exact (cancel_mono (projSpaceToSpec k 0)).mp hspec
  have hvec_comp : (projActGradedHom Mc).comp (projVecGradedHom (k := k) v) =
      projVecGradedHom (k := k) (c • v) := by
    apply GradedRingHom.ext; intro p
    rw [GradedRingHom.comp_apply, projActGradedHom_apply, projVecGradedHom_apply, projVecGradedHom_apply]
    induction p using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      congr 1
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        Pi.smul_apply, smul_eq_mul, Mc, Matrix.of_apply]
      rw [Fin.sum_univ_one]
      ring
  have hv_span : Ideal.span (Set.range v) = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    rw [Ideal.eq_top_iff_one, show (1 : k) = (v i)⁻¹ * v i from (inv_mul_cancel₀ hi).symm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hcv_span : Ideal.span (Set.range (c • v)) = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, (c • v) i ≠ 0 := by by_contra h; push Not at h; exact hcv (funext h)
    rw [Ideal.eq_top_iff_one, show (1 : k) = ((c • v) i)⁻¹ * (c • v) i from (inv_mul_cancel₀ hi).symm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [projPoint, projPoint, projSpaceMorOfVec, projSpaceMorOfVec]
  congr 1
  have h1 : projSpaceAct (k := k) Mc ≫
      Proj.map (projVecGradedHom (k := k) v) (projVecGradedHom_irrelevant (k := k) v hv_span) =
      Proj.map (projVecGradedHom (k := k) (c • v)) (projVecGradedHom_irrelevant (k := k) (c • v) hcv_span) := by
    rw [projSpaceAct, ← Proj.map_comp]
    exact projMap_congr hvec_comp _ _
  rw [hsc_id, Category.id_comp] at h1
  exact h1.symm

omit [IsAlgClosed k] in
/-- For any commutative ring `R`, point `z ∈ ℙ^N_R`, and element `a ∈ R` lying in the image prime
`(projSpaceToSpec R N z).asIdeal`, the constant polynomial `C a` lies in `z.asHomogeneousIdeal`. -/
lemma mem_homogIdeal_C_of_mem_projSpaceToSpec {R : Type u} [CommRing R] {N : ℕ}
    (z : projSpace R N) {a : R} (ha : a ∈ ((projSpaceToSpec R N).base z).asIdeal) :
    (MvPolynomial.C a : MvPolynomial (Fin (N + 1)) R) ∈ z.asHomogeneousIdeal.toIdeal := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∉ z.asHomogeneousIdeal.toIdeal := by
    by_contra hall; push Not at hall
    apply z.not_irrelevant_le
    change ((MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)₊).toIdeal ≤ _
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd p hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun mon hmon => ?_
    have hdeg : ∑ j : Fin (N + 1), mon j = d := by
      rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
    obtain ⟨j, hj⟩ : ∃ j : Fin (N + 1), 0 < mon j := by
      by_contra h0; push Not at h0
      have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => Nat.eq_zero_of_le_zero (h0 j)
      omega
    have hmon_eq : mon = (mon - Finsupp.single j 1) + Finsupp.single j 1 := by
      ext l; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hlj
      · subst hlj; omega
      · simp
    have hfact : MvPolynomial.monomial mon (p.coeff mon) =
        MvPolynomial.monomial (mon - Finsupp.single j 1) (p.coeff mon) * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hmon_eq]
    rw [hfact]
    exact Ideal.mul_mem_left _ _ (hall j)
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := MvPolynomial.isHomogeneous_X R i
  have hz_mem : z ∈ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) :
      Set (projSpace R N)) := hi
  have hrange := Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X i) hXi zero_lt_one
  let awayInc := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) hXi zero_lt_one
  have hz_range : z ∈ Set.range awayInc.base := by
    change z ∈ (awayInc.opensRange : Set (projSpace R N))
    rw [hrange]; exact hz_mem
  obtain ⟨w, hw⟩ := hz_range
  have hcomp_π : awayInc ≫ projSpaceToSpec R N =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (Submonoid.powers (MvPolynomial.X i))).comp (projZeroEquiv R (Fin (N + 1))).toRingHom)) := by
    dsimp only [awayInc]
    rw [projSpaceToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  have hfrom0_mem : HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a) ∈ w.asIdeal := by
    rw [← hw] at ha
    have hpt := congrArg (fun φ : _ ⟶ Spec ↧R => φ.base w) hcomp_π
    change (projSpaceToSpec R N).base (awayInc.base w) = _ at hpt
    rw [hpt] at ha
    exact ha
  have hCaX : (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) a).mul (MvPolynomial.isHomogeneous_X R i)
  have hiso_eq : HomogeneousLocalization.Away.isLocalizationElem hXi hCaX =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
    have hR : (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (Submonoid.powers (MvPolynomial.X i)) (projZeroEquiv R (Fin (N + 1)) a)).val =
        Localization.mk (S := Submonoid.powers (MvPolynomial.X i)) (MvPolynomial.C a) 1 := rfl
    rw [hR, pow_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [mul_comm]
  have hpre : awayInc ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i) =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hXi hCaX) :=
    Proj.awayι_preimage_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      hXi zero_lt_one hCaX zero_lt_one
  have hCaX_mem : (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈ z.asHomogeneousIdeal.toIdeal := by
    by_contra hnot_CX
    have hw_CX : w ∈ awayInc ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i) := by
      change awayInc.base w ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.C a * MvPolynomial.X i)
      rw [hw]; exact hnot_CX
    rw [hpre, hiso_eq] at hw_CX
    exact hw_CX hfrom0_mem
  exact (z.isPrime.mem_or_mem hCaX_mem).resolve_right hi

omit [IsAlgClosed k] in
/-- Graded ring homomorphism `R[X₀,...,X_N] →+*ᵍ S[X₀,...,X_N]` induced by a ring homomorphism `ψ : R →+* S`. -/
noncomputable def mvPolyMapGradedHom {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S where
  toRingHom := MvPolynomial.map ψ
  map_mem := fun {d} p hp => by
    change (MvPolynomial.map ψ p).IsHomogeneous d
    intro mon hmon
    rw [MvPolynomial.coeff_map] at hmon
    exact hp fun h0 => hmon (by rw [h0, map_zero])

omit [IsAlgClosed k] in
lemma mvPolyMapGradedHom_irrelevant {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)₊ ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)₊.map (mvPolyMapGradedHom N ψ) := by
  change ((MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)₊).toIdeal ≤ _
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd p hp
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun mon hmon => ?_
  have hdeg : ∑ i : Fin (N + 1), mon i = d := by
    rw [← weight_one_eq_sum]; exact hp (MvPolynomial.mem_support_iff.mp hmon)
  have hex : ∃ i : Fin (N + 1), 0 < mon i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin (N + 1), mon i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hmon_eq : mon = (mon - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  have hfact : MvPolynomial.monomial mon (p.coeff mon) =
      MvPolynomial.monomial (mon - Finsupp.single i 1) (p.coeff mon) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hmon_eq]
  rw [hfact]
  refine Ideal.mul_mem_left _ _ ?_
  have hX : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) S) =
      mvPolyMapGradedHom N ψ (MvPolynomial.X i) := (MvPolynomial.map_X ψ i).symm
  rw [hX]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one
    (MvPolynomial.isHomogeneous_X R i))

omit [IsAlgClosed k] in
/-- Base-change morphism `ℙ^N_S ⟶ ℙ^N_R` induced by a ring homomorphism `ψ : R →+* S`. -/
noncomputable def projSpaceBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    projSpace S N ⟶ projSpace R N :=
  Proj.map (mvPolyMapGradedHom N ψ) (mvPolyMapGradedHom_irrelevant N ψ)

omit [IsAlgClosed k] in
lemma projSpaceBaseChange_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (N : ℕ) (ψ₁ : R →+* S) (ψ₂ : S →+* T) :
    projSpaceBaseChange N (ψ₂.comp ψ₁) = projSpaceBaseChange N ψ₂ ≫ projSpaceBaseChange N ψ₁ := by
  rw [projSpaceBaseChange, projSpaceBaseChange, projSpaceBaseChange, ← Proj.map_comp]
  refine projMap_congr ?_ _ _
  apply GradedRingHom.ext; intro p
  exact (MvPolynomial.map_map ψ₁ ψ₂ p).symm

omit [IsAlgClosed k] in
lemma projSpaceBaseChange_id {R : Type u} [CommRing R] (N : ℕ) :
    projSpaceBaseChange N (RingHom.id R) = 𝟙 (projSpace R N) := by
  rw [projSpaceBaseChange]
  have h1 : mvPolyMapGradedHom N (RingHom.id R) = GradedRingHom.id _ := by
    apply GradedRingHom.ext; intro p; exact MvPolynomial.map_id p
  rw [projMap_congr h1 _ (by simp), Proj.map_id]

omit [IsAlgClosed k] in
lemma projSpaceBaseChange_toSpec {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    projSpaceBaseChange N ψ ≫ projSpaceToSpec R N =
      projSpaceToSpec S N ≫ Spec.map (CommRingCat.ofHom ψ) := by
  rw [projSpaceBaseChange, projSpaceToSpec, projSpaceToSpec, projMap_comp_toSpecZero_assoc,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro r; apply Subtype.ext
  change MvPolynomial.map ψ (MvPolynomial.C r) = MvPolynomial.C (ψ r)
  exact MvPolynomial.map_C ψ r

omit [IsAlgClosed k] in
lemma projSpaceBaseChange_projSpaceAct {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) (M : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    projSpaceBaseChange N ψ ≫ projSpaceAct M =
      projSpaceAct (Matrix.GeneralLinearGroup.map ψ M) ≫ projSpaceBaseChange N ψ := by
  rw [projSpaceBaseChange, projSpaceAct, projSpaceAct, ← Proj.map_comp, ← Proj.map_comp]
  refine projMap_congr ?_ _ _
  apply GradedRingHom.ext; intro p
  change MvPolynomial.map ψ (projActGradedHom M p) =
    projActGradedHom (Matrix.GeneralLinearGroup.map ψ M) (MvPolynomial.map ψ p)
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [projActGradedHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.map_X]
    congr 1
    simp only [projActGradedHom_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X]
    rfl

/-- **Closedness of a projective fixed-point condition.** Let `ρ_X` be a representation of the
connected group `G = Spec A` on `k^m` with a closed projective orbit `G · [u₀]`, and let
`M_ρ ∈ GL_m(A)` be any family of matrices parametrised by `G`. If for all `g` in a nonempty basic
open set `D(f_nz)` of `G(k)` the matrix `M_ρ(g)` fixes some point `[ρ_X(h) u₀]` of the orbit, then
this holds for every `g ∈ G(k)`. -/
lemma forall_exists_projFixed_of_basicOpen {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (hm : 0 < m) (ρ_X : Comodule k A (Fin m → k)) (u₀ : Fin m → k) (hu₀_ne : u₀ ≠ 0)
    (hOX_cl : IsProjectiveClosed
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ })
    (M_ρ : Matrix.GeneralLinearGroup (Fin m) A)
    {f_nz : A} (hf_nz : f_nz ≠ 0)
    (hopen : ∀ g : WithConv (A →ₐ[k] k), g.ofConv f_nz ≠ 0 →
      ∃ (h : WithConv (A →ₐ[k] k)) (d : k), d ≠ 0 ∧
        (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ).1.mulVec (ρ_X.toAutHom h u₀) =
          d • ρ_X.toAutHom h u₀) :
    ∀ g : WithConv (A →ₐ[k] k), ∃ (h : WithConv (A →ₐ[k] k)) (d : k), d ≠ 0 ∧
        (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ).1.mulVec (ρ_X.toAutHom h u₀) =
          d • ρ_X.toAutHom h u₀ := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  let O_X : Set (Fin (N + 1) → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ }
  let P_A : Scheme.{u} := projSpace A N
  let π_A : P_A ⟶ Spec ↧A := projSpaceToSpec A N
  have _ : IsProper π_A := inferInstance
  have _ : IsSeparated π_A := inferInstance
  have _ : UniversallyClosed π_A := inferInstance
  let f₁ : P_A ⟶ P_A := projSpaceAct (k := A) M_ρ
  have hf₁_spec : f₁ ≫ π_A = π_A := projSpaceAct_toSpec M_ρ
  let pairMor : P_A ⟶ pullback π_A π_A := pullback.lift f₁ (𝟙 P_A) (by rw [hf₁_spec, Category.id_comp])
  let diagMor : P_A ⟶ pullback π_A π_A := pullback.diagonal π_A
  have _ : IsClosedImmersion diagMor := inferInstance
  let eqMor : pullback pairMor diagMor ⟶ P_A := pullback.fst pairMor diagMor
  have _ : IsClosedImmersion eqMor := inferInstance
  have hE_cl : IsClosed (Set.range eqMor.base) := eqMor.isClosedEmbedding.isClosed_range
  have heq_comp : eqMor ≫ f₁ = eqMor := by
    have h1 : eqMor ≫ pairMor = pullback.snd pairMor diagMor ≫ diagMor := pullback.condition
    have hf : eqMor ≫ f₁ = pullback.snd pairMor diagMor := by
      have := congrArg (· ≫ pullback.fst π_A π_A) h1
      simp only [Category.assoc, pairMor, diagMor, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id] at this
      exact this
    have hs : eqMor = pullback.snd pairMor diagMor := by
      have := congrArg (· ≫ pullback.snd π_A π_A) h1
      simp only [Category.assoc, pairMor, diagMor, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id] at this
      exact this
    exact hf.trans hs.symm
  have hmem_E_of_eq : ∀ {Y : Scheme.{u}} (α : Y ⟶ P_A), α ≫ f₁ = α →
      ∀ y : Y, α.base y ∈ Set.range eqMor.base := fun {Y} α hα y => by
    have hpd : α ≫ pairMor = α ≫ diagMor := by
      apply pullback.hom_ext
      · simp [pairMor, diagMor, hα]
      · simp [pairMor, diagMor]
    let l : Y ⟶ pullback pairMor diagMor := pullback.lift α α hpd
    refine ⟨l.base y, ?_⟩
    change (l ≫ eqMor).base y = α.base y
    simp [l, eqMor]
  -- Step 3: Base change `P_A ⟶ ℙ^N_k` and fiber embeddings `φ_g : ℙ^N_k ⟶ P_A`.
  let baseChange : P_A ⟶ projSpace k N := projSpaceBaseChange N (algebraMap k A)
  let φ_of : WithConv (A →ₐ[k] k) → (projSpace k N ⟶ P_A) := fun g =>
    projSpaceBaseChange N g.ofConv.toRingHom
  have hφ_bc : ∀ g : WithConv (A →ₐ[k] k), φ_of g ≫ baseChange = 𝟙 (projSpace k N) := fun g => by
    rw [← projSpaceBaseChange_comp]
    have hcomp : g.ofConv.toRingHom.comp (algebraMap k A) = RingHom.id k := by
      ext c; exact g.ofConv.commutes c
    rw [hcomp, projSpaceBaseChange_id]
  have hφ_spec : ∀ g : WithConv (A →ₐ[k] k),
      φ_of g ≫ π_A = projSpaceToSpec k N ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
    fun g => projSpaceBaseChange_toSpec N g.ofConv.toRingHom
  have hφ_f₁ : ∀ g : WithConv (A →ₐ[k] k),
      φ_of g ≫ f₁ = projSpaceAct (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ) ≫ φ_of g :=
    fun g => projSpaceBaseChange_projSpaceAct N g.ofConv.toRingHom M_ρ
  have hfiber_id : ∀ (g : WithConv (A →ₐ[k] k)) (z : P_A),
      π_A.base z = (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) →
      z = (φ_of g).base (baseChange.base z) := by
    intro g z hz
    have hC_mem : ∀ a : A, g.ofConv a = 0 →
        MvPolynomial.C a ∈ z.asHomogeneousIdeal.toIdeal := by
      intro a ha
      have ha_ker : a ∈ (π_A.base z).asIdeal := by
        rw [hz]
        change g.ofConv a ∈ (IsLocalRing.closedPoint k).asIdeal
        rw [ha]; exact Ideal.zero_mem _
      exact mem_homogIdeal_C_of_mem_projSpaceToSpec z ha_ker
    have hdiff_mem : ∀ p : MvPolynomial (Fin (N + 1)) A,
        p - MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) ∈
          z.asHomogeneousIdeal.toIdeal := by
      intro p
      have heq : p - MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) =
          ∑ mon ∈ p.support,
            MvPolynomial.C (p.coeff mon - algebraMap k A (g.ofConv (p.coeff mon))) *
              MvPolynomial.monomial mon 1 := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun mon _ => ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial,
          mul_one, ← map_sub (MvPolynomial.monomial mon)]
        rfl
      rw [heq]
      refine Ideal.sum_mem _ fun mon _ => Ideal.mul_mem_right _ _ (hC_mem _ ?_)
      simp [map_sub, AlgHom.commutes]
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    ext p
    have hsub := hdiff_mem p
    change p ∈ z.asHomogeneousIdeal.toIdeal ↔
      MvPolynomial.map (algebraMap k A) (MvPolynomial.map g.ofConv.toRingHom p) ∈
        z.asHomogeneousIdeal.toIdeal
    constructor
    · intro hp
      have := Ideal.sub_mem _ hp hsub
      simpa using this
    · intro hp
      have := Ideal.add_mem _ hsub hp
      simpa using this
  -- Step 4: Project `E ∩ baseChange⁻¹(Z_cl)` down to `Spec ↧A`, yielding a closed subset `S`.
  let orb : Spec ↧A ⟶ projSpace k N := projSpaceOrbit ρ_X u₀ hu₀_ne
  let Z_cl : Set (projSpace k N) := closure (Set.range orb.base)
  let S : Set (Spec ↧A) := π_A.base '' (Set.range eqMor.base ∩ baseChange.base ⁻¹' Z_cl)
  have hS_cl : IsClosed S :=
    π_A.isClosedMap _ (hE_cl.inter (isClosed_closure.preimage baseChange.continuous))
  have hdir1 : ∀ g : WithConv (A →ₐ[k] k),
      (∃ (h : WithConv (A →ₐ[k] k)) (d : k), d ≠ 0 ∧
        (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ).1.mulVec (ρ_X.toAutHom h u₀) =
          d • ρ_X.toAutHom h u₀) →
      (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S := by
    rintro g ⟨h, c, hc, hMv_eq⟩
    let v : Fin (N + 1) → k := ρ_X.toAutHom h u₀
    have hv_ne : v ≠ 0 :=
      fun h0 => hu₀_ne ((ρ_X.toAutHom h).injective (h0.trans (map_zero _).symm))
    let M_g : Matrix.GeneralLinearGroup (Fin (N + 1)) k :=
      Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ
    have hMv_eq : M_g.1.mulVec v = c • v := hMv_eq
    have hpt_fix : projPoint k N v hv_ne ≫ projSpaceAct M_g = projPoint k N v hv_ne := by
      rw [projPoint_comp_projSpaceAct (hMv := by rw [hMv_eq]; exact smul_ne_zero hc hv_ne)]
      have hcongr : ∀ {w₁ w₂ : Fin (N + 1) → k} (hEq : w₁ = w₂) (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0),
          projPoint k N w₁ h1 = projPoint k N w₂ h2 := by rintro w _ rfl _ _; rfl
      rw [hcongr hMv_eq _ (smul_ne_zero hc hv_ne), projPoint_smul c hc v hv_ne]
    let α : Spec ↧k ⟶ P_A := projPoint k N v hv_ne ≫ φ_of g
    have hα_fix : α ≫ f₁ = α := by
      dsimp only [α]
      rw [Category.assoc, hφ_f₁ g, ← Category.assoc, hpt_fix]
    refine ⟨α.base (IsLocalRing.closedPoint k), ⟨hmem_E_of_eq α hα_fix _, ?_⟩, ?_⟩
    · change baseChange.base (α.base (IsLocalRing.closedPoint k)) ∈ Z_cl
      have hbc_α : α ≫ baseChange = projPoint k N v hv_ne := by
        dsimp only [α]; rw [Category.assoc, hφ_bc g, Category.comp_id]
      have hpt_eq : baseChange.base (α.base (IsLocalRing.closedPoint k)) =
          (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) := by
        change (α ≫ baseChange).base _ = _; rw [hbc_α]
      rw [hpt_eq]
      have horb_h := projSpaceOrbit_kPoint ρ_X u₀ hu₀_ne h hv_ne
      have hpt_orb : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) =
          orb.base ((Spec.map (CommRingCat.ofHom h.ofConv.toRingHom)).base (IsLocalRing.closedPoint k)) := by
        change _ = (Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ orb).base _
        rw [horb_h]
      rw [hpt_orb]
      exact subset_closure ⟨_, rfl⟩
    · change (α ≫ π_A).base (IsLocalRing.closedPoint k) = _
      have hπ_α : α ≫ π_A = Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := by
        dsimp only [α]
        rw [Category.assoc, hφ_spec g, ← Category.assoc, projPoint, projSpaceMorOfVec_toSpec]
        have hid : algebraMap k k = RingHom.id k := rfl
        rw [hid, show CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) from rfl,
          Spec.map_id, Category.id_comp]
      rw [hπ_α]
  -- Step 6: Since `S` is closed and contains all `k`-points of `D(f_nz)`, every `k`-point lies in `S`.
  have hall_S : ∀ g : WithConv (A →ₐ[k] k),
      (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S := by
    intro g₀
    by_contra hnot
    have hopen_compl : IsOpen Sᶜ := hS_cl.isOpen_compl
    obtain ⟨_, ⟨a, rfl⟩, ha_g₀, ha_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hnot hopen_compl
    have ha_ne : a ≠ 0 := by
      intro h0
      apply ha_g₀
      rw [h0]
      exact Ideal.zero_mem _
    have haf_ne : a * f_nz ≠ 0 := mul_ne_zero ha_ne hf_nz
    obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[k] k, φ (a * f_nz) ≠ 0 := by
      by_contra hall; push Not at hall
      exact haf_ne (isNilpotent_of_forall_algHom_eq_zero (k := k) hall).eq_zero
    rw [map_mul] at hφ
    let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv φ
    have h1 : (Spec.map (CommRingCat.ofHom g₁.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈ S :=
      hdir1 g₁ (hopen g₁ (right_ne_zero_of_mul hφ))
    have h2 : (Spec.map (CommRingCat.ofHom g₁.ofConv.toRingHom)).base (IsLocalRing.closedPoint k) ∈
        (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
      change g₁.ofConv a ∉ (IsLocalRing.closedPoint k).asIdeal
      intro hmem
      have h0 : g₁.ofConv a = 0 := by
        have hbot : (IsLocalRing.closedPoint k).asIdeal = ⊥ :=
          (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint k).isPrime.ne_top
        rw [hbot] at hmem
        exact Ideal.mem_bot.mp hmem
      exact left_ne_zero_of_mul hφ h0
    exact ha_sub h2 h1
  -- Step 7: Direction 2 — for any `g ∈ G(k)`, lift `p_g ∈ S` to a closed point `y₀ ∈ Z_cl` fixed by `M_g`.
  intro g
  obtain ⟨z, ⟨hz_E, hz_Z⟩, hz_π⟩ := hall_S g
  have hz_eq : z = (φ_of g).base (baseChange.base z) := hfiber_id g z hz_π
  let y : projSpace k N := baseChange.base z
  have _ : TopologicalSpace.NoetherianSpace (projSpace k N) :=
    noetherianSpace_of_locallyOfFiniteType_over_field (projSpaceToSpec k N)
  obtain ⟨y₀, hy₀_mem, hy₀_cl⟩ :=
    exists_closedPoint_mem_of_isClosed_nonempty isClosed_closure ⟨y, subset_closure (Set.mem_singleton y)⟩
  have hy₀_Z : y₀ ∈ Z_cl :=
    (isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz_Z)) hy₀_mem
  have hφy₀_E : (φ_of g).base y₀ ∈ Set.range eqMor.base := by
    have hsub : closure {(φ_of g).base y} ⊆ Set.range eqMor.base :=
      hE_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (hz_eq ▸ hz_E))
    have hsub2 := image_closure_subset_closure_image (φ_of g).continuous ⟨y₀, hy₀_mem, rfl⟩
    rw [Set.image_singleton] at hsub2
    exact hsub hsub2
  have hf₁_fix : f₁.base ((φ_of g).base y₀) = (φ_of g).base y₀ := by
    obtain ⟨w, hw⟩ := hφy₀_E
    rw [← hw]
    change (eqMor ≫ f₁).base w = eqMor.base w
    rw [heq_comp]
  let M_g : Matrix.GeneralLinearGroup (Fin (N + 1)) k :=
    Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ
  have hMg_fix : (projSpaceAct M_g).base y₀ = y₀ := by
    have h1 := congrArg baseChange.base hf₁_fix
    have hL : baseChange.base (f₁.base ((φ_of g).base y₀)) = (projSpaceAct M_g).base y₀ := by
      change (φ_of g ≫ f₁ ≫ baseChange).base y₀ = _
      rw [← Category.assoc, hφ_f₁ g, Category.assoc, hφ_bc g, Category.comp_id]
    have hR : baseChange.base ((φ_of g).base y₀) = y₀ := by
      change (φ_of g ≫ baseChange).base y₀ = _
      rw [hφ_bc g]; rfl
    exact hL.symm.trans (h1.trans hR)
  obtain ⟨v, hv_ne, hv_eq⟩ := projSpace_closedPoint_eq_projPoint y₀ hy₀_cl
  have hv_cl : (projPoint k N v hv_ne).base (IsLocalRing.closedPoint k) ∈ Z_cl := hv_eq ▸ hy₀_Z
  have hv_O : v ∈ O_X := mem_of_projPoint_mem_closure_projSpaceOrbit ρ_X u₀ hu₀_ne hOX_cl
    (fun h => ⟨1, h, one_ne_zero, by simp⟩) hv_ne hv_cl
  obtain ⟨c, h, hc, rfl⟩ := hv_O
  have hMv_ne : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) ≠ 0 := by
    intro h0
    have := congrArg (M_g⁻¹.1.mulVec) h0
    rw [Matrix.mulVec_mulVec] at this
    have hinv : M_g⁻¹.1 * M_g.1 = 1 := by
      change (M_g⁻¹ * M_g).1 = 1; rw [inv_mul_cancel]; rfl
    rw [hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv_ne this
  have hpt_eq : (projPoint k N (M_g.1.mulVec (c • ρ_X.toAutHom h u₀)) hMv_ne).base (IsLocalRing.closedPoint k) =
      (projPoint k N (c • ρ_X.toAutHom h u₀) hv_ne).base (IsLocalRing.closedPoint k) := by
    rw [← hv_eq]
    have h1 := projPoint_comp_projSpaceAct (k := k) M_g (c • ρ_X.toAutHom h u₀) hv_ne hMv_ne
    have h2 : (projPoint k N (M_g.1.mulVec (c • ρ_X.toAutHom h u₀)) hMv_ne).base (IsLocalRing.closedPoint k) =
        (projSpaceAct M_g).base ((projPoint k N (c • ρ_X.toAutHom h u₀) hv_ne).base (IsLocalRing.closedPoint k)) := by
      rw [← h1]; rfl
    rw [h2, ← hv_eq, hMg_fix]
  obtain ⟨d, hd_eq⟩ := (projPoint_base_eq_iff _ _ _ _).mp hpt_eq
  have hd_eq' : M_g.1.mulVec (c • ρ_X.toAutHom h u₀) = (d : k) • (c • ρ_X.toAutHom h u₀) :=
    hd_eq
  refine ⟨h, (d : k), d.ne_zero, ?_⟩
  rw [Matrix.mulVec_smul, smul_comm (d : k) c] at hd_eq'
  have := congrArg (fun x => c⁻¹ • x) hd_eq'
  simp only [inv_smul_smul₀ hc] at this
  exact this

/-- **Closedness of the Union of Conjugates of a Borel Subgroup**: if `I_B` is a Borel subgroup of
a connected linear algebraic group `G = Spec A` over `k = k̄`, and `⋃_{h ∈ G(k)} h B(k) h⁻¹`
contains every `k`-point of some nonempty basic open `D(f_nz)` (`f_nz ≠ 0`), then every
`g ∈ G(k)` is conjugate into `B(k)`. -/
lemma forall_exists_conj_mem_borel_of_basicOpen {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    {f_nz : A} (hf_nz : f_nz ≠ 0)
    (hopen : ∀ g : WithConv (A →ₐ[k] k), g.ofConv f_nz ≠ 0 →
      ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h)) :
    ∀ g : WithConv (A →ₐ[k] k), ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h) := by
  classical
  have _ : I_B.IsHopfIdeal k := hB.1
  -- Step 1: Build `(N, ρ_X, u₀)` with `B = Stab_G([u₀])` and closed projective orbit `O_X ⊆ ℙ^N_k`.
  obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hstab₁ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀ := fun g => by
    rw [hchevk g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom g w₀ = c • w₀
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      intro hc0; rw [hc0, zero_smul] at hc
      exact hw₀_ne ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
    · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, hstab_raw, hO_raw_cl⟩ :=
    exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀_ne hstab₁
  let M_dim : ℕ := mF * (N₁ + 1)
  have hM_pos : 0 < M_dim := Nat.mul_pos hmF (Nat.succ_pos _)
  let N : ℕ := M_dim - 1
  have hN1 : N + 1 = M_dim := Nat.sub_add_cancel hM_pos
  let ρ_raw := tensorComoduleFin ρF ρ₁
  let u_raw := tensorVecFin v₀ w₀
  let ρ_X : Comodule k A (Fin (N + 1) → k) :=
    comoduleOfMatrix
      (Matrix.of fun p q => ρ_raw.matrixCoeff (Pi.basisFun k (Fin M_dim)) (finCongr hN1 p) (finCongr hN1 q))
      (fun p q => by dsimp only [Matrix.of_apply]; rw [ρ_raw.counit_matrixCoeff]; simp [Matrix.one_apply])
      (fun p q => by
        dsimp only [Matrix.of_apply]; rw [ρ_raw.comul_matrixCoeff]
        exact (Equiv.sum_comp (finCongr hN1) _).symm)
  let u₀ : Fin (N + 1) → k := fun p => u_raw (finCongr hN1 p)
  have hu₀_ne : u₀ ≠ 0 := fun h => tensorVecFin_ne_zero hv₀_ne hw₀_ne
    (funext fun q => by simpa [u₀] using congrFun h (finCongr hN1.symm q))
  have hact_X : ∀ (g : WithConv (A →ₐ[k] k)) (p : Fin (N + 1)),
      (ρ_X.toAutHom g u₀) p = (ρ_raw.toAutHom g u_raw) (finCongr hN1 p) := fun g p => by
    rw [comoduleOfMatrix_toAutHom_apply]
    simp only [Matrix.of_apply, u₀]
    rw [Equiv.sum_comp (finCongr hN1)
      (fun l => g.ofConv (ρ_raw.matrixCoeff (Pi.basisFun k (Fin M_dim)) (finCongr hN1 p) l) * u_raw l)]
    have := eval_orbitCoord ρ_raw u_raw g (finCongr hN1 p)
    simpa [orbitCoord, map_sum, map_mul, AlgHom.commutes] using this
  have hstab_X : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ_X u₀ := fun g => by
    rw [hstab_raw g]
    change (∃ c : k, c ≠ 0 ∧ ρ_raw.toAutHom g u_raw = c • u_raw) ↔
      (∃ c : k, c ≠ 0 ∧ ρ_X.toAutHom g u₀ = c • u₀)
    constructor
    · rintro ⟨c, hc, hEq⟩
      refine ⟨c, hc, funext fun p => ?_⟩
      rw [hact_X g p, hEq]; rfl
    · rintro ⟨c, hc, hEq⟩
      refine ⟨c, hc, funext fun q => ?_⟩
      have := congrFun hEq (finCongr hN1.symm q)
      rw [hact_X] at this
      have hq : finCongr hN1 (finCongr hN1.symm q) = q := Fin.ext rfl
      simpa [u₀, hq] using this
  let O_X : Set (Fin (N + 1) → k) :=
    { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ_X.toAutHom g u₀ }
  have hOX_cl : IsProjectiveClosed O_X := by
    obtain ⟨F, hF⟩ := hO_raw_cl.exists_polys
    let ren : MvPolynomial (Fin M_dim) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      MvPolynomial.rename (finCongr hN1.symm)
    refine ⟨⟨u₀, 1, 1, one_ne_zero, by simp⟩, ?_, ?_, ⟨ren '' F, ?_⟩⟩
    · rintro _ ⟨c, g, hc, rfl⟩ h0
      exact hu₀_ne ((ρ_X.toAutHom g).injective ((smul_eq_zero.mp h0).resolve_left hc |>.trans (map_zero _).symm))
    · rintro d hd _ ⟨c, g, hc, rfl⟩
      exact ⟨d * c, g, mul_ne_zero hd hc, by rw [smul_smul]⟩
    · intro u hu_ne
      let u' : Fin M_dim → k := fun q => u (finCongr hN1.symm q)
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
        rw [MvPolynomial.eval_rename]; exact hall f hf
      · intro hall f hf
        have h1 := hall (ren f) ⟨f, hf, rfl⟩
        rwa [MvPolynomial.eval_rename] at h1
  -- Step 2: the universal matrix `M_ρ ∈ GL_{N+1}(A)`.
  let mat : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun i j => ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j
  let mat_inv : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
    Matrix.of fun i j => HopfAlgebra.antipode k (mat i j)
  have hmul_inv : mat * mat_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.id_mul_antipode (R := k) (C := A))) (mat i j)
    have hL : (WithConv.toConv (LinearMap.id (R := k) (M := A)) *
        WithConv.toConv (HopfAlgebra.antipode k (A := A))).ofConv (mat i j) =
        ∑ l : Fin (N + 1), mat i l * mat_inv l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map LinearMap.id (HopfAlgebra.antipode k))
          (Coalgebra.comul (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j))) = _
      rw [ρ_X.comul_matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j)) = _
      rw [ρ_X.counit_matrixCoeff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact hL.symm.trans (h1.trans hR)
  have hinv_mul : mat_inv * mat = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.antipode_mul_id (R := k) (C := A))) (mat i j)
    have hL : (WithConv.toConv (HopfAlgebra.antipode k (A := A)) *
        WithConv.toConv (LinearMap.id (R := k) (M := A))).ofConv (mat i j) =
        ∑ l : Fin (N + 1), mat_inv i l * mat l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (Coalgebra.comul (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j))) = _
      rw [ρ_X.comul_matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ_X.matrixCoeff (Pi.basisFun k (Fin (N + 1))) i j)) = _
      rw [ρ_X.counit_matrixCoeff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact hL.symm.trans (h1.trans hR)
  let M_ρ : Matrix.GeneralLinearGroup (Fin (N + 1)) A := ⟨mat, mat_inv, hmul_inv, hinv_mul⟩
  have hM : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin (N + 1) → k),
      (Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M_ρ).1.mulVec v = ρ_X.toAutHom g v := by
    intro g v
    ext i
    have h1 := eval_orbitCoord ρ_X v g i
    simpa [Matrix.mulVec, dotProduct, M_ρ, mat, orbitCoord, map_sum, map_mul, AlgHom.commutes] using h1
  have hiff : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h) ↔
      ∃ d : k, d ≠ 0 ∧ ρ_X.toAutHom g (ρ_X.toAutHom h u₀) = d • ρ_X.toAutHom h u₀ := by
    intro g h
    have h1 : ∀ v, ρ_X.toAutHom h (ρ_X.toAutHom h⁻¹ v) = v := fun v => by
      have := LinearEquiv.congr_fun (map_mul ρ_X.toAutHom h h⁻¹) v
      rw [mul_inv_cancel, map_one] at this
      exact this.symm
    have h2 : ρ_X.toAutHom h (ρ_X.toAutHom (h⁻¹ * g * h) u₀) =
        ρ_X.toAutHom g (ρ_X.toAutHom h u₀) := by
      rw [show h⁻¹ * g * h = h⁻¹ * (g * h) by group, map_mul, map_mul]
      exact h1 _
    rw [hstab_X]
    change (∃ c : k, c ≠ 0 ∧ ρ_X.toAutHom (h⁻¹ * g * h) u₀ = c • u₀) ↔ _
    refine exists_congr fun d => and_congr_right fun _ => ?_
    rw [← h2, ← map_smul (ρ_X.toAutHom h) d u₀]
    exact (ρ_X.toAutHom h).injective.eq_iff.symm
  -- Step 3: the general result for a family of matrices.
  intro g
  obtain ⟨h, d, hd, hEq⟩ := forall_exists_projFixed_of_basicOpen (Nat.succ_pos N) ρ_X u₀ hu₀_ne
    hOX_cl M_ρ hf_nz (fun g hg => by
      obtain ⟨h, hh⟩ := hopen g hg
      obtain ⟨d, hd, hEq⟩ := (hiff g h).1 hh
      exact ⟨h, d, hd, by rw [hM]; exact hEq⟩) g
  rw [hM] at hEq
  exact ⟨h, (hiff g h).2 ⟨d, hd, hEq⟩⟩

end CoveringTheoremAndSemisimpleInTorus

end GroupScheme

end AlgebraicGeometry
