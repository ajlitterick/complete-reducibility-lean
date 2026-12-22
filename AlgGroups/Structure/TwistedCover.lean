import AlgGroups.Structure.BorelConjugacy

/-!
# A twisted covering theorem

Let `k` be an algebraically closed field and `G = Spec A` a connected linear algebraic group over
`k` (`A` a commutative Hopf algebra which is a domain of finite type). For a bialgebra
endomorphism `σ : A →ₐc[k] A` write `σ^*` for the induced endomorphism `g ↦ g ∘ σ` of `G(k)`
(`pullPts σ k`).

## Main results

Let `c` be a cocharacter of `G` such that `B = P_G(c)` is a Borel subgroup
(`IsBorelIdeal k A (dynamicParabolicIdeal k A c)`), and let `σ` fix `c`
(`(cocharAlg k c).comp σ = cocharAlg k c`). Suppose that for some `n ≥ 1` and some
`y ∈ L_G(c)(k)` the `n`-th iterate of `σ^*` is conjugation by `y` on `G(k)`.

* `exists_twisted_conj_mem_borel`: for every `x ∈ G(k)` there is `h ∈ G(k)` with
  `h⁻¹ x σ^*(h) ∈ B(k)`.
* `exists_conj_borel_stable_of_twist`: for every `z ∈ G(k)` there is `h ∈ G(k)` such that the
  map `τ : g ↦ z σ^*(g) z⁻¹` of `G(k)` satisfies `τ(g) ∈ h B(k) h⁻¹ ↔ g ∈ h B(k) h⁻¹` for all
  `g ∈ G(k)`.

These are a special case of R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer.
Math. Soc. 80 (1968), Theorem 7.2 (every surjective endomorphism of a linear algebraic group
fixes a Borel subgroup). We do not assume that `L_G(c)` is a torus, nor that `σ` is bijective on
`A`; only the hypotheses stated above are used.

## Outline of the proof

1. `exists_cocharPt_pow_mul_centralizer_trivial`: there is `s ∈ kˣ` such that `r = c(s)ⁿ y` has
   trivial centraliser in `U_G(-c)(k)`. (Conjugation by `y` is locally finite on `A` and commutes
   with the weight projections of `c`; only finitely many values of `s` are excluded.)
2. `exists_basicOpen_twisted_conj_mem_parSubgroup`: with `t = c(s)`, the morphism
   `U_G(-c) × L_G(c) × U_G(c) → G`, `(u, l, v) ↦ u l v (t σ^*(u) t⁻¹)⁻¹` has the single point
   `(1, 1, 1)` in its fibre over `1`, and source and target have the same dimension. By
   `injective_of_unique_fibre_of_pointHomogeneous` (Krull's height theorem, using that the source
   is homogeneous under translations) the morphism is dominant, so by Chevalley's theorem its image
   contains a nonempty basic open set. Hence the set of `x` that are `σ`-conjugate into `B(k)`
   contains a nonempty basic open set.
3. `forall_exists_projFixed_of_basicOpen`: a fixed-point condition on a closed orbit in projective
   space which holds on a nonempty open subset of `G(k)` holds everywhere (properness of
   projective space). This is applied to the closed orbit of `[v₀ ⊗ w₀ ⊗ w₀]` in
   `ℙ(V_F ⊗ V ⊗ V^σ)`, where `B` is the stabiliser of the line `[w₀]` in `V` and `V^σ` is the twist
   of `V` by `σ`, and to the family of involutions `v ⊗ a ⊗ b ↦ v ⊗ x b ⊗ x⁻¹ a`, `x ∈ G(k)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section TwistedProper

open scoped HomogeneousIdeal

attribute [local instance] instGradedAlgebraMvPolynomialHomogeneous

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private lemma weight_one_eq_sum {m : ℕ} (mon : Fin m →₀ ℕ) :
    Finsupp.weight (1 : Fin m → ℕ) mon = ∑ i : Fin m, mon i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp


/-! ### Piece 3D: Closedness of `⋃_{h ∈ G(k)} h B(k) h⁻¹` via `ℙ^N_A ⟶ Spec A` -/

omit [IsAlgClosed k] in
private lemma projMap_congr_aux {R S σ τ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    [CommRing S] [SetLike τ S] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (h : f = g) (hf : ℬ₊ ≤ 𝒜₊.map f) (hg : ℬ₊ ≤ 𝒜₊.map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

omit [IsAlgClosed k] in
/-- Any nonempty closed subset of a Noetherian `T₀` topological space (e.g. a Noetherian scheme)
contains a closed point. -/
private lemma exists_closedPoint_mem_of_isClosed_nonempty {X : Type u} [TopologicalSpace X]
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
/-- For any commutative ring `R`, point `z ∈ ℙ^N_R`, and element `a ∈ R` lying in the image prime
`(projSpaceToSpec R N z).asIdeal`, the constant polynomial `C a` lies in `z.asHomogeneousIdeal`. -/
private lemma mem_homogIdeal_C_of_mem_projSpaceToSpec {R : Type u} [CommRing R] {N : ℕ}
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
private noncomputable def mvPolyMapGradedHom {R S : Type u} [CommRing R] [CommRing S]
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
private lemma mvPolyMapGradedHom_irrelevant {R S : Type u} [CommRing R] [CommRing S]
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
private noncomputable def projSpaceBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) :
    projSpace S N ⟶ projSpace R N :=
  Proj.map (mvPolyMapGradedHom N ψ) (mvPolyMapGradedHom_irrelevant N ψ)

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (N : ℕ) (ψ₁ : R →+* S) (ψ₂ : S →+* T) :
    projSpaceBaseChange N (ψ₂.comp ψ₁) = projSpaceBaseChange N ψ₂ ≫ projSpaceBaseChange N ψ₁ := by
  rw [projSpaceBaseChange, projSpaceBaseChange, projSpaceBaseChange, ← Proj.map_comp]
  refine projMap_congr_aux ?_ _ _
  apply GradedRingHom.ext; intro p
  exact (MvPolynomial.map_map ψ₁ ψ₂ p).symm

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_id {R : Type u} [CommRing R] (N : ℕ) :
    projSpaceBaseChange N (RingHom.id R) = 𝟙 (projSpace R N) := by
  rw [projSpaceBaseChange]
  have h1 : mvPolyMapGradedHom N (RingHom.id R) = GradedRingHom.id _ := by
    apply GradedRingHom.ext; intro p; exact MvPolynomial.map_id p
  rw [projMap_congr_aux h1 _ (by simp), Proj.map_id]

omit [IsAlgClosed k] in
private lemma projSpaceBaseChange_toSpec {R S : Type u} [CommRing R] [CommRing S]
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
private lemma projSpaceBaseChange_projSpaceAct {R S : Type u} [CommRing R] [CommRing S]
    (N : ℕ) (ψ : R →+* S) (M : Matrix.GeneralLinearGroup (Fin (N + 1)) R) :
    projSpaceBaseChange N ψ ≫ projSpaceAct M =
      projSpaceAct (Matrix.GeneralLinearGroup.map ψ M) ≫ projSpaceBaseChange N ψ := by
  rw [projSpaceBaseChange, projSpaceAct, projSpaceAct, ← Proj.map_comp, ← Proj.map_comp]
  refine projMap_congr_aux ?_ _ _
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
this holds for every `g ∈ G(k)`. (The untwisted case is
`forall_exists_conj_mem_borel_of_basicOpen`.) -/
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
  -- Step 4: Project `E ∩ baseChange⁻¹(Z_cl)` down to `Spec ↧A`, yielding a CLOSED subset `S`.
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
  -- Step 6: Since `S` is closed and contains all `k`-points of `D(f_nz)`, EVERY `k`-point lies in `S`.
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

end TwistedProper

section TwistedDominance

variable {k : Type u} [Field k]

/-- A `k`-algebra `R` is *point-homogeneous* if its `k`-algebra automorphisms act transitively on
its `k`-points. -/
def PointHomogeneous (k R : Type u) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∀ x x' : R →ₐ[k] k, ∃ e : R ≃ₐ[k] R, x'.comp e.toAlgHom = x

/-- A commutative Hopf algebra is point-homogeneous (by left translations). -/
lemma pointHomogeneous_of_hopfAlgebra {H : Type u} [CommRing H] [HopfAlgebra k H] :
    PointHomogeneous k H := by
  intro x x'
  refine ⟨leftTransAlgEquiv (WithConv.toConv x * (WithConv.toConv x')⁻¹), ?_⟩
  have h := comp_leftTransAlgHom (WithConv.toConv x')
    (WithConv.toConv x * (WithConv.toConv x')⁻¹)
  rw [inv_mul_cancel_right] at h
  exact h

/-- A tensor product of point-homogeneous algebras is point-homogeneous. -/
lemma PointHomogeneous.tensorProduct {R₁ R₂ : Type u} [CommRing R₁] [Algebra k R₁]
    [CommRing R₂] [Algebra k R₂] (h₁ : PointHomogeneous k R₁) (h₂ : PointHomogeneous k R₂) :
    PointHomogeneous k (R₁ ⊗[k] R₂) := by
  intro x x'
  obtain ⟨e₁, he₁⟩ := h₁ (x.comp Algebra.TensorProduct.includeLeft)
    (x'.comp Algebra.TensorProduct.includeLeft)
  obtain ⟨e₂, he₂⟩ := h₂ (x.comp Algebra.TensorProduct.includeRight)
    (x'.comp Algebra.TensorProduct.includeRight)
  refine ⟨Algebra.TensorProduct.congr e₁ e₂, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro a b
  have ha : x' (e₁ a ⊗ₜ[k] 1) = x (a ⊗ₜ[k] 1) := AlgHom.congr_fun he₁ a
  have hb : x' (1 ⊗ₜ[k] e₂ b) = x (1 ⊗ₜ[k] b) := AlgHom.congr_fun he₂ b
  have hsplit : ∀ (z : R₁ ⊗[k] R₂ →ₐ[k] k) (a : R₁) (b : R₂),
      z (a ⊗ₜ[k] b) = z (a ⊗ₜ[k] 1) * z (1 ⊗ₜ[k] b) := fun z a b => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change x' (e₁ a ⊗ₜ[k] e₂ b) = x (a ⊗ₜ[k] b)
  rw [hsplit x', hsplit x, ha, hb]

variable [IsAlgClosed k]

/-- Every proper ideal of a finitely generated algebra over `k = k̄` is killed by a `k`-point. -/
lemma exists_algHom_kills_of_ne_top {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ x : R →ₐ[k] k, ∀ r ∈ I, x r = 0 := by
  have _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have _ : Algebra.FiniteType k (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  by_contra hno
  have hall : ∀ φ : (R ⧸ I) →ₐ[k] k, φ 1 = 0 := fun φ => by
    exfalso
    refine hno ⟨φ.comp (Ideal.Quotient.mkₐ k I), fun r hr => ?_⟩
    change φ (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  obtain ⟨n, hn⟩ := isNilpotent_of_forall_algHom_eq_zero (k := k) hall
  rw [one_pow] at hn
  exact one_ne_zero hn

/-- In a point-homogeneous finitely generated domain `R` over `k = k̄`, the maximal ideal of every
`k`-point has height `dim R`. -/
lemma height_ker_eq_algDim_of_pointHomogeneous {R : Type u} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (hhom : PointHomogeneous k R) (x₀ : R →ₐ[k] k) :
    (RingHom.ker x₀.toRingHom).height = (algDim R : ℕ∞) := by
  have hdim := ringKrullDim_eq_algDim (k := k) (A := R)
  have _ : FiniteRingKrullDim R := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hdim]
    refine ⟨?_, ?_⟩
    · exact (Nat.cast_nonneg (α := WithBot ℕ∞) (algDim R)).trans_lt' (WithBot.bot_lt_coe 0) |>.ne'
    · intro h
      have h' : ((algDim R : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
      exact ENat.natCast_ne_top _ (WithBot.coe_injective h')
  obtain ⟨M, hMmax, hMht⟩ := Ideal.exists_isMaximal_height (R := R)
  obtain ⟨x, hx⟩ := exists_algHom_kills_of_ne_top (k := k) M hMmax.ne_top
  have hM_eq : M = RingHom.ker x.toRingHom := by
    refine hMmax.eq_of_le ?_ (fun r hr => hx r hr)
    intro htop
    have h1 : (1 : R) ∈ RingHom.ker x.toRingHom := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker] at h1
    exact one_ne_zero ((map_one x).symm.trans h1)
  obtain ⟨e, he⟩ := hhom x x₀
  have hcomap : RingHom.ker x.toRingHom = Ideal.comap e.toRingEquiv (RingHom.ker x₀.toRingHom) := by
    ext r
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← he]
    rfl
  rw [hM_eq, hcomap, RingEquiv.height_comap, hdim] at hMht
  exact_mod_cast hMht

/-- **Injectivity from one finite fibre.** Let `ψ : A → R` be a homomorphism of finitely generated
domains over `k = k̄` with `dim A ≤ dim R`, where `R` is point-homogeneous. If some `k`-point `x₀`
of `R` is the only `k`-point in its fibre of `Spec R → Spec A`, then `ψ` is injective (i.e.
`Spec R → Spec A` is dominant). -/
theorem injective_of_unique_fibre_of_pointHomogeneous {A R : Type u}
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (ψ : A →ₐ[k] R) (hdim : algDim A ≤ algDim R) (hhom : PointHomogeneous k R)
    (x₀ : R →ₐ[k] k) (hfib : ∀ x : R →ₐ[k] k, x.comp ψ = x₀.comp ψ → x = x₀) :
    Function.Injective ψ := by
  classical
  have hinj_iff : Function.Injective ψ ↔ RingHom.ker ψ.toRingHom = ⊥ :=
    RingHom.injective_iff_ker_eq_bot ψ.toRingHom
  rw [hinj_iff]
  by_contra hK
  have hK_top : RingHom.ker ψ.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ RingHom.ker ψ.toRingHom := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker] at h1
    exact one_ne_zero ((map_one ψ).symm.trans h1)
  have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A) hK hK_top
  let A' := A ⧸ RingHom.ker ψ.toRingHom
  let ψ' : A' →ₐ[k] R := Ideal.kerLiftAlg ψ
  have hψ'_inj : Function.Injective ψ' := Ideal.kerLiftAlg_injective ψ
  have _ : IsDomain A' := Function.Injective.isDomain ψ'.toRingHom hψ'_inj
  have _ : Algebra.FiniteType k A' :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing k A'
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let y₀ : A' →ₐ[k] k := x₀.comp ψ'
  let n' : Ideal A' := RingHom.ker y₀.toRingHom
  have hy₀_surj : Function.Surjective y₀ := fun c => ⟨algebraMap k A' c, y₀.commutes c⟩
  have hn'_max : n'.IsMaximal := RingHom.ker_isMaximal_of_surjective y₀.toRingHom hy₀_surj
  have _ : n'.IsPrime := hn'_max.isPrime
  let m₀ : Ideal R := RingHom.ker x₀.toRingHom
  have hx₀_surj : Function.Surjective x₀ := fun c => ⟨algebraMap k R c, x₀.commutes c⟩
  have hm₀_max : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective x₀.toRingHom hx₀_surj
  have _ : m₀.IsPrime := hm₀_max.isPrime
  have hm₀_ht : m₀.height = (algDim R : ℕ∞) :=
    height_ker_eq_algDim_of_pointHomogeneous hhom x₀
  obtain ⟨s, hs_min, hs_card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing n'
  have hn'_ht : n'.height ≤ (algDim A' : ℕ∞) := by
    have h1 := Ideal.height_le_ringKrullDim_of_ne_top hn'_max.ne_top
    rw [ringKrullDim_eq_algDim (k := k) (A := A')] at h1
    exact_mod_cast h1
  -- `m₀` is a minimal prime over the ideal generated by `ψ' '' s`.
  have hmin : m₀ ∈ (Ideal.span ((s.image ψ' : Finset R) : Set R)).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro r hr
      rw [Finset.coe_image] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      have : a ∈ n' := hs_min.1.2 (Ideal.subset_span ha)
      exact this
    · rintro q ⟨hq_prime, hq_le⟩ hq_m₀
      have hcomap_prime : (Ideal.comap ψ'.toRingHom q).IsPrime := Ideal.comap_isPrime q _
      have hcomap_ge : Ideal.span (s : Set A') ≤ Ideal.comap ψ'.toRingHom q := by
        rw [Ideal.span_le]
        intro a ha
        exact hq_le (Ideal.subset_span (by rw [Finset.coe_image]; exact ⟨a, ha, rfl⟩))
      have hcomap_le : Ideal.comap ψ'.toRingHom q ≤ n' := fun a ha => hq_m₀ ha
      have hn'_le : n' ≤ Ideal.comap ψ'.toRingHom q :=
        hs_min.2 ⟨hcomap_prime, hcomap_ge⟩ hcomap_le
      intro r hr
      have _ : Algebra.FiniteType k (R ⧸ q) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk q r) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let x : R →ₐ[k] k := φ.comp (Ideal.Quotient.mkₐ k q)
        have hxq : ∀ b ∈ q, x b = 0 := fun b hb => by
          change φ (Ideal.Quotient.mk q b) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
        have hxy : ∀ a : A', x (ψ' a) = y₀ a := fun a => by
          have hmem : a - algebraMap k A' (y₀ a) ∈ n' := by
            change y₀ (a - algebraMap k A' (y₀ a)) = 0
            rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
          have h0 := hxq _ (hn'_le hmem)
          change x (ψ' (a - algebraMap k A' (y₀ a))) = 0 at h0
          rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, sub_eq_zero] at h0
          exact h0
        have hx_eq : x = x₀ := hfib x (by
          apply AlgHom.ext; intro a
          exact hxy (Ideal.Quotient.mk _ a))
        change x r = 0
        rw [hx_eq]
        exact hr
      obtain ⟨j, hj⟩ := hnil
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hj
      exact hq_prime.mem_of_pow_mem j hj
  have hht_le : m₀.height ≤ ((s.image ψ').card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard_le : ((s.image ψ').card : ℕ∞) ≤ (s.card : ℕ∞) := by
    exact_mod_cast Finset.card_image_le
  have hfinal : (algDim R : ℕ∞) ≤ (algDim A' : ℕ∞) := by
    rw [← hm₀_ht]
    exact hht_le.trans (hcard_le.trans (hs_card ▸ hn'_ht))
  have hfinal' : algDim R ≤ algDim A' := by exact_mod_cast hfinal
  change algDim A' < algDim A at hlt
  omega

end TwistedDominance

section TwistedDynamics

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-! ### Pulling points back along a bialgebra endomorphism -/

/-- Pull-back of `T`-points along a bialgebra homomorphism `f : B →ₐc[k] A`, as a group
homomorphism `G(T) → H(T)`, `g ↦ g ∘ f`. -/
noncomputable def pullPts {B : Type u} [CommRing B] [HopfAlgebra k B] (f : B →ₐc[k] A)
    (T : Type u) [CommRing T] [Algebra k T] :
    WithConv (A →ₐ[k] T) →* WithConv (B →ₐ[k] T) where
  toFun g := WithConv.toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change algebraMap k T (Coalgebra.counit (R := k) (f b)) =
      algebraMap k T (Coalgebra.counit (R := k) b)
    exact congrArg _ (LinearMap.congr_fun f.counit_comp b)
  map_mul' g₁ g₂ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    have h1 := LinearMap.congr_fun f.map_comp_comul b
    simp only [LinearMap.comp_apply] at h1
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (f b) at h1
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
      (Coalgebra.comul (R := k) (f b))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
        (g₂.ofConv.comp f.toAlgHom)) (Coalgebra.comul (R := k) b))
    rw [← h1]
    have hcomp : (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).toLinearMap ∘ₗ
        TensorProduct.map f.toLinearMap f.toLinearMap =
        (Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
          (g₂.ofConv.comp f.toAlgHom)).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    exact congrArg (Algebra.TensorProduct.lmul' k)
      (LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) b))

lemma pullPts_ofConv {B : Type u} [CommRing B] [HopfAlgebra k B] (f : B →ₐc[k] A)
    (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) (b : B) :
    (pullPts f T g).ofConv b = g.ofConv (f b) := rfl

lemma convPost_pullPts {B : Type u} [CommRing B] [HopfAlgebra k B] (f : B →ₐc[k] A)
    {T₁ T₂ : Type u} [CommRing T₁] [Algebra k T₁] [CommRing T₂] [Algebra k T₂]
    (ψ : T₁ →ₐ[k] T₂) (g : WithConv (A →ₐ[k] T₁)) :
    convPost k B ψ (pullPts f T₁ g) = pullPts f T₂ (convPost k A ψ g) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
  rw [convPost_ofConv_apply, pullPts_ofConv, pullPts_ofConv, convPost_ofConv_apply]

variable (σ : A →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

lemma pullPts_cocharT (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    (T : Type u) [CommRing T] [Algebra k T] :
    pullPts σ (GmHopf T) (cocharT k T c) = cocharT k T c := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change (laurentMap k (Algebra.ofId k T)) (cocharAlg k c (σ a)) =
    (laurentMap k (Algebra.ofId k T)) (cocharAlg k c a)
  exact congrArg _ (AlgHom.congr_fun hσc a)

lemma orbitHom_pullPts (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    orbitHom k T c (pullPts σ T g) = pullPts σ (GmHopf T) (orbitHom k T c g) := by
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, pullPts_cocharT σ c hσc, convPost_pullPts]

lemma pullPts_mem_parSubgroup (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    (T : Type u) [CommRing T] [Algebra k T] {g : WithConv (A →ₐ[k] T)}
    (hg : g ∈ parSubgroup k T c) : pullPts σ T g ∈ parSubgroup k T c := by
  obtain ⟨ψ, hψ⟩ := hg
  refine ⟨pullPts σ _ ψ, ?_⟩
  rw [orbitHom_pullPts σ c hσc, ← hψ, convPost_pullPts]

lemma pullPts_mem_uniSubgroup (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    (T : Type u) [CommRing T] [Algebra k T] {g : WithConv (A →ₐ[k] T)}
    (hg : g ∈ uniSubgroup k T c) : pullPts σ T g ∈ uniSubgroup k T c := by
  obtain ⟨ψ, hψker, hψ⟩ := hg
  refine ⟨pullPts σ _ ψ, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker] at hψker ⊢
    rw [convPost_pullPts, hψker, map_one]
  · rw [orbitHom_pullPts σ c hσc, ← hψ, convPost_pullPts]

lemma cocharAlg_neg_comp (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c) :
    (cocharAlg k c.neg).comp σ.toAlgHom = cocharAlg k c.neg := by
  rw [cocharAlg_neg, AlgHom.comp_assoc, hσc]

/-! ### The `k`-points `c(s)` of a cocharacter -/

/-- The `k`-point `c(s) ∈ G(k)` for `s ∈ kˣ`. -/
noncomputable def cocharPt (s : kˣ) : WithConv (A →ₐ[k] k) :=
  convPost k A (GmHopf.evalUnit k s) (cocharT k k c)

lemma pullPts_cocharPt (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c) (s : kˣ) :
    pullPts σ k (cocharPt c s) = cocharPt c s := by
  rw [cocharPt, ← convPost_pullPts, pullPts_cocharT σ c hσc]

lemma cocharPt_conj (s : kˣ) (g : WithConv (A →ₐ[k] k)) :
    cocharPt c s * g * (cocharPt c s)⁻¹ =
      convPost k A (GmHopf.evalUnit k s) (orbitHom k k c g) := by
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, convPost_comp]
  have hid : (GmHopf.evalUnit k s).comp (laurentConst k k) = AlgHom.id k k :=
    Subsingleton.elim _ _
  have hg : convPost k A (AlgHom.id k k) g = g := by
    rcases g with ⟨g⟩
    rw [convPost_apply, AlgHom.id_comp]
  rw [hid, hg]
  rfl

/-- Conjugation by `c(s)` scales the `m`-th weight component by `s ^ m`. -/
lemma cocharPt_conj_dynCoeff (s : kˣ) (g : WithConv (A →ₐ[k] k)) (m : ℤ) (a : A) :
    (cocharPt c s * g * (cocharPt c s)⁻¹).ofConv (dynCoeff k c m a) =
      (s : k) ^ m * g.ofConv (dynCoeff k c m a) := by
  rw [cocharPt_conj, convPost_ofConv_apply]
  have hsingle : (orbitHom k k c g).ofConv (dynCoeff k c m a) =
      AddMonoidAlgebra.single m (g.ofConv (dynCoeff k c m a)) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
    rw [orbitHom_coeff, dynCoeff_comp, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | exact map_zero _ | (subst_vars; rfl) | (exfalso; omega)
  rw [hsingle, gmEvalUnit_single, mul_comm]

lemma cocharPt_pow_conj_dynCoeff (s : kˣ) (n : ℕ) (g : WithConv (A →ₐ[k] k)) (m : ℤ) (a : A) :
    ((cocharPt c s) ^ n * g * ((cocharPt c s) ^ n)⁻¹).ofConv (dynCoeff k c m a) =
      ((s : k) ^ m) ^ n * g.ofConv (dynCoeff k c m a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (cocharPt c s) ^ (n + 1) * g * ((cocharPt c s) ^ (n + 1))⁻¹ =
        cocharPt c s * ((cocharPt c s) ^ n * g * ((cocharPt c s) ^ n)⁻¹) * (cocharPt c s)⁻¹ := by
      rw [pow_succ']; group
    rw [h1, cocharPt_conj_dynCoeff, ih, pow_succ]
    ring

/-- `c(s)` normalises `U_G(-c)(k)`. -/
lemma cocharPt_conj_mem_uniSubgroup_neg (s : kˣ) {u : WithConv (A →ₐ[k] k)}
    (hu : u ∈ uniSubgroup k k c.neg) :
    cocharPt c s * u * (cocharPt c s)⁻¹ ∈ uniSubgroup k k c.neg := by
  obtain ⟨hneg, hzero⟩ := (mem_uniSubgroup_iff k k c.neg u).mp hu
  rw [mem_uniSubgroup_iff]
  refine ⟨fun a n hn => ?_, fun a => ?_⟩
  · have h := hneg a n hn
    rw [dynCoeff_neg] at h ⊢
    rw [cocharPt_conj_dynCoeff, h, mul_zero]
  · have h := hzero a
    rw [dynCoeff_neg] at h ⊢
    rw [cocharPt_conj_dynCoeff, h, neg_zero, zpow_zero, one_mul]

/-! ### Conjugation by a `k`-point as an algebra endomorphism -/

/-- The comorphism of `g ↦ y g y⁻¹`. -/
noncomputable def conjPt (y : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp y.ofConv) (AlgHom.id k A)
    (fun _ _ => Commute.all _ _)).comp (conjCoact k A)

lemma ofConv_conjPt {T : Type u} [CommRing T] [Algebra k T] (y : WithConv (A →ₐ[k] k))
    (P : WithConv (A →ₐ[k] T)) (a : A) :
    P.ofConv (conjPt y a) =
      (convPost k A (Algebra.ofId k T) y * P * (convPost k A (Algebra.ofId k T) y)⁻¹).ofConv a := by
  rw [← lift_conjCoact]
  have hy : (convPost k A (Algebra.ofId k T) y).ofConv = (Algebra.ofId k T).comp y.ofConv := by
    rcases y with ⟨y⟩
    rw [convPost_apply]
  have hcomp : P.ofConv.comp (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp y.ofConv)
      (AlgHom.id k A) (fun _ _ => Commute.all _ _)) =
      Algebra.TensorProduct.lift (convPost k A (Algebra.ofId k T) y).ofConv P.ofConv
        (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'; intro v w
    rw [hy]
    simp [Algebra.ofId_apply, AlgHom.commutes]
  exact AlgHom.congr_fun hcomp (conjCoact k A a)

lemma ofConv_conjPt_k (y g : WithConv (A →ₐ[k] k)) (a : A) :
    g.ofConv (conjPt y a) = (y * g * y⁻¹).ofConv a := by
  rw [ofConv_conjPt]
  have hy : convPost k A (Algebra.ofId k k) y = y := by
    rcases y with ⟨y⟩
    rw [convPost_apply, show Algebra.ofId k k = AlgHom.id k k from Subsingleton.elim _ _,
      AlgHom.id_comp]
  rw [hy]

lemma conjPt_conjPt (y z : WithConv (A →ₐ[k] k)) (a : A) :
    conjPt y (conjPt z a) = conjPt (z * y) a := by
  have h1 : ∀ (w : WithConv (A →ₐ[k] k)) (b : A), conjPt w b =
      (convPost k A (Algebra.ofId k A) w * WithConv.toConv (AlgHom.id k A) *
        (convPost k A (Algebra.ofId k A) w)⁻¹).ofConv b := fun w b =>
    ofConv_conjPt w (WithConv.toConv (AlgHom.id k A)) b
  have h2 := ofConv_conjPt z (WithConv.toConv (conjPt y)) a
  have h3 : WithConv.toConv (conjPt y) =
      convPost k A (Algebra.ofId k A) y * WithConv.toConv (AlgHom.id k A) *
        (convPost k A (Algebra.ofId k A) y)⁻¹ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    exact h1 y b
  change conjPt y (conjPt z a) = _ at h2
  rw [h2, h3, h1 (z * y), map_mul]
  congr 2
  group

lemma conjPt_one (a : A) : conjPt (1 : WithConv (A →ₐ[k] k)) a = a := by
  have h := ofConv_conjPt (1 : WithConv (A →ₐ[k] k)) (WithConv.toConv (AlgHom.id k A)) a
  rw [map_one, one_mul, inv_one, mul_one] at h
  exact h

lemma conjPt_iterate (y : WithConv (A →ₐ[k] k)) (j : ℕ) (a : A) :
    ((conjPt y).toLinearMap ^ j) a = conjPt (y ^ j) a := by
  induction j with
  | zero => simp [conjPt_one]
  | succ j ih =>
    rw [pow_succ']
    change conjPt y (((conjPt y).toLinearMap ^ j) a) = _
    rw [ih, conjPt_conjPt, pow_succ]

/-- Conjugation is locally finite: all conjugates `conjPt z a` lie in one finitely generated
submodule. -/
lemma exists_fg_conjPt_mem (a : A) :
    ∃ W : Submodule k A, W.FG ∧ ∀ z : WithConv (A →ₐ[k] k), conjPt z a ∈ W := by
  suffices h : ∀ t : A ⊗[k] A, ∃ W : Submodule k A, W.FG ∧ ∀ z : WithConv (A →ₐ[k] k),
      (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp z.ofConv) (AlgHom.id k A)
        (fun _ _ => Commute.all _ _)) t ∈ W from h (conjCoact k A a)
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    refine ⟨Submodule.span k {w}, Submodule.fg_span_singleton w, fun z => ?_⟩
    rw [Algebra.TensorProduct.lift_tmul]
    change algebraMap k A (z.ofConv v) * w ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨W₁, hW₁, h₁⟩ := h₁
    obtain ⟨W₂, hW₂, h₂⟩ := h₂
    refine ⟨W₁ ⊔ W₂, hW₁.sup hW₂, fun z => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ z)) (Submodule.mem_sup_right (h₂ z))

/-- Every `a ∈ A` is killed by a nonzero polynomial in the conjugation operator `conjPt y`. -/
lemma exists_poly_conjPt_eq_zero (y : WithConv (A →ₐ[k] k)) (a : A) :
    ∃ p : Polynomial k, p ≠ 0 ∧ (Polynomial.aeval (conjPt y).toLinearMap p) a = 0 := by
  obtain ⟨W, hW, hmem⟩ := exists_fg_conjPt_mem (k := k) a
  have _ : Module.Finite k W := Module.Finite.iff_fg.mpr hW
  let L : Polynomial k →ₗ[k] A :=
    { toFun := fun p => (Polynomial.aeval (conjPt y).toLinearMap p) a
      map_add' := fun p q => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r p => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hL : ∀ p, L p ∈ W := by
    intro p
    change (Polynomial.aeval (conjPt y).toLinearMap p) a ∈ W
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [LinearMap.smul_apply, conjPt_iterate]
    exact Submodule.smul_mem _ _ (hmem _)
  let L' : Polynomial k →ₗ[k] W := L.codRestrict W hL
  by_contra hno
  push Not at hno
  have hinj : Function.Injective L' := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hno p hp0 (congrArg Subtype.val hp)
  have hfin : Module.Finite k (Polynomial k) := Module.Finite.of_injective L' hinj
  have hint : _root_.IsIntegral k (Polynomial.X : Polynomial k) := IsIntegral.of_finite k _
  exact (Polynomial.transcendental_X k) hint.isAlgebraic

/-- For `y ∈ L_G(c)(k)`, conjugation by `y` commutes with the weight projections of `c`. -/
lemma conj_ofConv_dynCoeff_of_mem_levi {y : WithConv (A →ₐ[k] k)}
    (hy : y ∈ leviSubgroup k k c) (g : WithConv (A →ₐ[k] k)) (m : ℤ) (a : A) :
    (y * g * y⁻¹).ofConv (dynCoeff k c m a) = g.ofConv (dynCoeff k c m (conjPt y a)) := by
  have hy' : orbitHom k k c y = convPost k A (Algebra.ofId k (GmHopf k)) y := by
    have h : orbitHom k k c y = convPost k A (laurentConst k k) y := hy
    rw [h, laurentConst_self]
  rw [← orbitHom_coeff, ← orbitHom_coeff, map_mul, map_mul, map_inv, hy', ← ofConv_conjPt]

end TwistedDynamics

section TwistedCentraliser

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- A `k`-point killing the negative weight components of a generating set lies in `P_G(c)(k)`. -/
lemma mem_parSubgroup_of_generators (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {S : Set A} (hS : Algebra.adjoin k S = ⊤) (u : WithConv (A →ₐ[k] k))
    (h : ∀ a ∈ S, ∀ m : ℤ, m < 0 → u.ofConv (dynCoeff k c m a) = 0) :
    u ∈ parSubgroup k k c := by
  rw [mem_parSubgroup_iff_negSucc]
  let Φ : A →ₐ[k] GmHopf k := (orbitHom k k c u).ofConv
  let B' : Subalgebra k A := (polyToLaurent k).range.comap Φ
  have hSB : S ⊆ B' := by
    intro a ha
    change Φ a ∈ (polyToLaurent k).range
    rw [AlgHom.mem_range, exists_polyToLaurent_iff]
    intro j
    rw [orbitHom_coeff]
    exact h a ha _ (Int.negSucc_lt_zero j)
  have htop : B' = ⊤ := top_le_iff.mp (hS ▸ Algebra.adjoin_le hSB)
  intro a j
  have ha : a ∈ B' := htop ▸ Algebra.mem_top
  have ha' : Φ a ∈ (polyToLaurent k).range := ha
  rw [AlgHom.mem_range, exists_polyToLaurent_iff] at ha'
  exact ha' j

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- If a functional `lam` satisfies `lam ∘ Y = ν • lam`, then `lam (p(Y) a) = p(ν) lam(a)`. -/
lemma functional_aeval_apply (Y : A →ₗ[k] A) (lam : A →ₗ[k] k) (ν : k)
    (h : ∀ w, lam (Y w) = ν * lam w) (p : Polynomial k) (a : A) :
    lam ((Polynomial.aeval Y p) a) = p.eval ν * lam a := by
  have hpow : ∀ j : ℕ, lam ((Y ^ j) a) = ν ^ j * lam a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      change lam (Y ((Y ^ j) a)) = _
      rw [h, ih, pow_succ]; ring
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, Polynomial.eval_eq_sum_range,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, map_smul, hpow, smul_eq_mul, mul_assoc]

/-- **Regular elements of `c(𝔾ₘ) · y`.** For `y ∈ L_G(c)(k)` and `n ≥ 1` there is `s ∈ kˣ` such
that `r = c(s)ⁿ y` has trivial centraliser in `U_G(-c)(k)`. -/
theorem exists_cocharPt_pow_mul_centralizer_trivial
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {y : WithConv (A →ₐ[k] k)} (hy : y ∈ leviSubgroup k k c) {n : ℕ} (hn : n ≠ 0) :
    ∃ s : kˣ, ∀ u ∈ uniSubgroup k k c.neg,
      ((cocharPt c s) ^ n * y) * u * ((cocharPt c s) ^ n * y)⁻¹ = u → u = 1 := by
  classical
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  choose p hp0 hp using fun a : A => exists_poly_conjPt_eq_zero (k := k) y a
  let supp : A → Finset ℤ := fun a =>
    (((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support).filter (· < 0)
  let Q : Polynomial k := Polynomial.X *
    ∏ a ∈ S, ∏ m ∈ supp a, Polynomial.expand k ((-m).toNat * n) (p a)
  have hQ : Q ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
    have hm0 : m < 0 := (Finset.mem_filter.mp hm).2
    have hpos : 0 < (-m).toNat * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
    exact fun h0 => hp0 a ((Polynomial.expand_eq_zero hpos).mp h0)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : k, Q.eval s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (Polynomial.funext fun r => by rw [hall r, Polynomial.eval_zero])
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    apply hs₀
    simp [Q, h0]
  have hfac : ∀ a ∈ S, ∀ m ∈ supp a, (p a).eval (s₀ ^ ((-m).toNat * n)) ≠ 0 := by
    intro a ha m hm h0
    apply hs₀
    have h1 : (Polynomial.expand k ((-m).toNat * n) (p a)).eval s₀ = 0 := by
      rw [Polynomial.expand_eval]; exact h0
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero ha (Finset.prod_eq_zero hm h1))
  refine ⟨Units.mk0 s₀ hs₀_ne, fun u hu hfix => ?_⟩
  set t := cocharPt c (Units.mk0 s₀ hs₀_ne) with ht
  refine eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup c hu
    (mem_parSubgroup_of_generators c hS u fun a ha m hm => ?_)
  by_cases hsupp : m ∈ supp a
  · -- the functional `lam = u ∘ P_m`
    let lam : A →ₗ[k] k :=
      u.ofConv.toLinearMap ∘ₗ diagConjCoeff (cocharULift c) (ULift.up m)
    have hlam : ∀ w, lam w = u.ofConv (dynCoeff k c m w) := fun w => by
      rw [dynCoeff_eq_diagConjCoeff]; rfl
    let mu : k := (s₀ ^ m) ^ n
    have hmu : mu ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hs₀_ne)
    have hrel : ∀ w, lam w = mu * lam ((conjPt y).toLinearMap w) := by
      intro w
      rw [hlam, hlam]
      have h1 : (t ^ n * y) * u * (t ^ n * y)⁻¹ = t ^ n * (y * u * y⁻¹) * (t ^ n)⁻¹ := by group
      conv_lhs => rw [← hfix, h1]
      rw [ht, cocharPt_pow_conj_dynCoeff, conj_ofConv_dynCoeff_of_mem_levi c hy]
      rfl
    have hrel' : ∀ w, lam ((conjPt y).toLinearMap w) = mu⁻¹ * lam w := by
      intro w
      rw [hrel w, ← mul_assoc, inv_mul_cancel₀ hmu, one_mul]
    have hzero := functional_aeval_apply (conjPt y).toLinearMap lam mu⁻¹ hrel' (p a) a
    rw [hp a, map_zero] at hzero
    have hmuinv : mu⁻¹ = s₀ ^ ((-m).toNat * n) := by
      have hm' : m = -(((-m).toNat : ℕ) : ℤ) := by omega
      change ((s₀ ^ m) ^ n)⁻¹ = _
      conv_lhs => rw [hm', zpow_neg, zpow_natCast, inv_pow, inv_inv, ← pow_mul]
    rw [hmuinv] at hzero
    have := (mul_eq_zero.mp hzero.symm).resolve_left (hfac a ha m hsupp)
    rw [← hlam]
    exact this
  · have hns : m ∉ ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff.support :=
      fun h => hsupp (Finset.mem_filter.mpr ⟨h, hm⟩)
    have h0 : dynCoeff k c m a = 0 := Finsupp.notMem_support_iff.mp hns
    rw [h0, map_zero]

end TwistedCentraliser

section TwistedOpen

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Points of `𝔾ₘ` commute. -/
lemma gmHopf_points_comm {T : Type u} [CommRing T] [Algebra k T]
    (x₁ x₂ : WithConv (GmHopf k →ₐ[k] T)) : x₁ * x₂ = x₂ * x₁ := by
  have h : ∀ z₁ z₂ : WithConv (GmHopf k →ₐ[k] T),
      (z₁ * z₂).ofConv (LaurentPolynomial.T 1) =
        z₁.ofConv (LaurentPolynomial.T 1) * z₂.ofConv (LaurentPolynomial.T 1) := by
    intro z₁ z₂
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map z₁.ofConv z₂.ofConv)
      (Coalgebra.comul (R := k) (AddMonoidAlgebra.single (1 : ℤ) (1 : k)))) = _
    rw [AddMonoidAlgebra.comul_single]
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map z₁.ofConv z₂.ofConv)
      (LaurentPolynomial.T 1 ⊗ₜ[k] LaurentPolynomial.T 1)) = _
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
  apply WithConv.ofConv_injective
  apply GmHopf.algHom_ext k
  rw [h, h, mul_comm]

lemma convPost_id {T : Type u} [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    convPost k A (AlgHom.id k T) g = g := by
  rcases g with ⟨g⟩
  rw [convPost_apply, AlgHom.id_comp]

/-- `c(s) ∈ L_G(c)(k)`. -/
lemma cocharPt_mem_leviSubgroup (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (s : kˣ) :
    cocharPt c s ∈ leviSubgroup k k c := by
  change orbitHom k k c (cocharPt c s) = convPost k A (laurentConst k k) (cocharPt c s)
  let X : WithConv (GmHopf k →ₐ[k] GmHopf k) :=
    WithConv.toConv (laurentMap k (Algebra.ofId k k))
  have hX : cocharT k k c = pullPts (cocharBialgHom c) (GmHopf k) X := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change (laurentMap k (Algebra.ofId k k)) (cocharAlg k c a) =
      (laurentMap k (Algebra.ofId k k)) ((cocharBialgHom c).toAlgHom a)
    rw [cocharBialgHom_toAlgHom]
  have hC : convPost k A (laurentConst k k) (cocharPt c s) =
      pullPts (cocharBialgHom c) (GmHopf k)
        (convPost k (GmHopf k) (laurentConst k k)
          (convPost k (GmHopf k) (GmHopf.evalUnit k s) X)) := by
    rw [cocharPt, hX, convPost_pullPts, convPost_pullPts]
  dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hC, hX, ← map_inv, ← map_mul, ← map_mul, gmHopf_points_comm X, mul_inv_cancel_right]

lemma leviSubgroup_le_parSubgroup (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : Type u) [CommRing T] [Algebra k T] : leviSubgroup k T c ≤ parSubgroup k T c :=
  fun g hg => (mem_parSubgroup_iff k T c g).mpr fun a n hn =>
    (mem_leviSubgroup_iff k T c g).mp hg a n hn.ne

lemma uniSubgroup_le_parSubgroup (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : Type u) [CommRing T] [Algebra k T] : uniSubgroup k T c ≤ parSubgroup k T c :=
  fun g hg => (mem_parSubgroup_iff k T c g).mpr ((mem_uniSubgroup_iff k T c g).mp hg).1

/-- Iterating the twisted map `g ↦ t σ^*(g) t⁻¹` for a `σ`-fixed `t`. -/
lemma iterate_twist (σ : A →ₐc[k] A) (t : WithConv (A →ₐ[k] k)) (ht : pullPts σ k t = t)
    (j : ℕ) (g : WithConv (A →ₐ[k] k)) :
    (fun g => t * pullPts σ k g * t⁻¹)^[j] g = t ^ j * (pullPts σ k)^[j] g * (t ^ j)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rw [map_mul, map_mul, map_inv, map_pow, ht, pow_succ']
    group

/-- The fibre of the twisted map `(u, l, v) ↦ u l v (t σ^*(u) t⁻¹)⁻¹` over `1` is trivial when
`tⁿ y` has trivial centraliser in `U_G(-c)(k)`. -/
lemma twisted_fibre_trivial (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} {y : WithConv (A →ₐ[k] k)}
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹) (s : kˣ)
    (hs : ∀ u ∈ uniSubgroup k k c.neg,
      ((cocharPt c s) ^ n * y) * u * ((cocharPt c s) ^ n * y)⁻¹ = u → u = 1)
    {u l v : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c.neg)
    (hl : l ∈ leviSubgroup k k c) (hv : v ∈ uniSubgroup k k c)
    (h : u * l * v * (cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹)⁻¹ = 1) :
    u = 1 ∧ l = 1 ∧ v = 1 := by
  have hτu_mem : cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹ ∈ uniSubgroup k k c.neg :=
    cocharPt_conj_mem_uniSubgroup_neg c s
      (pullPts_mem_uniSubgroup σ c.neg (cocharAlg_neg_comp σ c hσc) k hu)
  have hulv : u * l * v = cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹ :=
    mul_inv_eq_one.mp h
  have hlv : u⁻¹ * (cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹) = l * v := by
    rw [← hulv]; group
  have hlv_mem : l * v ∈ parSubgroup k k c :=
    mul_mem (leviSubgroup_le_parSubgroup c k hl) (uniSubgroup_le_parSubgroup c k hv)
  have h1 : u⁻¹ * (cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹) = 1 :=
    eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup c (mul_mem (inv_mem hu) hτu_mem)
      (hlv ▸ hlv_mem)
  have hτ : cocharPt c s * pullPts σ k u * (cocharPt c s)⁻¹ = u := (inv_mul_eq_one.mp h1).symm
  have hu1 : u = 1 := by
    apply hs u hu
    have hit := iterate_twist σ (cocharPt c s) (pullPts_cocharPt σ c hσc s) n u
    have hfix : (fun g => cocharPt c s * pullPts σ k g * (cocharPt c s)⁻¹)^[n] u = u :=
      Function.iterate_fixed hτ n
    rw [hfix, hσn] at hit
    calc ((cocharPt c s) ^ n * y) * u * ((cocharPt c s) ^ n * y)⁻¹
        = (cocharPt c s) ^ n * (y * u * y⁻¹) * ((cocharPt c s) ^ n)⁻¹ := by group
      _ = u := hit.symm
  have hlv1 : l * v = 1 := by rw [← hlv, h1]
  have hl1 : l = 1 := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c hl (by
    have : l = v⁻¹ := eq_inv_of_mul_eq_one_left hlv1
    rw [this]; exact inv_mem hv)
  refine ⟨hu1, hl1, ?_⟩
  rw [hl1, one_mul] at hlv1
  exact hlv1

omit [HopfAlgebra k A] in
/-- A `k`-point of a triple tensor product is determined by its three components. -/
lemma algHom_ext_triple {B₁ B₂ B₃ : Type u} [CommRing B₁] [Algebra k B₁] [CommRing B₂]
    [Algebra k B₂] [CommRing B₃] [Algebra k B₃] (x x' : B₁ ⊗[k] (B₂ ⊗[k] B₃) →ₐ[k] k)
    (h₁ : ∀ a : B₁, x (a ⊗ₜ[k] 1) = x' (a ⊗ₜ[k] 1))
    (h₂ : ∀ b : B₂, x (1 ⊗ₜ[k] (b ⊗ₜ[k] 1)) = x' (1 ⊗ₜ[k] (b ⊗ₜ[k] 1)))
    (h₃ : ∀ b : B₃, x (1 ⊗ₜ[k] (1 ⊗ₜ[k] b)) = x' (1 ⊗ₜ[k] (1 ⊗ₜ[k] b))) : x = x' := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have hsplit : ∀ (z : B₁ ⊗[k] (B₂ ⊗[k] B₃) →ₐ[k] k) (a : B₁) (b : B₂ ⊗[k] B₃),
      z (a ⊗ₜ[k] b) = z (a ⊗ₜ[k] 1) * z (1 ⊗ₜ[k] b) := fun z a b => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit x, hsplit x', h₁ a]
  congr 1
  induction b using TensorProduct.inductionOn with
  | tmul bl bv =>
    have hprod : (1 : B₁) ⊗ₜ[k] (bl ⊗ₜ[k] bv) =
        ((1 : B₁) ⊗ₜ[k] (bl ⊗ₜ[k] (1 : B₃))) * ((1 : B₁) ⊗ₜ[k] ((1 : B₂) ⊗ₜ[k] bv)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_one, one_mul]
    rw [hprod, map_mul, map_mul, h₂, h₃]
  | add b₁ b₂ hb₁ hb₂ => rw [TensorProduct.tmul_add, map_add, map_add, hb₁, hb₂]

variable [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]

/-- Auxiliary form of `exists_basicOpen_twisted_conj_mem_parSubgroup`, with the coordinate rings
of `U_G(-c)`, `L_G(c)`, `U_G(c)` replaced by abstract point-homogeneous domains `B₁`, `B₂`, `B₃`. -/
lemma exists_basicOpen_twisted_conj_mem_parSubgroup_aux
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} {y : WithConv (A →ₐ[k] k)}
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹) (s : kˣ)
    (hs : ∀ u ∈ uniSubgroup k k c.neg,
      ((cocharPt c s) ^ n * y) * u * ((cocharPt c s) ^ n * y)⁻¹ = u → u = 1)
    {B₁ B₂ B₃ : Type u} [CommRing B₁] [Algebra k B₁] [IsDomain B₁] [Algebra.FiniteType k B₁]
    [CommRing B₂] [Algebra k B₂] [IsDomain B₂] [Algebra.FiniteType k B₂]
    [CommRing B₃] [Algebra k B₃] [IsDomain B₃] [Algebra.FiniteType k B₃]
    (hh₁ : PointHomogeneous k B₁) (hh₂ : PointHomogeneous k B₂) (hh₃ : PointHomogeneous k B₃)
    (π₁ : A →ₐ[k] B₁) (π₂ : A →ₐ[k] B₂) (π₃ : A →ₐ[k] B₃)
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) (hπ₃ : Function.Surjective π₃)
    (hdim : algDim A ≤ algDim B₁ + algDim B₂ + algDim B₃)
    (e₁ : B₁ →ₐ[k] k) (e₂ : B₂ →ₐ[k] k) (e₃ : B₃ →ₐ[k] k)
    (he₁ : WithConv.toConv (e₁.comp π₁) = 1) (he₂ : WithConv.toConv (e₂.comp π₂) = 1)
    (he₃ : WithConv.toConv (e₃.comp π₃) = 1)
    (hU : ∀ x : B₁ →ₐ[k] k, WithConv.toConv (x.comp π₁) ∈ uniSubgroup k k c.neg)
    (hL : ∀ x : B₂ →ₐ[k] k, WithConv.toConv (x.comp π₂) ∈ leviSubgroup k k c)
    (hV : ∀ x : B₃ →ₐ[k] k, WithConv.toConv (x.comp π₃) ∈ uniSubgroup k k c) :
    ∃ f : A, f ≠ 0 ∧ ∀ x : WithConv (A →ₐ[k] k), x.ofConv f ≠ 0 →
      ∃ h : WithConv (A →ₐ[k] k), h⁻¹ * x * pullPts σ k h ∈ parSubgroup k k c := by
  classical
  let t : WithConv (A →ₐ[k] k) := cocharPt c s
  have _ : IsDomain (B₂ ⊗[k] B₃) := isDomain_tensorProduct_of_isAlgClosed
  have _ : Algebra.FiniteType k (B₂ ⊗[k] B₃) := algebraFiniteType_tensorProduct
  have _ : IsDomain (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := isDomain_tensorProduct_of_isAlgClosed
  have _ : Algebra.FiniteType k (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := algebraFiniteType_tensorProduct
  have hdim : algDim A ≤ algDim (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := by
    have h1 : algDim (B₁ ⊗[k] (B₂ ⊗[k] B₃)) = algDim B₁ + algDim (B₂ ⊗[k] B₃) := algDim_tensorProduct (k := k)
    have h2 : algDim (B₂ ⊗[k] B₃) = algDim B₂ + algDim B₃ := algDim_tensorProduct (k := k)
    omega
  have hhom : PointHomogeneous k (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := hh₁.tensorProduct (hh₂.tensorProduct hh₃)
  let ιU : A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := Algebra.TensorProduct.includeLeft.comp π₁
  let ιL : A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := (Algebra.TensorProduct.includeRight.comp
    Algebra.TensorProduct.includeLeft).comp π₂
  let ιV : A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := (Algebra.TensorProduct.includeRight.comp
    Algebra.TensorProduct.includeRight).comp π₃
  let tR : WithConv (A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃))) := convPost k A (Algebra.ofId k (B₁ ⊗[k] (B₂ ⊗[k] B₃))) t
  let Ψ : WithConv (A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃))) :=
    WithConv.toConv ιU * WithConv.toConv ιL * WithConv.toConv ιV *
      (tR * pullPts σ (B₁ ⊗[k] (B₂ ⊗[k] B₃)) (WithConv.toConv ιU) * tR⁻¹)⁻¹
  let ψ : A →ₐ[k] (B₁ ⊗[k] (B₂ ⊗[k] B₃)) := Ψ.ofConv
  have heval : ∀ x : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k, WithConv.toConv (x.comp ψ) =
      WithConv.toConv (x.comp ιU) * WithConv.toConv (x.comp ιL) * WithConv.toConv (x.comp ιV) *
        (t * pullPts σ k (WithConv.toConv (x.comp ιU)) * t⁻¹)⁻¹ := by
    intro x
    have h0 : WithConv.toConv (x.comp ψ) = convPost k A x Ψ := (convPost_apply k A x ψ).symm
    have ht' : convPost k A x tR = t := by
      rw [convPost_comp, show x.comp (Algebra.ofId k (B₁ ⊗[k] (B₂ ⊗[k] B₃))) = AlgHom.id k k from
        Subsingleton.elim _ _, convPost_id]
    rw [h0]
    simp only [Ψ, map_mul, map_inv, convPost_apply, ht']
    rw [convPost_pullPts, convPost_apply]
  have hUmem : ∀ x : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k, WithConv.toConv (x.comp ιU) ∈ uniSubgroup k k c.neg :=
    fun x => hU (x.comp Algebra.TensorProduct.includeLeft)
  have hLmem : ∀ x : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k, WithConv.toConv (x.comp ιL) ∈ leviSubgroup k k c :=
    fun x => hL (x.comp (Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeLeft))
  have hVmem : ∀ x : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k, WithConv.toConv (x.comp ιV) ∈ uniSubgroup k k c :=
    fun x => hV (x.comp (Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeRight))
  -- the base point `(1, 1, 1)`
  let x₀ : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k :=
    Algebra.TensorProduct.lift e₁
      (Algebra.TensorProduct.lift e₂ e₃ (fun _ _ => Commute.all _ _))
      (fun _ _ => Commute.all _ _)
  have hx₀U : WithConv.toConv (x₀.comp ιU) = 1 := by
    rw [← he₁]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x₀ ((π₁ a) ⊗ₜ[k] 1) = e₁ (π₁ a)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hx₀L : WithConv.toConv (x₀.comp ιL) = 1 := by
    rw [← he₂]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x₀ (1 ⊗ₜ[k] ((π₂ a) ⊗ₜ[k] 1)) = e₂ (π₂ a)
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
      mul_one, one_mul]
  have hx₀V : WithConv.toConv (x₀.comp ιV) = 1 := by
    rw [← he₃]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change x₀ (1 ⊗ₜ[k] (1 ⊗ₜ[k] (π₃ a))) = e₃ (π₃ a)
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
      one_mul, one_mul]
  have hfib : ∀ x : (B₁ ⊗[k] (B₂ ⊗[k] B₃)) →ₐ[k] k, x.comp ψ = x₀.comp ψ → x = x₀ := by
    intro x hx
    have hx' : WithConv.toConv (x.comp ψ) = WithConv.toConv (x₀.comp ψ) := by rw [hx]
    rw [heval x, heval x₀, hx₀U, hx₀L, hx₀V] at hx'
    simp only [map_one, mul_one, mul_inv_cancel, inv_one] at hx'
    obtain ⟨hu1, hl1, hv1⟩ := twisted_fibre_trivial c σ hσc hσn s hs (hUmem x) (hLmem x)
      (hVmem x) hx'
    refine algHom_ext_triple x x₀ (fun a => ?_) (fun b => ?_) (fun b => ?_)
    · obtain ⟨a', rfl⟩ := hπ₁ a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv (hu1.trans hx₀U.symm)) a'
    · obtain ⟨b', rfl⟩ := hπ₂ b
      exact AlgHom.congr_fun (congrArg WithConv.ofConv (hl1.trans hx₀L.symm)) b'
    · obtain ⟨b', rfl⟩ := hπ₃ b
      exact AlgHom.congr_fun (congrArg WithConv.ofConv (hv1.trans hx₀V.symm)) b'
  have hinj : Function.Injective ψ :=
    injective_of_unique_fibre_of_pointHomogeneous ψ hdim hhom x₀ hfib
  obtain ⟨b, hb, hlift⟩ := exists_basicOpen_subset_range_algHom ψ hinj
  refine ⟨rightTransAlgEquiv t⁻¹ b, fun h0 => hb ((rightTransAlgEquiv t⁻¹).injective
    (h0.trans (map_zero _).symm)), fun x hx => ?_⟩
  have hx' : (x * t⁻¹).ofConv b ≠ 0 := by
    rw [← comp_rightTransAlgHom]; exact hx
  obtain ⟨z, hz⟩ := hlift (x * t⁻¹).ofConv hx'
  have hz' : WithConv.toConv (z.comp ψ) = x * t⁻¹ := by rw [hz]
  rw [heval z] at hz'
  refine ⟨WithConv.toConv (z.comp ιU), ?_⟩
  have hx_eq : x = WithConv.toConv (z.comp ιU) * WithConv.toConv (z.comp ιL) *
      WithConv.toConv (z.comp ιV) *
      (t * pullPts σ k (WithConv.toConv (z.comp ιU)) * t⁻¹)⁻¹ * t := by
    rw [hz']; group
  have hgoal : (WithConv.toConv (z.comp ιU))⁻¹ * x * pullPts σ k (WithConv.toConv (z.comp ιU)) =
      WithConv.toConv (z.comp ιL) * WithConv.toConv (z.comp ιV) * t := by
    rw [hx_eq]; group
  rw [hgoal]
  exact mul_mem (mul_mem (leviSubgroup_le_parSubgroup c k (hLmem z))
    (uniSubgroup_le_parSubgroup c k (hVmem z)))
    (leviSubgroup_le_parSubgroup c k (cocharPt_mem_leviSubgroup c s))

/-- **Twisted big cell.** Let `σ` be an endomorphism of the connected group `G = Spec A` fixing
the cocharacter `c`, such that `(σ^*)ⁿ` is conjugation by some `y ∈ L_G(c)(k)` on `G(k)`, `n ≥ 1`.
Then there is a nonempty basic open set `D(f)` of `G` all of whose `k`-points `x` are
`σ`-conjugate into `P_G(c)(k)`: `h⁻¹ x σ^*(h) ∈ P_G(c)(k)` for some `h ∈ G(k)`. -/
theorem exists_basicOpen_twisted_conj_mem_parSubgroup
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} (hn : n ≠ 0) {y : WithConv (A →ₐ[k] k)} (hy : y ∈ leviSubgroup k k c)
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹) :
    ∃ f : A, f ≠ 0 ∧ ∀ x : WithConv (A →ₐ[k] k), x.ofConv f ≠ 0 →
      ∃ h : WithConv (A →ₐ[k] k), h⁻¹ * x * pullPts σ k h ∈ parSubgroup k k c := by
  obtain ⟨s, hs⟩ := exists_cocharPt_pow_mul_centralizer_trivial c hy hn
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c.neg) := isDomain_dynamicUnipotent c.neg
  have _ : IsDomain (A ⧸ dynamicLeviIdeal k A c) := isDomain_dynamicLevi c
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  have hft : ∀ I : Ideal A, Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have _ := hft (dynamicUnipotentIdeal k A c.neg)
  have _ := hft (dynamicLeviIdeal k A c)
  have _ := hft (dynamicUnipotentIdeal k A c)
  have hone : ∀ (I : Ideal A) [I.IsHopfIdeal k],
      WithConv.toConv ((Bialgebra.counitAlgHom k (A ⧸ I)).comp (Ideal.Quotient.mkₐ k I)) =
        (1 : WithConv (A →ₐ[k] k)) := fun I _ => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rfl
  refine exists_basicOpen_twisted_conj_mem_parSubgroup_aux c σ hσc hσn s hs
    (pointHomogeneous_of_hopfAlgebra (k := k) (H := A ⧸ dynamicUnipotentIdeal k A c.neg))
    (pointHomogeneous_of_hopfAlgebra (k := k) (H := A ⧸ dynamicLeviIdeal k A c))
    (pointHomogeneous_of_hopfAlgebra (k := k) (H := A ⧸ dynamicUnipotentIdeal k A c))
    (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ k _)
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    (le_of_eq (algDim_dynamicUnipotent_neg_add_levi_add_pos (k := k) (A := A) c).symm)
    (Bialgebra.counitAlgHom k _) (Bialgebra.counitAlgHom k _) (Bialgebra.counitAlgHom k _)
    (hone _) (hone _) (hone _) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · refine (killsIdeal_unipotent_iff (c := c.neg) k _).mp fun a ha => ?_
    change x (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · refine (killsIdeal_levi_iff (c := c) k _).mp fun a ha => ?_
    change x (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · refine (killsIdeal_unipotent_iff (c := c) k _).mp fun a ha => ?_
    change x (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

end TwistedOpen

section TwistedBorel

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- Coordinates of the action of a `k`-point on a coordinate comodule. -/
lemma toAutHom_apply_coord {m : ℕ} (ρ : Comodule k A (Fin m → k))
    (g : WithConv (A →ₐ[k] k)) (u : Fin m → k) (i : Fin m) :
    (ρ.toAutHom g u) i =
      ∑ j : Fin m, g.ofConv (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) * u j := by
  rw [← eval_orbitCoord ρ u g i, orbitCoord, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

omit [IsAlgClosed k] in
/-- The matrix of a coordinate comodule is an element of `GL_m(A)` specialising at each
`x ∈ G(k)` to the action of `x`. -/
lemma exists_glMatrix_of_comodule {m : ℕ} (ρ : Comodule k A (Fin m → k)) :
    ∃ L : Matrix.GeneralLinearGroup (Fin m) A, ∀ (x : WithConv (A →ₐ[k] k)) (v : Fin m → k),
      (Matrix.GeneralLinearGroup.map x.ofConv.toRingHom L).1.mulVec v = ρ.toAutHom x v := by
  classical
  let mat : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j => ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j
  let mat_inv : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j => HopfAlgebra.antipode k (mat i j)
  have hmul_inv : mat * mat_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 := LinearMap.congr_fun
      (congrArg WithConv.ofConv (LinearMap.id_mul_antipode (R := k) (C := A))) (mat i j)
    have hL : (WithConv.toConv (LinearMap.id (R := k) (M := A)) *
        WithConv.toConv (HopfAlgebra.antipode k (A := A))).ofConv (mat i j) =
        ∑ l : Fin m, mat i l * mat_inv l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map LinearMap.id (HopfAlgebra.antipode k))
          (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j))) = _
      rw [ρ.comul_matrixCoeff (Pi.basisFun k (Fin m)) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin m) (Fin m) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) = _
      rw [ρ.counit_matrixCoeff]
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
        ∑ l : Fin m, mat_inv i l * mat l j := by
      rw [LinearMap.convMul_def]
      change (LinearMap.mul' k A)
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j))) = _
      rw [ρ.comul_matrixCoeff (Pi.basisFun k (Fin m)) i j, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, mat, mat_inv, Matrix.of_apply]
    have hR : (1 : WithConv (A →ₗ[k] A)).ofConv (mat i j) = (1 : Matrix (Fin m) (Fin m) A) i j := by
      change algebraMap k A (Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) = _
      rw [ρ.counit_matrixCoeff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact hL.symm.trans (h1.trans hR)
  refine ⟨⟨mat, mat_inv, hmul_inv, hinv_mul⟩, fun x v => ?_⟩
  ext i
  have := eval_orbitCoord ρ v x i
  simpa [Matrix.mulVec, dotProduct, mat, orbitCoord, map_sum, map_mul, AlgHom.commutes]
    using this

omit [IsAlgClosed k] in
/-- The trivial comodule on `k^m`. -/
lemma exists_trivComodule (m : ℕ) :
    ∃ ρ : Comodule k A (Fin m → k), ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k),
      ρ.toAutHom g v = v := by
  classical
  have h1 : ∀ i j : Fin m, Coalgebra.counit (R := k) ((1 : Matrix (Fin m) (Fin m) A) i j) =
      (1 : Matrix (Fin m) (Fin m) k) i j := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have h2 : ∀ i j : Fin m, Coalgebra.comul (R := k) ((1 : Matrix (Fin m) (Fin m) A) i j) =
      ∑ l : Fin m, (1 : Matrix (Fin m) (Fin m) A) i l ⊗ₜ[k]
        (1 : Matrix (Fin m) (Fin m) A) l j := fun i j => by
    rw [Finset.sum_eq_single i (fun l _ hl => by
      rw [Matrix.one_apply_ne hl.symm, TensorProduct.zero_tmul]) (fun h => absurd (Finset.mem_univ i) h),
      Matrix.one_apply_eq]
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    · rw [Matrix.one_apply_ne h, map_zero, TensorProduct.tmul_zero]
  refine ⟨comoduleOfMatrix (1 : Matrix (Fin m) (Fin m) A) h1 h2, fun g v => ?_⟩
  ext i
  rw [comoduleOfMatrix_toAutHom_apply]
  rw [Finset.sum_eq_single i (fun l _ hl => by
    rw [Matrix.one_apply_ne hl.symm, map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ i) h),
    Matrix.one_apply_eq, map_one, one_mul]

omit [IsAlgClosed k] in
/-- The twist `ρ ∘ σ^*` of a coordinate comodule by a bialgebra endomorphism `σ`. -/
lemma exists_twistComodule (σ : A →ₐc[k] A) {m : ℕ} (ρ : Comodule k A (Fin m → k)) :
    ∃ ρσ : Comodule k A (Fin m → k), ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k),
      ρσ.toAutHom g v = ρ.toAutHom (pullPts σ k g) v := by
  classical
  have h1 : ∀ i j : Fin m, Coalgebra.counit (R := k)
      ((Matrix.of fun i j => σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) :
        Matrix (Fin m) (Fin m) A) i j) = (1 : Matrix (Fin m) (Fin m) k) i j := fun i j => by
    dsimp only [Matrix.of_apply]
    have h := LinearMap.congr_fun σ.counit_comp (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)
    change Coalgebra.counit (R := k) (σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) =
      Coalgebra.counit (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) at h
    rw [h, ρ.counit_matrixCoeff]
    simp [Matrix.one_apply]
  have h2 : ∀ i j : Fin m, Coalgebra.comul (R := k)
      ((Matrix.of fun i j => σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) :
        Matrix (Fin m) (Fin m) A) i j) =
      ∑ l : Fin m, (Matrix.of fun i j => σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) :
        Matrix (Fin m) (Fin m) A) i l ⊗ₜ[k]
        (Matrix.of fun i j => σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j) :
          Matrix (Fin m) (Fin m) A) l j := fun i j => by
    dsimp only [Matrix.of_apply]
    have h := LinearMap.congr_fun σ.map_comp_comul (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)
    simp only [LinearMap.comp_apply] at h
    change (TensorProduct.map σ.toLinearMap σ.toLinearMap)
      (Coalgebra.comul (R := k) (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) =
      Coalgebra.comul (R := k) (σ (ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j)) at h
    rw [← h, ρ.comul_matrixCoeff, map_sum]
    rfl
  refine ⟨comoduleOfMatrix _ h1 h2, fun g v => ?_⟩
  ext i
  rw [comoduleOfMatrix_toAutHom_apply, toAutHom_apply_coord]
  rfl

/-- The index permutation swapping the last two tensor factors of `k^{m₁} ⊗ k^n ⊗ k^n`. -/
def swapIdx (m₁ n : ℕ) (p : Fin (m₁ * (n * n))) : Fin (m₁ * (n * n)) :=
  finProdFinEquiv ((finProdFinEquiv.symm p).1,
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2,
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1))

lemma swapIdx_swapIdx (m₁ n : ℕ) (p : Fin (m₁ * (n * n))) :
    swapIdx m₁ n (swapIdx m₁ n p) = p := by
  obtain ⟨⟨i, q⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [swapIdx, Equiv.symm_apply_apply]

omit [IsAlgClosed k] in
lemma tensorVecFin_swapIdx {m₁ n : ℕ} (v : Fin m₁ → k) (a b : Fin n → k)
    (p : Fin (m₁ * (n * n))) :
    tensorVecFin v (tensorVecFin a b) (swapIdx m₁ n p) = tensorVecFin v (tensorVecFin b a) p := by
  simp [tensorVecFin, swapIdx, mul_comm]

omit [IsAlgClosed k] [HopfAlgebra k A] in
/-- The permutation matrix of `swapIdx` as an element of `GL(A)`. -/
lemma exists_glMatrix_swap [Algebra k A] (m₁ n : ℕ) :
    ∃ P : Matrix.GeneralLinearGroup (Fin (m₁ * (n * n))) A,
      ∀ (x : A →ₐ[k] k) (u : Fin (m₁ * (n * n)) → k),
        (Matrix.GeneralLinearGroup.map x.toRingHom P).1.mulVec u = fun p => u (swapIdx m₁ n p) := by
  classical
  let Pm : Matrix (Fin (m₁ * (n * n))) (Fin (m₁ * (n * n))) A :=
    Matrix.of fun p q => if q = swapIdx m₁ n p then (1 : A) else 0
  have hsq : Pm * Pm = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Pm, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, swapIdx_swapIdx]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨⟨Pm, Pm, hsq, hsq⟩, fun x u => ?_⟩
  ext p
  simp [Matrix.mulVec, dotProduct, Pm, apply_ite]

omit [IsAlgClosed k] in
/-- If `v ⊗ a' ⊗ b' = d • v ⊗ a ⊗ b` with `v, b' ≠ 0`, then `a'` is a multiple of `a`. -/
lemma tensorVecFin_triple_parallel {m₁ n : ℕ} {v : Fin m₁ → k} {a a' b b' : Fin n → k}
    (hv : v ≠ 0) (hb' : b' ≠ 0) {d : k}
    (h : tensorVecFin v (tensorVecFin a' b') = d • tensorVecFin v (tensorVecFin a b)) :
    ∃ e : k, a' = e • a := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, b' j₁ ≠ 0 := by by_contra h; push Not at h; exact hb' (funext h)
  refine ⟨d * b j₁ * (b' j₁)⁻¹, funext fun i => ?_⟩
  have hpt := congrFun h (finProdFinEquiv (i₀, finProdFinEquiv (i, j₁)))
  simp only [tensorVecFin, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hpt
  have h1 : a' i * b' j₁ = d * (a i * b j₁) := by
    apply mul_left_cancel₀ hi₀
    rw [hpt]; ring
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [h1]; ring

variable [IsDomain A] [Algebra.FiniteType k A]

/-- **Twisted covering theorem** (a special case of Steinberg, *Endomorphisms of linear algebraic
groups*, Mem. AMS 80 (1968), Theorem 7.2). Let `G = Spec A` be a connected linear algebraic group
over `k = k̄`, `c` a cocharacter of `G` such that `B = P_G(c)` is a Borel subgroup, and `σ` an
endomorphism of `G` fixing `c` such that `(σ^*)ⁿ` is conjugation by some `y ∈ L_G(c)(k)` on
`G(k)`, `n ≥ 1`. Then every `x ∈ G(k)` is `σ`-conjugate into `B(k)`:
`h⁻¹ x σ^*(h) ∈ B(k)` for some `h ∈ G(k)`. -/
theorem exists_twisted_conj_mem_borel
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hB : IsBorelIdeal k A (dynamicParabolicIdeal k A c))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} (hn : n ≠ 0) {y : WithConv (A →ₐ[k] k)} (hy : y ∈ leviSubgroup k k c)
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹)
    (x : WithConv (A →ₐ[k] k)) :
    ∃ h : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A c) (h⁻¹ * x * pullPts σ k h) := by
  classical
  have hBσ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A c) g →
      KillsIdeal k A (dynamicParabolicIdeal k A c) (pullPts σ k g) := fun g hg =>
    (killsIdeal_parabolic_iff (c := c) k _).mpr
      (pullPts_mem_parSubgroup σ c hσc k ((killsIdeal_parabolic_iff (c := c) k _).mp hg))
  -- Step 1: the Chevalley representation `ρ₁` with `B = Stab [w₀]`, and its twist `ρσ`.
  obtain ⟨N₁, ρ₁, _, hchevk⟩ :=
    chevalley_semi_invariant (k := k) (A := A) (dynamicParabolicIdeal k A c)
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hstab₁ : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A c) g ↔ g ∈ stabLineSubgroup ρ₁ w₀ := fun g => by
    rw [hchevk g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom g w₀ = c • w₀
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      intro hc0; rw [hc0, zero_smul] at hc
      exact hw₀_ne ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
    · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
  obtain ⟨ρσ, hρσ⟩ := exists_twistComodule σ ρ₁
  let ρ₂ := tensorComoduleFin ρ₁ ρσ
  let w₂ := tensorVecFin w₀ w₀
  have hw₂_ne : w₂ ≠ 0 := tensorVecFin_ne_zero hw₀_ne hw₀_ne
  have hstab₂ : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A c) g ↔ g ∈ stabLineSubgroup ρ₂ w₂ := fun g => by
    rw [stabLineSubgroup_tensorVecFin ρ₁ ρσ hw₀_ne hw₀_ne, Subgroup.mem_inf, ← hstab₁]
    have hσmem : g ∈ stabLineSubgroup ρσ w₀ ↔ pullPts σ k g ∈ stabLineSubgroup ρ₁ w₀ := by
      change (∃ c : k, c ≠ 0 ∧ ρσ.toAutHom g w₀ = c • w₀) ↔
        (∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom (pullPts σ k g) w₀ = c • w₀)
      rw [hρσ]
    rw [hσmem, ← hstab₁]
    exact ⟨fun h => ⟨h, hBσ g h⟩, fun h => h.1⟩
  -- Step 2: a closed orbit `G · [u₀]` in `ℙ(k^{mF} ⊗ k^{N₁+1} ⊗ k^{N₁+1})`.
  obtain ⟨mF, hmF, ρF, v₀, hv₀_ne, -, hO_cl⟩ :=
    exists_closed_orbit_tensor_with_borel (dynamicParabolicIdeal k A c) hB ρ₂ w₂ hw₂_ne hstab₂
  let ρ_X := tensorComoduleFin ρF ρ₂
  let u₀ := tensorVecFin v₀ w₂
  have hu₀_ne : u₀ ≠ 0 := tensorVecFin_ne_zero hv₀_ne hw₂_ne
  have hm : 0 < mF * ((N₁ + 1) * (N₁ + 1)) :=
    Nat.mul_pos hmF (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hact : ∀ h : WithConv (A →ₐ[k] k), ρ_X.toAutHom h u₀ =
      tensorVecFin (ρF.toAutHom h v₀)
        (tensorVecFin (ρ₁.toAutHom h w₀) (ρ₁.toAutHom (pullPts σ k h) w₀)) := fun h => by
    rw [tensorComoduleFin_toAutHom, tensorComoduleFin_toAutHom, hρσ]
  have hne : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g : WithConv (A →ₐ[k] k))
      {v : Fin m → k}, v ≠ 0 → ρ.toAutHom g v ≠ 0 := fun ρ g v hv h0 =>
    hv ((ρ.toAutHom g).injective (h0.trans (map_zero _).symm))
  have hmul : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g₁ g₂ : WithConv (A →ₐ[k] k))
      (v : Fin m → k), ρ.toAutHom (g₁ * g₂) v = ρ.toAutHom g₁ (ρ.toAutHom g₂ v) :=
    fun ρ g₁ g₂ v => by rw [map_mul]; rfl
  have hinv : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g : WithConv (A →ₐ[k] k))
      (v : Fin m → k), ρ.toAutHom g⁻¹ (ρ.toAutHom g v) = v := fun ρ g v => by
    rw [← hmul, inv_mul_cancel, map_one]; rfl
  have hinv' : ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) (g : WithConv (A →ₐ[k] k))
      (v : Fin m → k), ρ.toAutHom g (ρ.toAutHom g⁻¹ v) = v := fun ρ g v => by
    rw [← hmul, mul_inv_cancel, map_one]; rfl
  -- Step 3: the family of matrices `M(x) : v ⊗ a ⊗ b ↦ v ⊗ ρ₁(x) b ⊗ ρ₁(x)⁻¹ a`.
  obtain ⟨τF, hτF⟩ := exists_trivComodule (k := k) (A := A) mF
  obtain ⟨τ₁, hτ₁⟩ := exists_trivComodule (k := k) (A := A) (N₁ + 1)
  obtain ⟨L, hL⟩ := exists_glMatrix_of_comodule (tensorComoduleFin τF (tensorComoduleFin τ₁ ρ₁))
  obtain ⟨P, hP⟩ := exists_glMatrix_swap (k := k) (A := A) mF (N₁ + 1)
  let M : Matrix.GeneralLinearGroup (Fin (mF * ((N₁ + 1) * (N₁ + 1)))) A := L⁻¹ * P * L
  have hLact : ∀ (z : WithConv (A →ₐ[k] k)) (v : Fin mF → k) (a b : Fin (N₁ + 1) → k),
      (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L).1.mulVec
        (tensorVecFin v (tensorVecFin a b)) =
      tensorVecFin v (tensorVecFin a (ρ₁.toAutHom z b)) := fun z v a b => by
    rw [hL, tensorComoduleFin_toAutHom, tensorComoduleFin_toAutHom, hτF, hτ₁]
  have hM : ∀ (z : WithConv (A →ₐ[k] k)) (v : Fin mF → k) (a b : Fin (N₁ + 1) → k),
      (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom M).1.mulVec
        (tensorVecFin v (tensorVecFin a b)) =
      tensorVecFin v (tensorVecFin (ρ₁.toAutHom z b) (ρ₁.toAutHom z⁻¹ a)) := fun z v a b => by
    have hLinv : ((Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L)⁻¹).1 *
        (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L).1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    have hMz : (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom M).1 =
        ((Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L)⁻¹).1 *
          (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom P).1 *
          (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L).1 := by
      change (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom (L⁻¹ * P * L)).1 = _
      rw [map_mul, map_mul, map_inv]; rfl
    have hswap : (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom P).1.mulVec
        (tensorVecFin v (tensorVecFin a (ρ₁.toAutHom z b))) =
        tensorVecFin v (tensorVecFin (ρ₁.toAutHom z b) a) := by
      rw [hP z.ofConv]
      funext p
      exact tensorVecFin_swapIdx v a (ρ₁.toAutHom z b) p
    have hback : tensorVecFin v (tensorVecFin (ρ₁.toAutHom z b) a) =
        (Matrix.GeneralLinearGroup.map z.ofConv.toRingHom L).1.mulVec
          (tensorVecFin v (tensorVecFin (ρ₁.toAutHom z b) (ρ₁.toAutHom z⁻¹ a))) := by
      rw [hLact, hinv']
    rw [hMz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLact, hswap, hback,
      Matrix.mulVec_mulVec, hLinv, Matrix.one_mulVec]
  -- Step 4: the fixed-point condition is equivalent to `h⁻¹ x σ^*(h) ∈ B(k)`.
  obtain ⟨f, hf, hopen⟩ := exists_basicOpen_twisted_conj_mem_parSubgroup c σ hσc hn hy hσn
  have hfix := forall_exists_projFixed_of_basicOpen hm ρ_X u₀ hu₀_ne hO_cl M hf (fun g hg => by
    obtain ⟨h, hh⟩ := hopen g hg
    obtain ⟨e, he_ne, he⟩ := (hstab₁ _).mp ((killsIdeal_parabolic_iff (c := c) k _).mpr hh)
    refine ⟨h, 1, one_ne_zero, ?_⟩
    have h1 : ρ₁.toAutHom g (ρ₁.toAutHom (pullPts σ k h) w₀) = e • ρ₁.toAutHom h w₀ := by
      have h2 : g * pullPts σ k h = h * (h⁻¹ * g * pullPts σ k h) := by group
      rw [← hmul, h2, hmul, he, map_smul]
    have h3 : ρ₁.toAutHom g⁻¹ (ρ₁.toAutHom h w₀) = e⁻¹ • ρ₁.toAutHom (pullPts σ k h) w₀ := by
      have h4 := congrArg (fun w => e⁻¹ • ρ₁.toAutHom g⁻¹ w) h1
      simp only [hinv, map_smul, inv_smul_smul₀ he_ne] at h4
      exact h4.symm
    rw [hact, hM, h1, h3, one_smul]
    funext p
    simp only [tensorVecFin, Pi.smul_apply, smul_eq_mul]
    field_simp) x
  obtain ⟨h, d, hd, hfixed⟩ := hfix
  refine ⟨h, (hchevk _).mpr ?_⟩
  rw [hact, hM] at hfixed
  obtain ⟨e, he⟩ := tensorVecFin_triple_parallel (hne ρF h hv₀_ne)
    (hne ρ₁ x⁻¹ (hne ρ₁ h hw₀_ne)) hfixed
  refine ⟨e, ?_⟩
  have h2 : h⁻¹ * x * pullPts σ k h = h⁻¹ * (x * pullPts σ k h) := by group
  change ρ₁.toAutHom (h⁻¹ * x * pullPts σ k h) w₀ = e • w₀
  rw [h2, hmul, hmul, he, map_smul, hinv]

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
/-- Under the hypotheses of `exists_twisted_conj_mem_borel`, `σ^*` preserves `B(k) = P_G(c)(k)`
in both directions. -/
lemma pullPts_mem_parSubgroup_iff
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} (hn : n ≠ 0) {y : WithConv (A →ₐ[k] k)} (hy : y ∈ leviSubgroup k k c)
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹)
    (g : WithConv (A →ₐ[k] k)) :
    pullPts σ k g ∈ parSubgroup k k c ↔ g ∈ parSubgroup k k c := by
  refine ⟨fun hg => ?_, pullPts_mem_parSubgroup σ c hσc k⟩
  have hiter : ∀ (j : ℕ) (g' : WithConv (A →ₐ[k] k)), g' ∈ parSubgroup k k c →
      (pullPts σ k)^[j] g' ∈ parSubgroup k k c := by
    intro j
    induction j with
    | zero => intro g' hg'; exact hg'
    | succ j ih =>
      intro g' hg'
      rw [Function.iterate_succ_apply]
      exact ih _ (pullPts_mem_parSubgroup σ c hσc k hg')
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : (pullPts σ k)^[n' + 1] g ∈ parSubgroup k k c := by
    rw [Function.iterate_succ_apply]
    exact hiter n' _ hg
  rw [hσn] at h1
  have hyP : y ∈ parSubgroup k k c := leviSubgroup_le_parSubgroup c k hy
  have h2 : g = y⁻¹ * (y * g * y⁻¹) * y := by group
  rw [h2]
  exact mul_mem (mul_mem (inv_mem hyP) h1) hyP

/-- **A stable Borel subgroup for every twist.** Under the hypotheses of
`exists_twisted_conj_mem_borel`, for every `z ∈ G(k)` there is a conjugate `h B(k) h⁻¹` of
`B(k) = P_G(c)(k)` which is stable under the map `τ : g ↦ z σ^*(g) z⁻¹` of `G(k)`, in the sense
that `τ(g) ∈ h B(k) h⁻¹ ↔ g ∈ h B(k) h⁻¹` for all `g ∈ G(k)`. -/
theorem exists_conj_borel_stable_of_twist
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hB : IsBorelIdeal k A (dynamicParabolicIdeal k A c))
    (σ : A →ₐc[k] A) (hσc : (cocharAlg k c).comp σ.toAlgHom = cocharAlg k c)
    {n : ℕ} (hn : n ≠ 0) {y : WithConv (A →ₐ[k] k)} (hy : y ∈ leviSubgroup k k c)
    (hσn : ∀ g : WithConv (A →ₐ[k] k), (pullPts σ k)^[n] g = y * g * y⁻¹)
    (z : WithConv (A →ₐ[k] k)) :
    ∃ h : WithConv (A →ₐ[k] k), ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A c) (h⁻¹ * (z * pullPts σ k g * z⁻¹) * h) ↔
        KillsIdeal k A (dynamicParabolicIdeal k A c) (h⁻¹ * g * h) := by
  obtain ⟨h, hh⟩ := exists_twisted_conj_mem_borel c hB σ hσc hn hy hσn z
  refine ⟨h, fun g => ?_⟩
  rw [killsIdeal_parabolic_iff, killsIdeal_parabolic_iff]
  rw [killsIdeal_parabolic_iff] at hh
  have h1 : h⁻¹ * (z * pullPts σ k g * z⁻¹) * h =
      (h⁻¹ * z * pullPts σ k h) * pullPts σ k (h⁻¹ * g * h) * (h⁻¹ * z * pullPts σ k h)⁻¹ := by
    rw [map_mul, map_mul, map_inv]; group
  rw [h1, ← pullPts_mem_parSubgroup_iff c σ hσc hn hy hσn (h⁻¹ * g * h)]
  constructor
  · intro hmem
    have h2 : pullPts σ k (h⁻¹ * g * h) = (h⁻¹ * z * pullPts σ k h)⁻¹ *
        ((h⁻¹ * z * pullPts σ k h) * pullPts σ k (h⁻¹ * g * h) *
          (h⁻¹ * z * pullPts σ k h)⁻¹) * (h⁻¹ * z * pullPts σ k h) := by group
    rw [h2]
    exact mul_mem (mul_mem (inv_mem hh) hmem) hh
  · intro hmem
    exact mul_mem (mul_mem hh hmem) (inv_mem hh)

end TwistedBorel

end GroupScheme
end AlgebraicGeometry
