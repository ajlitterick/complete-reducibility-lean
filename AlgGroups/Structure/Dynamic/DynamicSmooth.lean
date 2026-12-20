import AlgGroups.Foundations.IdentityComponent
import AlgGroups.Structure.Dynamic.DynamicScheme
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Filtration

/-!
# Smoothness, Tangent Spaces, Dynamic Subgroups, and the Open Cell Theorem

This file establishes the smoothness, dimension, and connectedness theory of linear algebraic
groups, their dynamic subgroups `P_G(c)`, `L_G(c)`, `U_G(c)`, diagonalizable centralizers
`C_G(D)`, and finite `p'`-fixed-point subgroups `G^Γ` over an algebraically closed field `k`:

1. **Generic Smoothness + Homogeneity (`smooth_of_reduced_hopfAlgebra`)**:
   Every reduced finite-type commutative Hopf algebra `A` over `k = k̄` is smooth
   (`Algebra.Smooth k A`, hence `Algebra.FormallySmooth k A`), proved characteristic-free via
   Mathlib's `Algebra.smoothLocus`, `Algebra.FormallySmooth.of_perfectField`, and left translation.

2. **Formal Smoothness implies Locally Domain & Reduced (`isReduced_of_formallySmooth`)**:
   For any finite-type formally smooth `k`-algebra `B` over `k = k̄` and maximal ideal `m`,
   `B ⧸ m^n ≃ₐ[k] k[X₁, ..., X_d] ⧸ (X)^n` for all `n ≥ 1`. By Krull's intersection theorem,
   `Localization.AtPrime m` is a domain for every maximal ideal `m`, and `B` is reduced.

3. **Square-Zero Infinitesimal Lifting (`AugDeriv`) and Smoothness of Subgroups**:
   * `formallySmooth_of_fixed_finite_p'_action`: fixed-point subgroup `G^Γ` for any finite group
     `Γ` of Hopf automorphisms with `(|Γ| : k) ≠ 0` is formally smooth, smooth, and reduced.
   * `formallySmooth_diagCentralizer`: scheme-theoretic centralizer `C_G(D)` of any diagonalizable
     group scheme `D = Spec k[M]` (in particular any torus `S` or cocharacter `c : 𝔾ₘ → G`) is
     formally smooth, smooth, and reduced (arbitrary characteristic!).
   * `formallySmooth_dynamicParabolic`, `formallySmooth_dynamicLevi`,
     `formallySmooth_dynamicUnipotent`: `P_G(c)`, `L_G(c)`, `U_G(c)` are all formally smooth,
     smooth, and reduced.

## References

* C. Chevalley, *Séminaire sur la classification des groupes de Lie algébriques*.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups* (2nd ed.), §2.1 (Proposition 2.1.8).
* A. Borel, *Linear Algebraic Groups* (2nd ed.), §§3, 9, 13.
* T. A. Springer, *Linear Algebraic Groups* (2nd ed.), §§4, 13.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u v

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### 1. Generic Smoothness + Homogeneity, and Formal Smoothness implies Reduced -/

section SmoothnessFoundations

private lemma ideal_pow_mono {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

private lemma ideal_pow_comap_le {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) (n : ℕ) : (I.comap f) ^ n ≤ (I ^ n).comap f := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.comap_top]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      change f (a * b) ∈ I ^ n * I
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih ha) hb
    · intro u v hu hv
      change f (u + v) ∈ I ^ n * I
      rw [map_add]
      exact (I ^ n * I).add_mem hu hv

/-- If `A` is a reduced ring and `p` is a minimal prime of `A`, then `Localization.AtPrime p` is
a field. -/
private lemma isField_localization_atPrime_of_mem_minimalPrimes {A : Type u} [CommRing A]
    [_root_.IsReduced A] {p : Ideal A} [p.IsPrime] (hp : p ∈ minimalPrimes A) :
    IsField (Localization.AtPrime p) := by
  have hred : _root_.IsReduced (Localization.AtPrime p) := ⟨fun x ⟨n, hn⟩ => by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl x
    have hpow : algebraMap A (Localization.AtPrime p) (a ^ n) = 0 := by
      rw [map_pow, ← hs, mul_pow, hn, zero_mul]
    rw [IsLocalization.map_eq_zero_iff p.primeCompl] at hpow
    obtain ⟨⟨t, ht⟩, hta⟩ := hpow
    dsimp only at hta
    have hta0 : t * a = 0 := by
      cases n with
      | zero =>
        simp only [pow_zero, mul_one] at hta
        exfalso; exact ht (hta ▸ p.zero_mem)
      | succ m =>
        refine IsReduced.eq_zero (t * a) ⟨m + 1, ?_⟩
        have hring : (t * a) ^ (m + 1) = t ^ m * (t * a ^ (m + 1)) := by ring
        rw [hring, hta, mul_zero]
    have ha0 : algebraMap A (Localization.AtPrime p) a = 0 :=
      (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) a).mpr ⟨⟨t, ht⟩, hta0⟩
    rw [ha0] at hs
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p) s
    have hxu : x * (u : Localization.AtPrime p) = 0 := by rwa [hu]
    simpa [mul_assoc] using congrArg (· * (u⁻¹ : (Localization.AtPrime p)ˣ).1) hxu⟩
  have hmax_bot : IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ := by
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero (R := Localization.AtPrime p), nilradical_eq_sInf]
    refine le_antisymm ?_ (sInf_le (IsLocalRing.maximalIdeal.isMaximal _).isPrime)
    refine le_sInf fun q hq => ?_
    have : q.IsPrime := hq
    have hq_le : q ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
      IsLocalRing.le_maximalIdeal hq.ne_top
    have hcomap_le : q.comap (algebraMap A (Localization.AtPrime p)) ≤ p := by
      intro a ha
      by_contra hap
      exact (IsLocalRing.notMem_maximalIdeal.mpr
        (IsLocalization.map_units (Localization.AtPrime p) (⟨a, hap⟩ : p.primeCompl))) (hq_le ha)
    have hcomap_eq : q.comap (algebraMap A (Localization.AtPrime p)) = p :=
      le_antisymm hcomap_le (hp.2 ⟨Ideal.IsPrime.comap _, bot_le⟩ hcomap_le)
    have hmap : q = Ideal.map (algebraMap A (Localization.AtPrime p))
        (q.comap (algebraMap A (Localization.AtPrime p))) := by
      refine le_antisymm (fun z hz => ?_) Ideal.map_comap_le
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl z
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p) s
      have ha_mem : a ∈ q.comap (algebraMap A (Localization.AtPrime p)) := by
        show algebraMap A (Localization.AtPrime p) a ∈ q
        rw [← hs]
        exact q.mul_mem_right _ hz
      have hz_eq : z = (u⁻¹ : (Localization.AtPrime p)ˣ).1 * algebraMap A (Localization.AtPrime p) a := by
        have h1 := congrArg (· * (u⁻¹ : (Localization.AtPrime p)ˣ).1) hs
        dsimp only at h1
        rw [← hu, mul_assoc, Units.mul_inv, mul_one] at h1
        rw [mul_comm, h1]
      rw [hz_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha_mem)
    rw [hmap, hcomap_eq, IsLocalization.AtPrime.map_eq_maximalIdeal]
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
  have hx_not : x ∉ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [hmax_bot, Ideal.mem_bot]; exact hx
  obtain ⟨u, rfl⟩ := (IsLocalRing.notMem_maximalIdeal.mp hx_not)
  exact ⟨(u⁻¹ : (Localization.AtPrime p)ˣ).1, u.mul_inv⟩

/-- **Generic Smoothness + Homogeneity**: every reduced finite-type commutative Hopf algebra `A`
over an algebraically closed field `k` is smooth (`Algebra.Smooth k A`). -/
theorem smooth_of_reduced_hopfAlgebra {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, inferInstance⟩
  rw [← Algebra.smoothLocus_eq_univ_iff]
  by_cases hnt : Nontrivial A
  · obtain ⟨m, hm_max, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m) bot_le
    have : p.IsPrime := hp_min.1.1
    have hp_smooth : (⟨p, hp_min.1.1⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A := by
      change Algebra.FormallySmooth k (Localization.AtPrime p)
      let _ : Field (Localization.AtPrime p) :=
        (isField_localization_atPrime_of_mem_minimalPrimes (p := p) hp_min).toField
      have : Algebra.EssFiniteType k A := Algebra.EssFiniteType.of_finiteType k A
      have : Algebra.EssFiniteType A (Localization.AtPrime p) :=
        Algebra.EssFiniteType.of_isLocalization _ p.primeCompl
      have : Algebra.EssFiniteType k (Localization.AtPrime p) :=
        Algebra.EssFiniteType.comp k A (Localization.AtPrime p)
      exact Algebra.FormallySmooth.of_perfectField
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hfp, hsub⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp_smooth
        (Algebra.isOpen_smoothLocus (R := k) (A := A))
    have hf_ne : f ≠ 0 := fun h0 => by
      have : f ∉ p := hfp
      exact this (h0 ▸ p.zero_mem)
    obtain ⟨g₀, hg₀⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hf_ne
    let g₀' : WithConv (A →ₐ[k] k) := WithConv.toConv g₀
    have hker₀_smooth : (⟨RingHom.ker g₀.toRingHom, RingHom.ker_isPrime g₀.toRingHom⟩ :
        PrimeSpectrum A) ∈ Algebra.smoothLocus k A :=
      hsub (by change f ∉ RingHom.ker g₀.toRingHom; simpa using hg₀)
    have hmax_smooth : ∀ (m : Ideal A) [m.IsMaximal],
        (⟨m, Ideal.IsMaximal.isPrime ‹_›⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A := by
      intro m hm
      obtain ⟨g, hg⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
      let g' : WithConv (A →ₐ[k] k) := WithConv.toConv g
      let τ : A ≃ₐ[k] A := leftTransAlgEquiv (g' * g₀'⁻¹)
      have hcomap : Ideal.comap τ.toRingHom (RingHom.ker g₀.toRingHom) = m := by
        rw [← hg]
        ext a
        have hcomp : g₀.comp (leftTransAlgHom (g' * g₀'⁻¹)) = g := by
          have h1 := comp_leftTransAlgHom g₀' (g' * g₀'⁻¹)
          rw [inv_mul_cancel_right] at h1
          exact h1
        change g₀ (leftTransAlgHom (g' * g₀'⁻¹) a) = 0 ↔ g a = 0
        rw [← AlgHom.comp_apply, hcomp]
      have : (RingHom.ker g₀.toRingHom).IsPrime := RingHom.ker_isPrime g₀.toRingHom
      have : Algebra.FormallySmooth k (Localization.AtPrime (RingHom.ker g₀.toRingHom)) :=
        hker₀_smooth
      change Algebra.FormallySmooth k (Localization.AtPrime m)
      have hsub_map : Submonoid.map τ.toRingEquiv.toMonoidHom m.primeCompl =
          (RingHom.ker g₀.toRingHom).primeCompl := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩ hy
          exact hx (hcomap ▸ hy)
        · intro hy
          refine ⟨τ.symm y, fun hmem => hy ?_, τ.apply_symm_apply y⟩
          rw [← hcomap] at hmem
          simpa using hmem
      let eLoc : Localization.AtPrime m ≃ₐ[k] Localization.AtPrime (RingHom.ker g₀.toRingHom) :=
        { IsLocalization.ringEquivOfRingEquiv (M := m.primeCompl)
            (T := (RingHom.ker g₀.toRingHom).primeCompl)
            (Localization.AtPrime m) (Localization.AtPrime (RingHom.ker g₀.toRingHom))
            τ.toRingEquiv hsub_map with
          commutes' := fun r => by
            change IsLocalization.ringEquivOfRingEquiv (M := m.primeCompl)
                (T := (RingHom.ker g₀.toRingHom).primeCompl)
                (Localization.AtPrime m) (Localization.AtPrime (RingHom.ker g₀.toRingHom))
                τ.toRingEquiv hsub_map
                (algebraMap A (Localization.AtPrime m) (algebraMap k A r)) =
              algebraMap A (Localization.AtPrime (RingHom.ker g₀.toRingHom)) (algebraMap k A r)
            rw [IsLocalization.ringEquivOfRingEquiv_eq]
            change algebraMap A _ (τ (algebraMap k A r)) = _
            rw [τ.commutes] }
      exact Algebra.FormallySmooth.of_equiv eLoc.symm
    ext q
    simp only [Set.mem_univ, iff_true]
    by_contra hq
    have hclosed : IsClosed (Algebra.smoothLocus k A)ᶜ :=
      (Algebra.isOpen_smoothLocus (R := k) (A := A)).isClosed_compl
    obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hm_not : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ (Algebra.smoothLocus k A)ᶜ := by
      rw [PrimeSpectrum.isClosed_iff_zeroLocus] at hclosed
      obtain ⟨I, hI⟩ := hclosed
      change q ∈ (Algebra.smoothLocus k A)ᶜ at hq
      rw [hI] at hq ⊢
      rw [PrimeSpectrum.mem_zeroLocus] at hq ⊢
      exact Set.Subset.trans hq hqm
    exact hm_not (hmax_smooth m)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    ext q
    exact False.elim (q.isPrime.ne_top (Subsingleton.elim _ _))

/-- A formally smooth finite-type algebra over a field is smooth (`Algebra.Smooth`). -/
lemma smooth_of_formallySmooth_finiteType {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra.FormallySmooth k B] :
    Algebra.Smooth k B :=
  ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

/-! #### Infinitesimal power-series isomorphism `B ⧸ m^n ≃ₐ[k] k[X₁, ..., X_d] ⧸ (X)^n` -/

/-- The augmentation ideal `(X₀, ..., X_{d-1})` of `MvPolynomial (Fin d) k`. -/
noncomputable def mvPolyAugIdeal (k : Type u) [CommRing k] (d : ℕ) :
    Ideal (MvPolynomial (Fin d) k) :=
  Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin d)))

private lemma mem_mvPolyAugIdeal_iff {k : Type u} [Field k] {d : ℕ}
    (p : MvPolynomial (Fin d) k) :
    p ∈ mvPolyAugIdeal k d ↔ p.coeff 0 = 0 := by
  let ev0 : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval (0 : Fin d → k)
  have hker : RingHom.ker ev0.toRingHom = mvPolyAugIdeal k d := by
    apply le_antisymm
    · intro q hq
      have hq0 : q.coeff 0 = 0 := by
        simpa [ev0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hq
      rw [q.as_sum]
      refine Ideal.sum_mem _ fun m hm => ?_
      have hm0 : m ≠ 0 := fun h0 => by
        rw [h0] at hm
        exact (MvPolynomial.mem_support_iff.mp hm) hq0
      obtain ⟨i, hi⟩ : ∃ i : Fin d, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      have hmon : MvPolynomial.monomial m (q.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single i 1) (q.coeff m) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        congr 2
        apply Finsupp.ext; intro j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [mvPolyAugIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [ev0]
  rw [← hker, RingHom.mem_ker]
  simp [ev0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

private lemma mem_mvPolyAugIdeal_pow_iff {k : Type u} [Field k] {d n : ℕ}
    (p : MvPolynomial (Fin d) k) :
    p ∈ (mvPolyAugIdeal k d) ^ n ↔ ∀ m : Fin d →₀ ℕ, m.degree < n → p.coeff m = 0 := by
  constructor
  · intro hp
    induction n generalizing p with
    | zero => intro m hm; omega
    | succ n ih =>
      rw [pow_succ'] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb m hm
        have ha0 : a.coeff 0 = 0 := (mem_mvPolyAugIdeal_iff a).mp ha
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        rw [Finset.mem_antidiagonal] at hxy
        by_cases hx0 : xy.1 = 0
        · rw [hx0, ha0, zero_mul]
        · have hx_pos : 0 < xy.1.degree := by
            by_contra h0
            have hdeg0 : xy.1.degree = 0 := by omega
            apply hx0; apply Finsupp.ext; intro i
            have : xy.1 i ≤ xy.1.degree := Finsupp.le_degree i xy.1
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          have hy_lt : xy.2.degree < n := by
            have hadd : (xy.1 + xy.2).degree = xy.1.degree + xy.2.degree :=
              map_add Finsupp.degree xy.1 xy.2
            rw [hxy] at hadd; omega
          rw [ih b hb xy.2 hy_lt, mul_zero]
      · intro x y hx hy m hm
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
  · intro h
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : n ≤ m.degree := by
      by_contra hlt; push Not at hlt
      exact (MvPolynomial.mem_support_iff.mp hm) (h m hlt)
    have hmon_mem : ∀ (k0 : ℕ) (e : Fin d →₀ ℕ) (r : k), k0 ≤ e.degree →
        MvPolynomial.monomial e r ∈ (mvPolyAugIdeal k d) ^ k0 := by
      intro k0
      induction k0 with
      | zero => intro e r _; simp
      | succ k0 ihk =>
        intro e r he
        have he_ne : e ≠ 0 := fun h0 => by rw [h0] at he; simp at he
        obtain ⟨i, hi⟩ : ∃ i : Fin d, e i ≠ 0 := by
          by_contra hall; push Not at hall; exact he_ne (Finsupp.ext hall)
        have he_eq : e = (e - Finsupp.single i 1) + Finsupp.single i 1 := by
          apply Finsupp.ext; intro j
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp [hj]
        have hdeg_sub : k0 ≤ (e - Finsupp.single i 1).degree := by
          have h1 := congrArg Finsupp.degree he_eq
          rw [map_add, Finsupp.degree_single] at h1
          omega
        have hmul : MvPolynomial.monomial e r =
            MvPolynomial.monomial (e - Finsupp.single i 1) r * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← he_eq]
        rw [hmul, pow_succ]
        exact Ideal.mul_mem_mul (ihk _ _ hdeg_sub) (Ideal.subset_span ⟨i, rfl⟩)
    exact hmon_mem n m (p.coeff m) hdeg

private lemma finite_mvPoly_quotient_augPow (k : Type u) [Field k] (d n : ℕ) :
    Module.Finite k (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) := by
  classical
  let S : Finset (Fin d →₀ ℕ) :=
    (Finset.univ.pi fun _ : Fin d => Finset.range n).image fun f =>
      Finsupp.equivFunOnFinite.symm fun i => f i (Finset.mem_univ i)
  let T : Finset (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) :=
    S.image fun m => Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial m 1)
  refine Module.Finite.of_fg_top ?_
  have htop : (⊤ : Submodule k (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n)) =
      Submodule.span k (T : Set _) := by
    refine le_antisymm ?_ le_top
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    let p_lt : MvPolynomial (Fin d) k :=
      ∑ m ∈ p.support with m.degree < n, MvPolynomial.monomial m (p.coeff m)
    have hdiff : p - p_lt ∈ (mvPolyAugIdeal k d) ^ n := by
      rw [mem_mvPolyAugIdeal_pow_iff]
      intro m hm
      rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hms : m ∈ p.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hms, hm⟩) hnot
      · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hms
        rw [h0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hms (h ▸ (Finset.mem_filter.mp hm').1)
        simp [hne]
    have heq : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p =
        Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p_lt := by
      rw [Ideal.Quotient.eq]; exact hdiff
    rw [heq]
    dsimp only [p_lt]
    rw [map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_lt : m.degree < n := (Finset.mem_filter.mp hm).2
    have hsmul : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial m (p.coeff m)) =
        p.coeff m • Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial m 1) := by
      change Ideal.Quotient.mkₐ k ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial m (p.coeff m)) =
        p.coeff m • Ideal.Quotient.mkₐ k ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial m 1)
      rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, ?_, rfl⟩)
    refine Finset.mem_image.mpr ⟨fun i _ => m i, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro i _
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Finsupp.le_degree i m) hm_lt
    · apply Finsupp.ext; intro i; simp
  rw [htop]
  exact Submodule.fg_span (Finset.finite_toSet T)

/-- **Power-series jet isomorphism** for a formally smooth finite-type algebra `B` over `k = k̄`:
at any maximal ideal `m` of `B`, there exist `d : ℕ` and `φ : k[X₁, ..., X_d] →ₐ[k] B` mapping
`X_i` into `m` such that `φ` induces a `k`-algebra isomorphism
`k[X₁, ..., X_d] ⧸ (X)^n ≃ₐ[k] B ⧸ m^n` for every `n : ℕ`! -/
theorem exists_mvPoly_quotient_equiv_of_formallySmooth {k B : Type u} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]
    (m : Ideal B) [m.IsMaximal] :
    ∃ (d : ℕ) (φ : MvPolynomial (Fin d) k →ₐ[k] B),
      (∀ i : Fin d, φ (MvPolynomial.X i) ∈ m) ∧
      ∀ n : ℕ, ∃ e : (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) ≃ₐ[k] (B ⧸ m ^ n),
        ∀ p : MvPolynomial (Fin d) k,
          e (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p) = Ideal.Quotient.mk (m ^ n) (φ p) := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨ε, hε⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  have hmem_m : ∀ b : B, b ∈ m ↔ ε b = 0 := fun b => by
    rw [← hε]; rfl
  have hsub_m : ∀ b : B, b - algebraMap k B (ε b) ∈ m := fun b => by
    rw [hmem_m, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  -- Step 1: `M₂ := m / m^2` as a finite-dimensional `k`-submodule of `B ⧸ m^2`.
  let M₂ : Submodule k (B ⧸ m ^ 2) := (m.map (Ideal.Quotient.mk (m ^ 2))).restrictScalars k
  have hM₂_fin : Module.Finite k M₂ := by
    obtain ⟨S, hS⟩ := (IsNoetherian.noetherian m)
    refine Module.Finite.of_fg_top ?_
    let T : Finset M₂ := S.attach.image fun s =>
      ⟨Ideal.Quotient.mk (m ^ 2) s.1, Ideal.mem_map_of_mem _ (hS ▸ Ideal.subset_span s.2)⟩
    have htop : (⊤ : Submodule k M₂) = Submodule.span k (T : Set M₂) := by
      refine le_antisymm ?_ le_top
      intro ⟨y, hy⟩ _
      have hy' : y ∈ Ideal.map (Ideal.Quotient.mk (m ^ 2)) (Ideal.span (S : Set B)) := by
        have hmap_eq := congrArg (Ideal.map (Ideal.Quotient.mk (m ^ 2))) hS.symm
        exact hmap_eq ▸ hy
      rw [Ideal.map_span] at hy'
      have hmem_span : ∀ z ∈ Ideal.span ((Ideal.Quotient.mk (m ^ 2)) '' (S : Set B)),
          ∃ hzm : z ∈ M₂, (⟨z, hzm⟩ : M₂) ∈ Submodule.span k (T : Set M₂) := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨s, hs, rfl⟩
          refine ⟨Ideal.mem_map_of_mem _ (hS ▸ Ideal.subset_span hs), Submodule.subset_span ?_⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
        · exact ⟨Submodule.zero_mem M₂, Submodule.zero_mem _⟩
        · rintro u v _ _ ⟨hu, hu'⟩ ⟨hv, hv'⟩
          exact ⟨M₂.add_mem hu hv, Submodule.add_mem _ hu' hv'⟩
        · rintro q u _ ⟨hu, hu'⟩
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hsmul_eq : Ideal.Quotient.mk (m ^ 2) b * u = (ε b) • u := by
            obtain ⟨a, ha, rfl⟩ : ∃ a ∈ m, Ideal.Quotient.mk (m ^ 2) a = u := by
              have : ∀ w ∈ Ideal.map (Ideal.Quotient.mk (m ^ 2)) m,
                  ∃ a ∈ m, Ideal.Quotient.mk (m ^ 2) a = w := by
                intro w hw
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
                · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
                · exact ⟨0, m.zero_mem, map_zero _⟩
                · rintro _ _ _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
                  exact ⟨a₁ + a₂, m.add_mem ha₁ ha₂, map_add _ _ _⟩
                · rintro r _ _ ⟨a, ha, rfl⟩
                  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
                  exact ⟨c * a, m.mul_mem_left c ha, by rw [smul_eq_mul, map_mul]⟩
              exact this _ hu
            have hdiff : b * a - algebraMap k B (ε b) * a ∈ m ^ 2 := by
              rw [← sub_mul, sq]
              exact Ideal.mul_mem_mul (hsub_m b) ha
            rw [Algebra.smul_def]
            change Ideal.Quotient.mk (m ^ 2) b * Ideal.Quotient.mk (m ^ 2) a =
              Ideal.Quotient.mk (m ^ 2) (algebraMap k B (ε b)) * Ideal.Quotient.mk (m ^ 2) a
            rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
            exact hdiff
          refine ⟨by rw [smul_eq_mul, hsmul_eq]; exact M₂.smul_mem (ε b) hu, ?_⟩
          have hsub_eq : (⟨Ideal.Quotient.mk (m ^ 2) b • u,
              by rw [smul_eq_mul, hsmul_eq]; exact M₂.smul_mem (ε b) hu⟩ : M₂) =
              (ε b) • (⟨u, hu⟩ : M₂) :=
            Subtype.ext (by change Ideal.Quotient.mk (m ^ 2) b * u = ε b • u; exact hsmul_eq)
          rw [hsub_eq]
          exact Submodule.smul_mem _ (ε b) hu'
      obtain ⟨_, hmem⟩ := hmem_span y hy'
      exact hmem
    rw [htop]
    exact Submodule.fg_span (Finset.finite_toSet T)
  -- Step 2: Pick a `k`-basis `b` of `M₂` and lifts `x : Fin d → B` in `m`.
  have : Module.Free k M₂ := Module.Free.of_divisionRing k M₂
  let d : ℕ := Module.finrank k M₂
  let b : Module.Basis (Fin d) k M₂ := Module.finBasis k M₂
  have hx_exists : ∀ i : Fin d, ∃ a ∈ m, Ideal.Quotient.mk (m ^ 2) a = (b i).1 := by
    intro i
    have hi : (b i).1 ∈ Ideal.map (Ideal.Quotient.mk (m ^ 2)) m := (b i).2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hi
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · exact ⟨0, m.zero_mem, map_zero _⟩
    · rintro _ _ _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
      exact ⟨a₁ + a₂, m.add_mem ha₁ ha₂, map_add _ _ _⟩
    · rintro r _ _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨c * a, m.mul_mem_left c ha, by rw [smul_eq_mul, map_mul]⟩
  let x : Fin d → B := fun i => (hx_exists i).choose
  have hx_mem : ∀ i : Fin d, x i ∈ m := fun i => (hx_exists i).choose_spec.1
  have hx_mk : ∀ i : Fin d, Ideal.Quotient.mk (m ^ 2) (x i) = (b i).1 :=
    fun i => (hx_exists i).choose_spec.2
  let φ : MvPolynomial (Fin d) k →ₐ[k] B := MvPolynomial.aeval x
  have hφ_X : ∀ i : Fin d, φ (MvPolynomial.X i) ∈ m := fun i => by
    simp only [φ, MvPolynomial.aeval_X]; exact hx_mem i
  have hφ_aug : ∀ p ∈ mvPolyAugIdeal k d, φ p ∈ m := by
    intro p hp
    have hle : mvPolyAugIdeal k d ≤ m.comap φ.toRingHom := by
      rw [mvPolyAugIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hφ_X i
    exact hle hp
  have hφ_pow : ∀ n : ℕ, ∀ p ∈ (mvPolyAugIdeal k d) ^ n, φ p ∈ m ^ n := by
    intro n p hp
    have hle : (mvPolyAugIdeal k d) ^ n ≤ (m ^ n).comap φ.toRingHom := by
      calc (mvPolyAugIdeal k d) ^ n ≤ (m.comap φ.toRingHom) ^ n :=
            ideal_pow_mono (fun q hq => hφ_aug q hq) n
        _ ≤ (m ^ n).comap φ.toRingHom := ideal_pow_comap_le _ _ _
    exact hle hp
  -- Induced maps `φ_n : (P ⧸ aug^n) →ₐ[k] (B ⧸ m^n)`.
  let φ_n : ∀ n : ℕ, (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) →ₐ[k] (B ⧸ m ^ n) :=
    fun n => Ideal.Quotient.liftₐ ((mvPolyAugIdeal k d) ^ n)
      ((Ideal.Quotient.mkₐ k (m ^ n)).comp φ)
      (fun p hp => by
        change Ideal.Quotient.mk (m ^ n) (φ p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hφ_pow n p hp)
  have hφ_n_mk : ∀ (n : ℕ) (p : MvPolynomial (Fin d) k),
      φ_n n (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p) = Ideal.Quotient.mk (m ^ n) (φ p) :=
    fun _ _ => rfl
  -- Helper: every `a ∈ m` is congruent mod `m^2` to `φ L` for some `L ∈ mvPolyAugIdeal k d`.
  have hm_lin : ∀ a ∈ m, ∃ L ∈ mvPolyAugIdeal k d, a - φ L ∈ m ^ 2 := by
    intro a ha
    let u : M₂ := ⟨Ideal.Quotient.mk (m ^ 2) a, Ideal.mem_map_of_mem _ ha⟩
    let L : MvPolynomial (Fin d) k := ∑ i : Fin d, MvPolynomial.C (b.repr u i) * MvPolynomial.X i
    refine ⟨L, Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hsum : u = ∑ i : Fin d, (b.repr u i) • b i := (b.sum_repr u).symm
    have hval := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    change Ideal.Quotient.mk (m ^ 2) a = ∑ i : Fin d, (b.repr u i) • (b i).1 at hval
    rw [hval]
    dsimp only [L, φ]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hx_mk i, Algebra.smul_def]
    rfl
  -- Step 3: Every `y ∈ m^n` lies in `φ (aug^n) + m^(n+1)`!
  have hm_pow_lin : ∀ (n : ℕ) (y : B), y ∈ m ^ n →
      ∃ p ∈ (mvPolyAugIdeal k d) ^ n, y - φ p ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro y _
      refine ⟨MvPolynomial.C (ε y), by simp, ?_⟩
      simpa [φ, pow_one] using hsub_m y
    | succ n ih =>
      intro y hy
      rw [pow_succ'] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        obtain ⟨L, hL, haL⟩ := hm_lin a ha
        obtain ⟨p, hp, hbp⟩ := ih b hb
        refine ⟨L * p, by rw [pow_succ']; exact Ideal.mul_mem_mul hL hp, ?_⟩
        have hdecomp : a * b - φ (L * p) = (a - φ L) * b + φ L * (b - φ p) := by
          rw [map_mul]; ring
        rw [hdecomp]
        refine (m ^ (n + 2)).add_mem ?_ ?_
        · have h1 : (a - φ L) * b ∈ m ^ 2 * m ^ n := Ideal.mul_mem_mul haL hb
          rwa [← pow_add, show 2 + n = n + 2 by omega] at h1
        · have h1 : φ L * (b - φ p) ∈ m * m ^ (n + 1) :=
            Ideal.mul_mem_mul (hφ_aug L hL) hbp
          rwa [← pow_succ'] at h1
      · rintro u v ⟨p, hp, hup⟩ ⟨q, hq, hvq⟩
        refine ⟨p + q, ((mvPolyAugIdeal k d) ^ (n + 1)).add_mem hp hq, ?_⟩
        have : u + v - φ (p + q) = (u - φ p) + (v - φ q) := by rw [map_add]; ring
        rw [this]
        exact (m ^ (n + 2)).add_mem hup hvq
  -- Step 4: `φ_n` is surjective for EVERY `n : ℕ`!
  have hφ_n_surj : ∀ n : ℕ, Function.Surjective (φ_n n) := by
    intro n
    induction n with
    | zero =>
      intro y
      refine ⟨0, ?_⟩
      obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨q, hq⟩ := ih (Ideal.Quotient.mk (m ^ n) a)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ_n_mk, Ideal.Quotient.eq] at hq
      have hdiff : a - φ p ∈ m ^ n := by
        simpa [neg_sub] using (m ^ n).neg_mem hq
      obtain ⟨r, hr, hdiff2⟩ := hm_pow_lin n (a - φ p) hdiff
      refine ⟨Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ (n + 1)) (p + r), ?_⟩
      rw [hφ_n_mk, Ideal.Quotient.eq]
      have : φ (p + r) - a = -((a - φ p) - φ r) := by rw [map_add]; ring
      rw [this]
      exact (m ^ (n + 1)).neg_mem hdiff2
  -- Step 5: `φ_2` is bijective!
  have hφ_2_bij : Function.Bijective (φ_n 2) := by
    refine ⟨?_, hφ_n_surj 2⟩
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hφ_n_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_mvPolyAugIdeal_pow_iff]
    let p_lin : MvPolynomial (Fin d) k :=
      MvPolynomial.C (p.coeff 0) + ∑ i : Fin d, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i
    have hp_diff : p - p_lin ∈ (mvPolyAugIdeal k d) ^ 2 := by
      rw [mem_mvPolyAugIdeal_pow_iff]
      intro e he
      rw [AddMonoidAlgebra.coeff_sub_apply]
      by_cases he0 : e.degree = 0
      · have he_eq : e = 0 := by
          apply Finsupp.ext; intro i
          have := Finsupp.le_degree i e; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        subst he_eq
        simp [p_lin, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
      · have he1 : e.degree = 1 := by omega
        obtain ⟨i, hi⟩ : ∃ i : Fin d, e = Finsupp.single i 1 := by
          obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, e i ≠ 0 := by
            by_contra hall; push Not at hall
            have : e = 0 := Finsupp.ext hall
            rw [this] at he1; simp at he1
          refine ⟨i, Finsupp.ext fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have hle : e j ≤ e.degree := Finsupp.le_degree j e
            simp; omega
          · by_contra hjne
            have hj0 : e j ≠ 0 := by simpa [hji] using hjne
            have h2 : e i + e j ≤ ∑ l ∈ e.support, e l := by
              calc e i + e j = ∑ l ∈ ({i, j} : Finset (Fin d)), e l := by
                    rw [Finset.sum_pair (Ne.symm hji)]
                _ ≤ ∑ l ∈ e.support, e l := Finset.sum_le_sum_of_subset (by
                    intro l hl
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
                    rcases hl with rfl | rfl
                    · exact Finsupp.mem_support_iff.mpr hi_pos
                    · exact Finsupp.mem_support_iff.mpr hj0)
            rw [← Finsupp.degree_apply] at h2
            omega
        subst hi
        -- Recompute `p_lin.coeff (single i 1)`:
        simp only [p_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rw [ite_eq_right (fun h => by exfalso; have := congrArg (fun f : Fin d →₀ ℕ => f i) h; simp at this),
          zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
            hji (by have := congrArg (fun f : Fin d →₀ ℕ => f j) h; simp [hji] at this)
          simp [hne]
        · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
    have hplin_mem : φ p_lin ∈ m ^ 2 := by
      have h1 : φ p - φ p_lin ∈ m ^ 2 := by
        rw [← map_sub]; exact hφ_pow 2 _ hp_diff
      simpa using (m ^ 2).sub_mem hq h1
    -- Apply `ε` to show `p.coeff 0 = 0`:
    have hc0 : p.coeff 0 = 0 := by
      have hm_sub : m ^ 2 ≤ m := by rw [sq]; exact Ideal.mul_le_left
      have hε0 : ε (φ p_lin) = 0 := (hmem_m _).mp (hm_sub hplin_mem)
      simp only [p_lin, φ, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hε0
      have hsum0 : ∑ i : Fin d, p.coeff (Finsupp.single i 1) * ε (x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [(hmem_m _).mp (hx_mem i), mul_zero]
      rwa [hsum0, add_zero] at hε0
    -- Now in `M₂`, `∑ i, p.coeff (single i 1) • b i = 0`:
    have hlin0 : ∑ i : Fin d, p.coeff (Finsupp.single i 1) • b i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp_rw [Submodule.coe_smul]
      change ∑ i : Fin d, p.coeff (Finsupp.single i 1) • (b i).1 = 0
      have hmk0 : Ideal.Quotient.mk (m ^ 2) (φ p_lin) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hplin_mem
      simp only [p_lin, φ, hc0, map_zero, zero_add, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X] at hmk0
      rw [← hmk0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx_mk i, Algebra.smul_def]
      rfl
    have hci : ∀ i : Fin d, p.coeff (Finsupp.single i 1) = 0 := fun i => by
      have := congrArg (fun u => b.repr u i) hlin0
      simpa [map_sum, map_smul, Finset.sum_apply, Finsupp.single_apply] using this
    intro e he
    by_cases he0 : e.degree = 0
    · have he_eq : e = 0 := Finsupp.ext fun i => by
        have := Finsupp.le_degree i e; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rw [he_eq]; exact hc0
    · have he1 : e.degree = 1 := by omega
      obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, e i ≠ 0 := by
        by_contra hall; push Not at hall
        have : e = 0 := Finsupp.ext hall
        rw [this] at he1; simp at he1
      have he_eq : e = Finsupp.single i 1 := by
        apply Finsupp.ext; intro j
        by_cases hji : j = i
        · subst hji; have := Finsupp.le_degree j e; simp; omega
        · by_contra hjne
          have hj0 : e j ≠ 0 := by simpa [hji] using hjne
          have h2 : e i + e j ≤ ∑ l ∈ e.support, e l := by
            calc e i + e j = ∑ l ∈ ({i, j} : Finset (Fin d)), e l := by
                  rw [Finset.sum_pair (Ne.symm hji)]
              _ ≤ ∑ l ∈ e.support, e l := Finset.sum_le_sum_of_subset (by
                  intro l hl
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
                  rcases hl with rfl | rfl
                  · exact Finsupp.mem_support_iff.mpr hi_pos
                  · exact Finsupp.mem_support_iff.mpr hj0)
          rw [← Finsupp.degree_apply] at h2
          omega
      rw [he_eq]; exact hci i
  -- Step 6: Assemble the `k`-algebra isomorphism `e_n` for EVERY `n : ℕ`!
  refine ⟨d, φ, hφ_X, fun n => ?_⟩
  have hbij_n : Function.Bijective (φ_n n) := by
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun a b _ => ?_, hφ_n_surj 0⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · by_cases hn1 : n = 1
      · subst hn1
        refine ⟨?_, hφ_n_surj 1⟩
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [hφ_n_mk, Ideal.Quotient.eq_zero_iff_mem, pow_one, hmem_m] at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, mem_mvPolyAugIdeal_iff]
        have hεφ : ε (φ p) = p.coeff 0 := by
          have hp_aug : p - MvPolynomial.C (p.coeff 0) ∈ mvPolyAugIdeal k d := by
            rw [mem_mvPolyAugIdeal_iff, AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_C]
            simp
          have h1 : ε (φ (p - MvPolynomial.C (p.coeff 0))) = 0 :=
            (hmem_m _).mp (hφ_aug _ hp_aug)
          rw [map_sub, map_sub, show φ (MvPolynomial.C (p.coeff 0)) = algebraMap k B (p.coeff 0) by
            simp [φ], AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
          exact h1
        exact hεφ.symm.trans hq
      · -- Main case `n ≥ 2`: lift `e₂.symm ∘ mk₂` along `(P ⧸ aug^n) ↠ (P ⧸ aug^2)` using `FormallySmooth`!
        have hn2 : 2 ≤ n := by omega
        let e₂ : (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ 2) ≃ₐ[k] (B ⧸ m ^ 2) :=
          AlgEquiv.ofBijective (φ_n 2) hφ_2_bij
        let π₂ : (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) →ₐ[k]
            (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ 2) :=
          Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hn2)
        have hπ₂_surj : Function.Surjective π₂ :=
          Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hn2)
        have hker_nilp : IsNilpotent (RingHom.ker π₂.toRingHom) := by
          refine ⟨n, ?_⟩
          rw [Ideal.zero_eq_bot, eq_bot_iff]
          intro z hz
          have hker_le : RingHom.ker π₂.toRingHom ≤
              Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n)) (mvPolyAugIdeal k d) := by
            intro w hw
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
            have hp2 : p ∈ (mvPolyAugIdeal k d) ^ 2 :=
              Ideal.Quotient.eq_zero_iff_mem.mp hw
            have hp1 : p ∈ mvPolyAugIdeal k d := Ideal.pow_le_self (by omega : 2 ≠ 0) hp2
            exact Ideal.mem_map_of_mem _ hp1
          have hz' : z ∈ (Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
              (mvPolyAugIdeal k d)) ^ n := ideal_pow_mono hker_le n hz
          rw [← Ideal.map_pow] at hz'
          have hbot : Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
              ((mvPolyAugIdeal k d) ^ n) = ⊥ := by
            rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
            intro p hp
            change Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
          rwa [hbot] at hz'
        let ψ_n : B →ₐ[k] (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) :=
          Algebra.FormallySmooth.liftOfSurjective (e₂.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (m ^ 2)))
            π₂ hπ₂_surj hker_nilp
        have hψ_comp : ∀ b0 : B, π₂ (ψ_n b0) = e₂.symm (Ideal.Quotient.mk (m ^ 2) b0) := fun b0 =>
          AlgHom.congr_fun
            (Algebra.FormallySmooth.comp_liftOfSurjective
              (e₂.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (m ^ 2))) π₂ hπ₂_surj hker_nilp) b0
        -- `ψ_n` maps `m` into `aug / aug^n`!
        have hψ_m : ∀ a ∈ m, ψ_n a ∈
            Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n)) (mvPolyAugIdeal k d) := by
          intro a ha
          obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ_n a)
          rw [← hp]
          refine Ideal.mem_map_of_mem _ ?_
          have h2 : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ 2) p =
              e₂.symm (Ideal.Quotient.mk (m ^ 2) a) := by
            have := hψ_comp a
            rwa [← hp] at this
          have h3 : Ideal.Quotient.mk (m ^ 2) (φ p) = Ideal.Quotient.mk (m ^ 2) a := by
            have := congrArg e₂ h2
            simpa [e₂, hφ_n_mk] using this
          have hφp_m : φ p ∈ m := by
            have hdiff : φ p - a ∈ m ^ 2 := Ideal.Quotient.eq.mp h3
            have hdiff_m : φ p - a ∈ m := (by rw [sq]; exact Ideal.mul_le_left : m ^ 2 ≤ m) hdiff
            simpa using m.add_mem hdiff_m ha
          rw [mem_mvPolyAugIdeal_iff]
          have hp_aug : p - MvPolynomial.C (p.coeff 0) ∈ mvPolyAugIdeal k d := by
            rw [mem_mvPolyAugIdeal_iff, AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_C]
            simp
          have h1 : ε (φ (p - MvPolynomial.C (p.coeff 0))) = 0 :=
            (hmem_m _).mp (hφ_aug _ hp_aug)
          rw [map_sub, map_sub, show φ (MvPolynomial.C (p.coeff 0)) = algebraMap k B (p.coeff 0) by
            simp [φ], AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
            (hmem_m _).mp hφp_m, zero_sub, neg_eq_zero] at h1
          exact h1
        -- Hence `ψ_n` kills `m^n`, inducing `ψbar : (B ⧸ m^n) →ₐ[k] (P ⧸ aug^n)`.
        have hψ_mn : ∀ a ∈ m ^ n, ψ_n a = 0 := by
          intro a ha
          have hle : m ^ n ≤ (Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
              (mvPolyAugIdeal k d) ^ n).comap ψ_n.toRingHom := by
            calc m ^ n ≤ (Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
                  (mvPolyAugIdeal k d)).comap ψ_n.toRingHom ^ n :=
                ideal_pow_mono (fun b hb => hψ_m b hb) n
              _ ≤ _ := ideal_pow_comap_le _ _ _
          have ha' : ψ_n a ∈ Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
              ((mvPolyAugIdeal k d) ^ n) := by
            rw [Ideal.map_pow]; exact hle ha
          have hbot : Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
              ((mvPolyAugIdeal k d) ^ n) = ⊥ := by
            rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
            intro p hp
            change Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
          rw [hbot, Ideal.mem_bot] at ha'
          exact ha'
        let ψbar : (B ⧸ m ^ n) →ₐ[k] (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) :=
          Ideal.Quotient.liftₐ (m ^ n) ψ_n hψ_mn
        -- Prove `ψ_n` is surjective by downward induction on degree `j = n, n-1, ..., 0`!
        have hψ_xi : ∀ i : Fin d,
            Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.X i) - ψ_n (x i) ∈
              Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n)) ((mvPolyAugIdeal k d) ^ 2) := by
          intro i
          obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ_n (x i))
          rw [← hp, ← map_sub]
          refine Ideal.mem_map_of_mem _ ?_
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          have h1 : π₂ (ψ_n (x i)) = Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ 2) (MvPolynomial.X i) := by
            rw [hψ_comp]
            apply e₂.injective
            rw [e₂.apply_symm_apply]
            change Ideal.Quotient.mk (m ^ 2) (x i) = Ideal.Quotient.mk (m ^ 2) (φ (MvPolynomial.X i))
            simp [φ]
          rw [← hp] at h1
          exact h1.symm
        have hψ_aug_pow : ∀ k' : ℕ, ∀ p ∈ (mvPolyAugIdeal k d) ^ (n - k'),
            Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p ∈ Set.range ψ_n := by
          intro k'
          induction k' with
          | zero =>
            intro p hp
            rw [Nat.sub_zero] at hp
            refine ⟨0, ?_⟩
            rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
            exact hp
          | succ k' ih =>
            have hrange_add : ∀ {u v}, u ∈ Set.range ψ_n → v ∈ Set.range ψ_n →
                u + v ∈ Set.range ψ_n := by
              rintro _ _ ⟨a, rfl⟩ ⟨b0, rfl⟩; exact ⟨a + b0, map_add ψ_n a b0⟩
            have hrange_smul : ∀ (c : k) {u}, u ∈ Set.range ψ_n → c • u ∈ Set.range ψ_n := by
              rintro c _ ⟨a, rfl⟩; exact ⟨c • a, map_smul ψ_n c a⟩
            have hrange_sub : ∀ {u v}, u ∈ Set.range ψ_n → v ∈ Set.range ψ_n →
                u - v ∈ Set.range ψ_n := by
              rintro _ _ ⟨a, rfl⟩ ⟨b0, rfl⟩; exact ⟨a - b0, map_sub ψ_n a b0⟩
            intro p hp
            by_cases hk : n ≤ k'
            · have h0 : n - (k' + 1) = 0 := by omega
              have h0' : n - k' = 0 := by omega
              rw [h0] at hp; rw [h0'] at ih; exact ih p hp
            · set j := n - (k' + 1)
              have hj1 : j + 1 = n - k' := by omega
              -- Decompose `p = sum of monomials of degree ≥ j`:
              rw [p.as_sum, map_sum]
              have hsum_mem : ∀ (S : Finset (Fin d →₀ ℕ)) (f : (Fin d →₀ ℕ) → _),
                  (∀ e ∈ S, f e ∈ Set.range ψ_n) → (∑ e ∈ S, f e) ∈ Set.range ψ_n := by
                intro S f hf
                classical
                induction S using Finset.induction_on with
                | empty => exact ⟨0, map_zero ψ_n⟩
                | insert a s ha ihs =>
                  rw [Finset.sum_insert ha]
                  exact hrange_add (hf a (Finset.mem_insert_self a s))
                    (ihs fun e he => hf e (Finset.mem_insert_of_mem he))
              refine hsum_mem p.support _ fun e he => ?_
              have he_deg : j ≤ e.degree := by
                by_contra hlt; push Not at hlt
                exact (MvPolynomial.mem_support_iff.mp he) ((mem_mvPolyAugIdeal_pow_iff p).mp hp e hlt)
              by_cases hgt : j + 1 ≤ e.degree
              · exact ih (MvPolynomial.monomial e (p.coeff e))
                  ((mem_mvPolyAugIdeal_pow_iff _).mpr fun e' he' => by
                    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => by rw [h] at hgt; omega)])
              · -- `e.degree = j`: write `monomial e 1 = ∏ i, X i ^ e i` and compare with `∏ i, ψ_n (x i) ^ e i`!
                have hej : e.degree = j := by omega
                have hlist_mem : ∀ l' : List (Fin d),
                    (l'.map (MvPolynomial.X (R := k))).prod ∈ (mvPolyAugIdeal k d) ^ l'.length := by
                  intro l'
                  induction l' with
                  | nil => simp
                  | cons a t ih_t =>
                    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
                    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨a, rfl⟩) ih_t
                have hprod_diff : ∀ (l : List (Fin d)),
                    Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (l.map (MvPolynomial.X (R := k))).prod -
                      ψ_n (l.map x).prod ∈
                      Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
                        ((mvPolyAugIdeal k d) ^ (l.length + 1)) := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons i tl ihtl =>
                    simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons]
                    have hsplit :
                        Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.X i) *
                          Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (tl.map (MvPolynomial.X (R := k))).prod -
                        ψ_n (x i) * ψ_n (tl.map x).prod =
                        (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.X i) - ψ_n (x i)) *
                          Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (tl.map (MvPolynomial.X (R := k))).prod +
                        ψ_n (x i) *
                          (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (tl.map (MvPolynomial.X (R := k))).prod -
                            ψ_n (tl.map x).prod) := by ring
                    rw [hsplit]
                    refine Ideal.add_mem _ ?_ ?_
                    · have h1 := Ideal.mul_mem_mul (hψ_xi i) (Ideal.mem_map_of_mem
                        (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n)) (hlist_mem tl))
                      rw [← Ideal.map_mul, ← pow_add, show 2 + tl.length = tl.length + 1 + 1 by omega] at h1
                      exact h1
                    · have h1 := Ideal.mul_mem_mul (hψ_m (x i) (hx_mem i)) ihtl
                      rw [← Ideal.map_mul, ← pow_succ'] at h1
                      exact h1
                -- Build a list `l` of length `e.degree = j` whose product of `X i` is `monomial e 1`:
                let l : List (Fin d) := (Finset.univ.toList).flatMap fun i => List.replicate (e i) i
                have hl_len : l.length = j := by
                  rw [← hej, List.length_flatMap]
                  simp only [List.length_replicate]
                  have hsum_list : (Finset.univ.toList.map fun i : Fin d => e i).sum = ∑ i : Fin d, e i := by
                    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
                  rw [hsum_list, Finsupp.degree_apply]
                  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
                    Finsupp.notMem_support_iff.mp hi).symm
                have hl_prod : (l.map (MvPolynomial.X (R := k))).prod = MvPolynomial.monomial e 1 := by
                  have hflat : ∀ L : List (Fin d),
                      ((L.flatMap fun i => List.replicate (e i) i).map (MvPolynomial.X (R := k))).prod =
                      (L.map fun i => (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ (e i)).prod := by
                    intro L
                    induction L with
                    | nil => simp
                    | cons a t ihL =>
                      simp only [List.flatMap_cons, List.map_append, List.prod_append,
                        List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate, ihL]
                  have hprod_list : (Finset.univ.toList.map fun i : Fin d =>
                        (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ (e i)).prod =
                      ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ (e i) := by
                    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
                  rw [hflat, hprod_list]
                  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
                  exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
                    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
                have hdiff_mem := hprod_diff l
                rw [hl_len, hl_prod, hj1] at hdiff_mem
                have hdiff_range : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e 1) -
                    ψ_n (l.map x).prod ∈ Set.range ψ_n := by
                  have hmap_eq : ∀ z ∈ Ideal.map (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n))
                      ((mvPolyAugIdeal k d) ^ (n - k')), ∃ q ∈ (mvPolyAugIdeal k d) ^ (n - k'),
                        Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) q = z := by
                    intro z hz
                    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
                    · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
                    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
                    · rintro _ _ _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
                      exact ⟨q₁ + q₂, Ideal.add_mem _ hq₁ hq₂, map_add _ _ _⟩
                    · rintro r _ _ ⟨q, hq, rfl⟩
                      obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
                      exact ⟨r0 * q, Ideal.mul_mem_left _ r0 hq, by rw [smul_eq_mul, map_mul]⟩
                  obtain ⟨q, hq, hqz⟩ := hmap_eq _ hdiff_mem
                  rw [← hqz]; exact ih q hq
                have hmon1_range : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e 1) ∈
                    Set.range ψ_n := by
                  have := hrange_add hdiff_range ⟨(l.map x).prod, rfl⟩
                  simpa using this
                have hsmul_mon : Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e (p.coeff e)) =
                    p.coeff e • Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e 1) := by
                  change Ideal.Quotient.mkₐ k ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e (p.coeff e)) =
                    p.coeff e • Ideal.Quotient.mkₐ k ((mvPolyAugIdeal k d) ^ n) (MvPolynomial.monomial e 1)
                  rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
                rw [hsmul_mon]
                exact hrange_smul (p.coeff e) hmon1_range
        have hψbar_surj : Function.Surjective ψbar := by
          intro z
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨b0, hb0⟩ := hψ_aug_pow n p (by rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
          exact ⟨Ideal.Quotient.mk (m ^ n) b0, hb0⟩
        -- Compare finite `k`-vector space dimensions via `ψbar ∘ φ_n`!
        have : Module.Finite k (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) :=
          finite_mvPoly_quotient_augPow k d n
        have hcomp_surj : Function.Surjective ((ψbar.comp (φ_n n)).toLinearMap) :=
          hψbar_surj.comp (hφ_n_surj n)
        have hcomp_inj : Function.Injective ((ψbar.comp (φ_n n)).toLinearMap) :=
          LinearMap.injective_iff_surjective.mpr hcomp_surj
        exact ⟨Function.Injective.of_comp hcomp_inj, hφ_n_surj n⟩
  exact ⟨AlgEquiv.ofBijective (φ_n n) hbij_n, fun p => rfl⟩

/-- Every maximal ideal localization of a formally smooth finite-type algebra over `k = k̄` is an
integral domain (`IsDomain (Localization.AtPrime m)`). -/
theorem isDomain_localization_atPrime_of_formallySmooth {k B : Type u} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]
    (m : Ideal B) [m.IsMaximal] :
    IsDomain (Localization.AtPrime m) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨d, φ, hφ_X, he⟩ := exists_mvPoly_quotient_equiv_of_formallySmooth (k := k) m
  let R := Localization.AtPrime m
  let mR := IsLocalRing.maximalIdeal R
  -- Canonical isomorphism `B ⧸ m^n ≃ₐ[k] R ⧸ mR^n`!
  have hloc_quot : ∀ n : ℕ, ∃ qIso : (B ⧸ m ^ n) ≃ₐ[k] (R ⧸ mR ^ n),
      ∀ b : B, qIso (Ideal.Quotient.mk (m ^ n) b) = Ideal.Quotient.mk (mR ^ n) (algebraMap B R b) := by
    intro n
    -- Every `s ∉ m` is a unit in `B ⧸ m^n`!
    have hs_unit : ∀ s ∈ m.primeCompl, IsUnit (Ideal.Quotient.mk (m ^ n) s) := by
      intro s hs
      have hsup : Ideal.span {s} ⊔ m = ⊤ := by
        by_contra hne
        have heq := (‹m.IsMaximal›.eq_of_le hne le_sup_right).symm
        exact hs (heq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsup
      obtain ⟨u, hu, r, hr, hur⟩ := hsup
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨t, rfl⟩ := hu
      -- `1 - s * t = r ∈ m`, so `r^n ∈ m^n`, and `s * t * (1 + r + ... + r^(n-1)) = 1 - r^n ≡ 1 mod m^n`!
      have hst : (1 : B ⧸ m ^ n) - Ideal.Quotient.mk (m ^ n) (s * t) = Ideal.Quotient.mk (m ^ n) r := by
        rw [← map_one (Ideal.Quotient.mk (m ^ n)), ← map_sub]
        congr 1; linear_combination -hur
      have hrn : Ideal.Quotient.mk (m ^ n) r ^ n = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hr n
      have hgeom : (1 - Ideal.Quotient.mk (m ^ n) r) *
          (∑ j ∈ Finset.range n, Ideal.Quotient.mk (m ^ n) r ^ j) = 1 := by
        have := geom_sum_mul_neg (Ideal.Quotient.mk (m ^ n) r) n
        rw [mul_comm, hrn, sub_zero] at this
        exact this
      have hprod : Ideal.Quotient.mk (m ^ n) s *
          (Ideal.Quotient.mk (m ^ n) t * ∑ j ∈ Finset.range n, Ideal.Quotient.mk (m ^ n) r ^ j) = 1 := by
        rw [← mul_assoc, ← map_mul, show Ideal.Quotient.mk (m ^ n) (s * t) =
            1 - Ideal.Quotient.mk (m ^ n) r by linear_combination -hst]
        exact hgeom
      exact IsUnit.of_mul_eq_one _ hprod
    let toQ : R →+* (B ⧸ m ^ n) := IsLocalization.lift (M := m.primeCompl)
      (g := Ideal.Quotient.mk (m ^ n)) (fun y => hs_unit y.1 y.2)
    have htoQ_alg : ∀ b : B, toQ (algebraMap B R b) = Ideal.Quotient.mk (m ^ n) b := fun b =>
      IsLocalization.lift_eq (fun y => hs_unit y.1 y.2) b
    have htoQ_mR : ∀ x ∈ mR ^ n, toQ x = 0 := by
      have hmR_eq : mR = Ideal.map (algebraMap B R) m :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := R) m).symm
      rw [hmR_eq, ← Ideal.map_pow]
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, rfl⟩
        rw [htoQ_alg, Ideal.Quotient.eq_zero_iff_mem]; exact ha
      · exact map_zero toQ
      · intro _ _ _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro c _ _ hu; rw [smul_eq_mul, map_mul, hu, mul_zero]
    let fromLoc : (R ⧸ mR ^ n) →+* (B ⧸ m ^ n) := Ideal.Quotient.lift (mR ^ n) toQ htoQ_mR
    let toLoc : (B ⧸ m ^ n) →ₐ[k] (R ⧸ mR ^ n) :=
      Ideal.Quotient.liftₐ (m ^ n)
        ((Ideal.Quotient.mkₐ k (mR ^ n)).comp (IsScalarTower.toAlgHom k B R))
        (fun a ha => by
          change Ideal.Quotient.mk (mR ^ n) (algebraMap B R a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hmR_eq : mR = Ideal.map (algebraMap B R) m :=
            (IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := R) m).symm
          rw [hmR_eq, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ ha)
    have hleft : ∀ y : B ⧸ m ^ n, fromLoc (toLoc y) = y := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change toQ (algebraMap B R b) = Ideal.Quotient.mk (m ^ n) b
      exact htoQ_alg b
    have hright : ∀ z : R ⧸ mR ^ n, toLoc (fromLoc z) = z := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hcomp : toLoc.toRingHom.comp toQ = Ideal.Quotient.mk (mR ^ n) := by
        apply IsLocalization.ringHom_ext m.primeCompl
        ext b0
        change toLoc (toQ (algebraMap B R b0)) = Ideal.Quotient.mk (mR ^ n) (algebraMap B R b0)
        rw [htoQ_alg]; rfl
      exact RingHom.congr_fun hcomp x
    exact ⟨AlgEquiv.ofBijective toLoc ⟨Function.LeftInverse.injective hleft,
      Function.RightInverse.surjective hright⟩, fun _ => rfl⟩
  -- Combine `e_n` and `qIso_n` into `ψ_n : (P ⧸ aug^n) ≃ₐ[k] (R ⧸ mR^n)`!
  have hiso : ∀ n : ℕ, ∃ E : (MvPolynomial (Fin d) k ⧸ (mvPolyAugIdeal k d) ^ n) ≃ₐ[k] (R ⧸ mR ^ n),
      ∀ p : MvPolynomial (Fin d) k,
        E (Ideal.Quotient.mk ((mvPolyAugIdeal k d) ^ n) p) =
          Ideal.Quotient.mk (mR ^ n) (algebraMap B R (φ p)) := fun n => by
    obtain ⟨e1, he1⟩ := he n
    obtain ⟨e2, he2⟩ := hloc_quot n
    exact ⟨e1.trans e2, fun p => by simp [he1, he2]⟩
  -- Show `R` has no zero divisors via Krull's intersection theorem!
  have hkrull : ⨅ n : ℕ, mR ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing mR (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    rcases hne with ⟨ha0, hb0⟩
    have hnot_all : ∀ x : R, x ≠ 0 → ∃ N : ℕ, x ∉ mR ^ N := fun x hx => by
      by_contra hall; push Not at hall
      have : x ∈ ⨅ n : ℕ, mR ^ n := Ideal.mem_iInf.mpr hall
      rw [hkrull, Ideal.mem_bot] at this
      exact hx this
    classical
    have ha_ex := hnot_all a ha0
    have hb_ex := hnot_all b hb0
    set Na := Nat.find ha_ex
    set Nb := Nat.find hb_ex
    have hNa_pos : 0 < Na := by
      by_contra h0
      have hNa0 : Na = 0 := by omega
      have hspec : a ∉ mR ^ Na := Nat.find_spec ha_ex
      rw [hNa0, pow_zero, Ideal.one_eq_top] at hspec
      exact hspec Submodule.mem_top
    have hNb_pos : 0 < Nb := by
      by_contra h0
      have hNb0 : Nb = 0 := by omega
      have hspec : b ∉ mR ^ Nb := Nat.find_spec hb_ex
      rw [hNb0, pow_zero, Ideal.one_eq_top] at hspec
      exact hspec Submodule.mem_top
    let r := Na - 1
    let s := Nb - 1
    have ha_in : a ∈ mR ^ r := not_not.mp (Nat.find_min ha_ex (by omega))
    have ha_out : a ∉ mR ^ (r + 1) := by
      rw [show r + 1 = Na by omega]; exact Nat.find_spec ha_ex
    have hb_in : b ∈ mR ^ s := not_not.mp (Nat.find_min hb_ex (by omega))
    have hb_out : b ∉ mR ^ (s + 1) := by
      rw [show s + 1 = Nb by omega]; exact Nat.find_spec hb_ex
    let N := r + s + 1
    obtain ⟨E_N, hE_N⟩ := hiso N
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (E_N.symm (Ideal.Quotient.mk (mR ^ N) a))
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (E_N.symm (Ideal.Quotient.mk (mR ^ N) b))
    have hfa : Ideal.Quotient.mk (mR ^ N) (algebraMap B R (φ f)) = Ideal.Quotient.mk (mR ^ N) a := by
      rw [← hE_N f, hf, E_N.apply_symm_apply]
    have hgb : Ideal.Quotient.mk (mR ^ N) (algebraMap B R (φ g)) = Ideal.Quotient.mk (mR ^ N) b := by
      rw [← hE_N g, hg, E_N.apply_symm_apply]
    have hfa_diff : algebraMap B R (φ f) - a ∈ mR ^ N := Ideal.Quotient.eq.mp hfa
    have hgb_diff : algebraMap B R (φ g) - b ∈ mR ^ N := Ideal.Quotient.eq.mp hgb
    -- Show `f ∈ aug^r \ aug^(r+1)` and `g ∈ aug^s \ aug^(s+1)`!
    have hmem_aug : ∀ (t : ℕ) (ht : t ≤ N) (p : MvPolynomial (Fin d) k) (x : R),
        algebraMap B R (φ p) - x ∈ mR ^ N →
        (p ∈ (mvPolyAugIdeal k d) ^ t ↔ x ∈ mR ^ t) := by
      intro t ht p x hdiff
      obtain ⟨E_t, hE_t⟩ := hiso t
      have hdiff_t : algebraMap B R (φ p) - x ∈ mR ^ t := Ideal.pow_le_pow_right ht hdiff
      have hmk_eq : Ideal.Quotient.mk (mR ^ t) (algebraMap B R (φ p)) = Ideal.Quotient.mk (mR ^ t) x :=
        Ideal.Quotient.eq.mpr hdiff_t
      have hE_zero : ∀ z, E_t z = 0 ↔ z = 0 := fun z =>
        ⟨fun h => E_t.injective (h.trans (map_zero E_t).symm), fun h => h ▸ map_zero E_t⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem (I := (mvPolyAugIdeal k d) ^ t),
        ← hE_zero, hE_t, hmk_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hf_in : f ∈ (mvPolyAugIdeal k d) ^ r := (hmem_aug r (by omega) f a hfa_diff).mpr ha_in
    have hf_out : f ∉ (mvPolyAugIdeal k d) ^ (r + 1) :=
      mt (hmem_aug (r + 1) (by omega) f a hfa_diff).mp ha_out
    have hg_in : g ∈ (mvPolyAugIdeal k d) ^ s := (hmem_aug s (by omega) g b hgb_diff).mpr hb_in
    have hg_out : g ∉ (mvPolyAugIdeal k d) ^ (s + 1) :=
      mt (hmem_aug (s + 1) (by omega) g b hgb_diff).mp hb_out
    -- Lowest homogeneous components `f_r` and `g_s` are nonzero!
    let fr := MvPolynomial.homogeneousComponent r f
    let gs := MvPolynomial.homogeneousComponent s g
    have hfr_ne : fr ≠ 0 := by
      intro h0
      apply hf_out
      rw [mem_mvPolyAugIdeal_pow_iff]
      intro e he
      by_cases hlt : e.degree < r
      · exact (mem_mvPolyAugIdeal_pow_iff f).mp hf_in e hlt
      · have heq : e.degree = r := by omega
        have := congrArg (fun p : MvPolynomial (Fin d) k => p.coeff e) h0
        rw [MvPolynomial.coeff_homogeneousComponent] at this
        simpa [heq] using this
    have hgs_ne : gs ≠ 0 := by
      intro h0
      apply hg_out
      rw [mem_mvPolyAugIdeal_pow_iff]
      intro e he
      by_cases hlt : e.degree < s
      · exact (mem_mvPolyAugIdeal_pow_iff g).mp hg_in e hlt
      · have heq : e.degree = s := by omega
        have := congrArg (fun p : MvPolynomial (Fin d) k => p.coeff e) h0
        rw [MvPolynomial.coeff_homogeneousComponent] at this
        simpa [heq] using this
    have hprod_ne : fr * gs ≠ 0 := mul_ne_zero hfr_ne hgs_ne
    obtain ⟨e, he_ne⟩ : ∃ e : Fin d →₀ ℕ, (fr * gs).coeff e ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (MvPolynomial.ext _ _ hall)
    have he_deg : e.degree = r + s := by
      have hhom : (fr * gs).IsHomogeneous (r + s) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous r f).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous s g)
      have hwt := hhom he_ne
      change (Finsupp.weight (fun _ : Fin d => (1 : ℕ))) e = r + s at hwt
      rwa [← Finsupp.degree_eq_weight_one] at hwt
    -- Compute `(f * g).coeff e = (fr * gs).coeff e ≠ 0`!
    have hfg_coeff : (f * g).coeff e = (fr * gs).coeff e := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.mem_antidiagonal] at hxy
      have hdeg_add : xy.1.degree + xy.2.degree = r + s := by
        rw [← map_add Finsupp.degree, hxy, he_deg]
      dsimp only [fr, gs]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : xy.1.degree = r
      · have h2 : xy.2.degree = s := by omega
        simp [h1, h2]
      · by_cases hlt1 : xy.1.degree < r
        · rw [(mem_mvPolyAugIdeal_pow_iff f).mp hf_in xy.1 hlt1]
          simp [h1]
        · have hlt2 : xy.2.degree < s := by omega
          have hne2 : xy.2.degree ≠ s := by omega
          rw [(mem_mvPolyAugIdeal_pow_iff g).mp hg_in xy.2 hlt2]
          simp [hne2]
    have hfg_out : f * g ∉ (mvPolyAugIdeal k d) ^ N := by
      intro hmem
      exact he_ne (hfg_coeff ▸ (mem_mvPolyAugIdeal_pow_iff (f * g)).mp hmem e (by omega))
    -- Contradiction with `a * b = 0`!
    have hfg_zero : Ideal.Quotient.mk (mR ^ N) (algebraMap B R (φ (f * g))) = 0 := by
      rw [map_mul, map_mul, map_mul, hfa, hgb, ← map_mul, hab, map_zero]
    apply hfg_out
    have hE_zero : ∀ z, E_N z = 0 ↔ z = 0 := fun z =>
      ⟨fun h => E_N.injective (h.trans (map_zero E_N).symm), fun h => h ▸ map_zero E_N⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem (I := (mvPolyAugIdeal k d) ^ N), ← hE_zero, hE_N]
    exact hfg_zero⟩
  exact NoZeroDivisors.to_isDomain R

/-- **Formal smoothness implies reduced**: every formally smooth finite-type algebra `B` over an
algebraically closed field `k` is reduced (`_root_.IsReduced B`). -/
theorem isReduced_of_formallySmooth {k B : Type u} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Algebra.FormallySmooth k B] :
    _root_.IsReduced B := by
  refine ⟨fun b ⟨n, hn⟩ => ?_⟩
  by_contra hb0
  let ann : Ideal B := Ideal.span {c : B | c * b = 0}
  have hann_ne : ann ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one] at htop
    have h1 : (1 : B) * b = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
      · intro c hc; exact hc
      · simp
      · intro x y _ _ hx hy; rw [add_mul, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, mul_assoc, hx, mul_zero]
    rw [one_mul] at h1
    exact hb0 h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ann hann_ne
  have : IsDomain (Localization.AtPrime m) :=
    isDomain_localization_atPrime_of_formallySmooth (k := k) m
  have hloc_zero : algebraMap B (Localization.AtPrime m) b = 0 := by
    have hpow : (algebraMap B (Localization.AtPrime m) b) ^ n = 0 := by
      rw [← map_pow, hn, map_zero]
    exact IsReduced.eq_zero _ ⟨n, hpow⟩
  rw [IsLocalization.map_eq_zero_iff m.primeCompl] at hloc_zero
  obtain ⟨⟨c, hc⟩, hcb⟩ := hloc_zero
  exact hc (hle (Ideal.subset_span hcb))

end SmoothnessFoundations

/-! ### 2. Square-Zero Kernels (`AugDeriv`) and Smoothness of Subgroups -/

section SquareZeroLifting

/-- A `k`-linear derivation `D : A →ₗ[k] J` at the counit `ε : A → k` into an ideal `J` of a
commutative `k`-algebra `R` (intended with `J^2 = ⊥`). -/
structure AugDeriv (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]
    {R : Type u} [CommRing R] [Algebra k R] (J : Ideal R) where
  toLinearMap : A →ₗ[k] J
  leibniz : ∀ a b : A,
    toLinearMap (a * b) =
      Coalgebra.counit (R := k) a • toLinearMap b +
        Coalgebra.counit (R := k) b • toLinearMap a

namespace AugDeriv

variable {k A R : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
  [CommRing R] [Algebra k R] {J : Ideal R}

instance : FunLike (AugDeriv k A J) A J where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

instance : LinearMapClass (AugDeriv k A J) k A J where
  map_add D := D.toLinearMap.map_add
  map_smulₛₗ D := D.toLinearMap.map_smul

@[ext]
lemma ext {D₁ D₂ : AugDeriv k A J} (h : ∀ a, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

instance : AddCommGroup (AugDeriv k A J) where
  add D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.add_apply, D₁.leibniz, D₂.leibniz, smul_add]
        abel }
  zero :=
    { toLinearMap := 0
      leibniz := fun _ _ => by simp }
  neg D :=
    { toLinearMap := -D.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.neg_apply, D.leibniz, smul_neg, neg_add] }
  sub D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap - D₂.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.sub_apply, D₁.leibniz, D₂.leibniz, smul_sub]
        abel }
  nsmul n D :=
    { toLinearMap := n • D.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.smul_apply, D.leibniz, smul_add, smul_comm n] }
  zsmul n D :=
    { toLinearMap := n • D.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.smul_apply, D.leibniz, smul_add, smul_comm n] }
  add_assoc _ _ _ := by ext a; exact add_assoc _ _ _
  zero_add _ := by ext a; exact zero_add _
  add_zero _ := by ext a; exact add_zero _
  add_comm _ _ := by ext a; exact add_comm _ _
  neg_add_cancel _ := by ext a; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext a; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext a; exact zero_nsmul _
  nsmul_succ n D := by ext a; exact succ_nsmul _ n
  zsmul_zero' _ := by ext a; exact zero_zsmul _
  zsmul_succ' n D := by
    apply AugDeriv.ext; intro a
    change ((n + 1 : ℕ) : ℤ) • D a = ((n : ℕ) : ℤ) • D a + D a
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n D := by
    apply AugDeriv.ext; intro a
    change Int.negSucc n • D a = -(((n + 1 : ℕ) : ℤ) • D a)
    rw [negSucc_zsmul, natCast_zsmul]

instance : Module k (AugDeriv k A J) where
  smul c D :=
    { toLinearMap := c • D.toLinearMap
      leibniz := fun a b => by
        simp only [LinearMap.smul_apply, D.leibniz, smul_add, smul_comm c] }
  one_smul _ := by ext a; exact one_smul k _
  mul_smul _ _ _ := by ext a; exact mul_smul _ _ _
  smul_zero _ := by ext a; exact smul_zero _
  smul_add _ _ _ := by ext a; exact smul_add _ _ _
  add_smul _ _ _ := by ext a; exact add_smul _ _ _
  zero_smul _ := by ext a; exact zero_smul k _

@[simp] lemma toLinearMap_apply (D : AugDeriv k A J) (a : A) : D.toLinearMap a = D a := rfl
@[simp] lemma zero_apply (a : A) : (0 : AugDeriv k A J) a = 0 := rfl
@[simp] lemma add_apply (D₁ D₂ : AugDeriv k A J) (a : A) : (D₁ + D₂) a = D₁ a + D₂ a := rfl
@[simp] lemma neg_apply (D : AugDeriv k A J) (a : A) : (-D) a = -D a := rfl
@[simp] lemma sub_apply (D₁ D₂ : AugDeriv k A J) (a : A) : (D₁ - D₂) a = D₁ a - D₂ a := rfl
@[simp] lemma smul_apply (c : k) (D : AugDeriv k A J) (a : A) : (c • D) a = c • D a := rfl

lemma map_mul_leibniz (D : AugDeriv k A J) (a b : A) :
    D (a * b) = Coalgebra.counit (R := k) a • D b + Coalgebra.counit (R := k) b • D a :=
  D.leibniz a b

lemma map_algebraMap (D : AugDeriv k A J) (c : k) : D (algebraMap k A c) = 0 := by
  have h1 := D.map_mul_leibniz 1 1
  simp only [mul_one, Bialgebra.counit_one, one_smul] at h1
  have h10 : D 1 = 0 := by
    have : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h1.symm
    exact add_left_cancel this
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h10, smul_zero]

/-- Convert `D : AugDeriv k A J` into an element of `G(R)` reducing to `1` mod `J` (when `J^2 = ⊥`). -/
noncomputable def toConv (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) : WithConv (A →ₐ[k] R) :=
  WithConv.toConv
    { toFun := fun a => algebraMap k R (Coalgebra.counit (R := k) a) + (D a).1
      map_one' := by
        have h1 : D 1 = 0 := by simpa using D.map_algebraMap 1
        simp [Bialgebra.counit_one, h1]
      map_mul' := fun a b => by
        have hprod : (D a).1 * (D b).1 = 0 := by
          have hmem : (D a).1 * (D b).1 ∈ J ^ 2 := by
            rw [sq]; exact Ideal.mul_mem_mul (D a).2 (D b).2
          rwa [hJ, Ideal.mem_bot] at hmem
        have hleib : (D (a * b)).1 =
            algebraMap k R (Coalgebra.counit (R := k) a) * (D b).1 +
              algebraMap k R (Coalgebra.counit (R := k) b) * (D a).1 := by
          have := congrArg Subtype.val (D.map_mul_leibniz a b)
          simpa [Algebra.smul_def] using this
        rw [Bialgebra.counit_mul, map_mul, hleib]
        linear_combination -hprod
      map_zero' := by simp [map_zero]
      map_add' := fun a b => by
        simp only [map_add, Submodule.coe_add]; ring
      commutes' := fun r => by
        simp [Bialgebra.counit_algebraMap, D.map_algebraMap r] }

@[simp]
lemma toConv_apply (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) (a : A) :
    (D.toConv hJ).ofConv a = algebraMap k R (Coalgebra.counit (R := k) a) + (D a).1 := rfl

lemma toConv_ker (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) :
    convPost k A (Ideal.Quotient.mkₐ k J) (D.toConv hJ) = 1 := by
  apply WithConv.ext; apply AlgHom.ext; intro a
  rw [convPost_ofConv_apply]
  change Ideal.Quotient.mk J (algebraMap k R (Coalgebra.counit (R := k) a) + (D a).1) =
    Ideal.Quotient.mk J (algebraMap k R (Coalgebra.counit (R := k) a))
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (D a).2, add_zero]

lemma toConv_ker_conj (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) (d : WithConv (A →ₐ[k] R)) :
    convPost k A (Ideal.Quotient.mkₐ k J) (d * D.toConv hJ * d⁻¹) = 1 := by
  rw [map_mul, map_mul, map_inv, D.toConv_ker hJ, mul_one, mul_inv_cancel]

/-- Extract `D : AugDeriv k A J` from any `g ∈ ker (G(R) → G(R ⧸ J))` when `J^2 = ⊥`. -/
noncomputable def ofKer (hJ : J ^ 2 = ⊥) {g : WithConv (A →ₐ[k] R)}
    (hg : convPost k A (Ideal.Quotient.mkₐ k J) g = 1) : AugDeriv k A J :=
  have hmem : ∀ a : A, g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a) ∈ J := fun a => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hg) a
    rw [convPost_ofConv_apply] at h1
    exact h1
  { toLinearMap :=
      { toFun := fun a => ⟨g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a), hmem a⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add]; ring)
        map_smul' := fun c a => Subtype.ext (by
          change g.ofConv (c • a) - algebraMap k R (Coalgebra.counit (R := k) (c • a)) =
            c • (g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a))
          rw [map_smul, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
          ring) }
    leibniz := fun a b => by
      apply Subtype.ext
      have hprod : (g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a)) *
          (g.ofConv b - algebraMap k R (Coalgebra.counit (R := k) b)) = 0 := by
        have hmem2 : (g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a)) *
            (g.ofConv b - algebraMap k R (Coalgebra.counit (R := k) b)) ∈ J ^ 2 := by
          rw [sq]; exact Ideal.mul_mem_mul (hmem a) (hmem b)
        rwa [hJ, Ideal.mem_bot] at hmem2
      change g.ofConv (a * b) - algebraMap k R (Coalgebra.counit (R := k) (a * b)) =
        Coalgebra.counit (R := k) a • (g.ofConv b - algebraMap k R (Coalgebra.counit (R := k) b)) +
        Coalgebra.counit (R := k) b • (g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a))
      rw [map_mul, Bialgebra.counit_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
      linear_combination hprod }

lemma toConv_ofKer (hJ : J ^ 2 = ⊥) {g : WithConv (A →ₐ[k] R)}
    (hg : convPost k A (Ideal.Quotient.mkₐ k J) g = 1) :
    (ofKer hJ hg).toConv hJ = g := by
  apply WithConv.ext; apply AlgHom.ext; intro a
  change algebraMap k R (Coalgebra.counit (R := k) a) +
      (g.ofConv a - algebraMap k R (Coalgebra.counit (R := k) a)) = g.ofConv a
  ring

lemma ofKer_toConv (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) :
    ofKer hJ (D.toConv_ker hJ) = D := by
  apply AugDeriv.ext; intro a
  apply Subtype.ext
  change algebraMap k R (Coalgebra.counit (R := k) a) + (D a).1 -
      algebraMap k R (Coalgebra.counit (R := k) a) = (D a).1
  ring

/-- Group multiplication in `ker (G(R) → G(R ⧸ J))` corresponds to addition in `AugDeriv k A J`! -/
lemma toConv_add (hJ : J ^ 2 = ⊥) (D₁ D₂ : AugDeriv k A J) :
    (D₁ + D₂).toConv hJ = D₁.toConv hJ * D₂.toConv hJ := by
  apply WithConv.ext
  rw [AlgHom.convMul_def]
  apply AlgHom.toLinearMap_injective
  have hR_map : (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
      TensorProduct.map (D₁.toConv hJ).ofConv.toLinearMap (D₂.toConv hJ).ofConv.toLinearMap =
      (Algebra.ofId k R).toLinearMap ∘ₗ (LinearMap.mul' k k) ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := k) (A := A)) (Coalgebra.counit (R := k) (A := A)) +
      (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
        TensorProduct.map ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A))
          (J.subtype.restrictScalars k ∘ₗ D₂.toLinearMap) +
      (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
        TensorProduct.map (J.subtype.restrictScalars k ∘ₗ D₁.toLinearMap)
          ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A)) := by
    apply TensorProduct.ext'; intro a b
    have hprod : (D₁ a).1 * (D₂ b).1 = 0 := by
      have hmem : (D₁ a).1 * (D₂ b).1 ∈ J ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul (D₁ a).2 (D₂ b).2
      rwa [hJ, Ideal.mem_bot] at hmem
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.lmul'_apply_tmul, toConv_apply,
      LinearMap.mul'_apply, Algebra.ofId_apply, map_mul]
    change (algebraMap k R (Coalgebra.counit (R := k) a) + (D₁ a).1) *
        (algebraMap k R (Coalgebra.counit (R := k) b) + (D₂ b).1) =
      algebraMap k R (Coalgebra.counit (R := k) a) * algebraMap k R (Coalgebra.counit (R := k) b) +
        algebraMap k R (Coalgebra.counit (R := k) a) * (D₂ b).1 +
        (D₁ a).1 * algebraMap k R (Coalgebra.counit (R := k) b)
    linear_combination hprod
  ext a
  have hRHS_eq : ((WithConv.toConv ((Algebra.TensorProduct.lmul' k (S := R)).comp
      ((Algebra.TensorProduct.map (D₁.toConv hJ).ofConv (D₂.toConv hJ).ofConv).comp
        (Bialgebra.comulAlgHom k A)))).ofConv.toLinearMap) a =
      ((Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
        TensorProduct.map (D₁.toConv hJ).ofConv.toLinearMap (D₂.toConv hJ).ofConv.toLinearMap)
        (Coalgebra.comul (R := k) a) := rfl
  rw [hRHS_eq, hR_map]
  change algebraMap k R (Coalgebra.counit (R := k) a) + ((D₁ a).1 + (D₂ a).1) = _
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  have h1 : (LinearMap.mul' k k) (TensorProduct.map (Coalgebra.counit (R := k) (A := A))
      (Coalgebra.counit (R := k) (A := A)) (Coalgebra.comul (R := k) a)) =
      Coalgebra.counit (R := k) a := by
    have hcomp := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) a
    have h2 : (LinearMap.mul' k k) ∘ₗ TensorProduct.map (Coalgebra.counit (R := k) (A := A))
        (Coalgebra.counit (R := k) (A := A)) =
        Coalgebra.counit (R := k) (A := A) ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := A)).rTensor A := by
      apply TensorProduct.ext'; intro x y
      simp [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    exact (LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a)).trans (by
      simp)
  have h2 : (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap
      (TensorProduct.map ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A))
        (J.subtype.restrictScalars k ∘ₗ D₂.toLinearMap) (Coalgebra.comul (R := k) a)) =
      (D₂ a).1 := by
    have hmap : (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
        TensorProduct.map ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A))
          (J.subtype.restrictScalars k ∘ₗ D₂.toLinearMap) =
        (J.subtype.restrictScalars k ∘ₗ D₂.toLinearMap) ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).rTensor A := by
      apply TensorProduct.ext'; intro x y
      change algebraMap k R (Coalgebra.counit (R := k) x) * (D₂ y).1 =
        (D₂ (Coalgebra.counit (R := k) x • y)).1
      rw [map_smul, Submodule.coe_smul_of_tower, Algebra.smul_def]
    exact (LinearMap.congr_fun hmap (Coalgebra.comul (R := k) a)).trans (by
      simp)
  have h3 : (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap
      (TensorProduct.map (J.subtype.restrictScalars k ∘ₗ D₁.toLinearMap)
        ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A))
        (Coalgebra.comul (R := k) a)) =
      (D₁ a).1 := by
    have hmap : (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap ∘ₗ
        TensorProduct.map (J.subtype.restrictScalars k ∘ₗ D₁.toLinearMap)
          ((Algebra.ofId k R).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A)) =
        (J.subtype.restrictScalars k ∘ₗ D₁.toLinearMap) ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).lTensor A := by
      apply TensorProduct.ext'; intro x y
      change (D₁ x).1 * algebraMap k R (Coalgebra.counit (R := k) y) =
        (D₁ (Coalgebra.counit (R := k) y • x)).1
      rw [mul_comm, map_smul, Submodule.coe_smul_of_tower, Algebra.smul_def]
    exact (LinearMap.congr_fun hmap (Coalgebra.comul (R := k) a)).trans (by
      simp)
  rw [h1, h2, h3]
  change algebraMap k R (Coalgebra.counit (R := k) a) + ((D₁ a).1 + (D₂ a).1) =
    algebraMap k R (Coalgebra.counit (R := k) a) + (D₂ a).1 + (D₁ a).1
  ring

lemma toConv_zero (hJ : J ^ 2 = ⊥) : (0 : AugDeriv k A J).toConv hJ = 1 := by
  apply WithConv.ext; ext a; simp

lemma toConv_neg (hJ : J ^ 2 = ⊥) (D : AugDeriv k A J) :
    (-D).toConv hJ = (D.toConv hJ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← toConv_add, neg_add_cancel, toConv_zero]

lemma toConv_injective (hJ : J ^ 2 = ⊥) : Function.Injective (toConv (k := k) (A := A) hJ) := by
  intro D₁ D₂ h
  rw [← ofKer_toConv hJ D₁, ← ofKer_toConv hJ D₂]
  congr 1

end AugDeriv

private lemma bialgHom_counit_apply {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B) (a : A) :
    Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a :=
  LinearMap.congr_fun f.counit_comp a

private lemma bialgHom_map_comul {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (f : A →ₐc[k] B) (a : A) :
    Coalgebra.comul (R := k) (f a) =
      TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap (Coalgebra.comul (R := k) a) :=
  (CoalgHomClass.map_comp_comul_apply f a).symm

private lemma addMonoidAlgebra_mapAlgHom_comp {k R₁ R₂ R₃ : Type u} {M : Type v}
    [CommRing k] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra k R₁] [Algebra k R₂] [Algebra k R₃] [AddMonoid M]
    (g : R₂ →ₐ[k] R₃) (f : R₁ →ₐ[k] R₂) :
    (AddMonoidAlgebra.mapAlgHom M g).comp (AddMonoidAlgebra.mapAlgHom M f) =
      AddMonoidAlgebra.mapAlgHom M (g.comp f) := by
  apply AlgHom.ext; intro x
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  change (AddMonoidAlgebra.mapAlgHom M g (AddMonoidAlgebra.mapAlgHom M f x)).coeff m =
    (AddMonoidAlgebra.mapAlgHom M (g.comp f) x).coeff m
  rw [AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_mapAlgHom,
    AddMonoidAlgebra.coeff_mapAlgHom, AlgHom.comp_apply]

private lemma addMonoidAlgebra_coeff_sum {R : Type*} {M : Type*} [Semiring R] {α : Type*}
    (s : Finset α) (f : α → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma addMonoidAlgebra_single_sum {R : Type*} {M : Type*} [Semiring R] {α : Type*}
    (q : M) (s : Finset α) (f : α → R) :
    AddMonoidAlgebra.single q (∑ i ∈ s, f i) = ∑ i ∈ s, AddMonoidAlgebra.single q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.single_add, ih]

private lemma addMonoidAlgebra_as_sum {R : Type u} {M : Type v} [Semiring R]
    (p : AddMonoidAlgebra R M) :
    p = ∑ m ∈ p.coeff.support, AddMonoidAlgebra.single m (p.coeff m) := by
  classical
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
  rw [addMonoidAlgebra_coeff_sum]
  by_cases hn : n ∈ p.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro m _ hm; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm.symm]
    · intro hnot; exact absurd hn hnot
  · rw [Finsupp.notMem_support_iff.mp hn]
    exact (Finset.sum_eq_zero fun m hm => by
      have hne : m ≠ n := fun h => hn (h ▸ hm)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]).symm

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {α : Type*}
    (s : Finset α) (f : α → Polynomial R) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-! #### 2a. Smoothness of fixed-point subgroup `G^Γ` for any finite `p'`-group of Hopf automorphisms -/

/-- The fixed-point ideal of a family of `k`-algebra endomorphisms `ρ : Γ → (A →ₐ[k] A)`:
generated by `{ρ γ a - a | γ : Γ, a : A}`. -/
def fixedIdeal (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    {Γ : Type*} (ρ : Γ → (A →ₐ[k] A)) : Ideal A :=
  Ideal.span {x : A | ∃ (γ : Γ) (a : A), x = ρ γ a - a}

lemma killsIdeal_fixedIdeal_iff {k A T : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T] {Γ : Type*} (ρ : Γ → (A →ₐ[k] A))
    (g : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (fixedIdeal k A ρ) g ↔ ∀ γ : Γ, g.ofConv.comp (ρ γ) = g.ofConv := by
  rw [fixedIdeal, killsIdeal_span_iff]
  constructor
  · intro h γ
    ext a
    have ha := h _ ⟨γ, a, rfl⟩
    rw [map_sub, sub_eq_zero] at ha
    exact ha
  · rintro h _ ⟨γ, a, rfl⟩
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun (h γ) a

/-- If `Γ` acts on `A` by bialgebra automorphisms (`ρ : Γ → (A →ₐc[k] A)` with group action law),
then `fixedIdeal k A ρ` is a Hopf ideal! -/
lemma isHopfIdeal_fixedIdeal {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {Γ : Type*} (ρ : Γ → (A →ₐc[k] A)) :
    (fixedIdeal k A (fun γ => (ρ γ).toAlgHom)).IsHopfIdeal k := by
  refine isHopfIdeal_of_forall_subgroup k A _ fun T _ _ => ?_
  refine ⟨{
    carrier := {g | ∀ γ : Γ, g.ofConv.comp (ρ γ).toAlgHom = g.ofConv}
    one_mem' := fun γ => by
      ext a
      change algebraMap k T (Coalgebra.counit (R := k) (ρ γ a)) =
        algebraMap k T (Coalgebra.counit (R := k) a)
      rw [bialgHom_counit_apply]
    mul_mem' := fun {g₁ g₂} h₁ h₂ γ => by
      have hmul : WithConv.toConv ((g₁ * g₂).ofConv.comp (ρ γ).toAlgHom) =
          WithConv.toConv (g₁.ofConv.comp (ρ γ).toAlgHom) *
            WithConv.toConv (g₂.ofConv.comp (ρ γ).toAlgHom) := by
        apply WithConv.ext
        rw [AlgHom.convMul_def, AlgHom.convMul_def]
        apply AlgHom.toLinearMap_injective
        ext a
        change (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap
          ((TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap)
            (Coalgebra.comul (R := k) (ρ γ a))) =
          (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap
            ((TensorProduct.map (g₁.ofConv.comp (ρ γ).toAlgHom).toLinearMap
              (g₂.ofConv.comp (ρ γ).toAlgHom).toLinearMap) (Coalgebra.comul (R := k) a))
        rw [bialgHom_map_comul]
        congr 1
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
        rfl
      have hmul' := congrArg WithConv.ofConv hmul
      rw [h₁ γ, h₂ γ] at hmul'
      exact hmul'
    inv_mem' := fun {g} hg γ => by
      have hinv : WithConv.toConv ((g⁻¹).ofConv.comp (ρ γ).toAlgHom) =
          (WithConv.toConv (g.ofConv.comp (ρ γ).toAlgHom))⁻¹ := by
        apply WithConv.ext
        ext a
        change g.ofConv (HopfAlgebra.antipode k (ρ γ a)) =
          g.ofConv (ρ γ (HopfAlgebra.antipode k a))
        rw [bialgHom_map_antipode (ρ γ) a]
      have hinv' := congrArg WithConv.ofConv hinv
      rw [hg γ] at hinv'
      exact hinv'
  }, fun g => (killsIdeal_fixedIdeal_iff _ g).symm⟩

/-- **Smoothness of `G^Γ` for any finite `p'`-group `Γ` of bialgebra automorphisms**:
if `A` is formally smooth over `k` and `Γ` is a finite group with `(Fintype.card Γ : k) ≠ 0`
acting contravariantly on `A` by bialgebra automorphisms (`ρ (γ₁ * γ₂) a = ρ γ₂ (ρ γ₁ a)`),
then `A ⧸ fixedIdeal k A ρ` is formally smooth over `k` (hence smooth and reduced when `k = k̄`)! -/
theorem formallySmooth_of_fixed_finite_p'_action {k A : Type u} [Field k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FormallySmooth k A]
    {Γ : Type*} [Group Γ] [Fintype Γ] (hcard : (Fintype.card Γ : k) ≠ 0)
    (ρ : Γ → (A →ₐc[k] A))
    (_hρ_one : ∀ a : A, ρ 1 a = a)
    (hρ_mul : ∀ γ₁ γ₂ : Γ, ∀ a : A, ρ (γ₁ * γ₂) a = ρ γ₂ (ρ γ₁ a)) :
    Algebra.FormallySmooth k (A ⧸ fixedIdeal k A (fun γ => (ρ γ).toAlgHom)) := by
  let I := fixedIdeal k A (fun γ => (ρ γ).toAlgHom)
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ fbar
  -- Lift `fbar ∘ mk_I : A →ₐ[k] R ⧸ J` to `g₀ : WithConv (A →ₐ[k] R)` via formal smoothness of `A`!
  let gbar : WithConv (A →ₐ[k] R ⧸ J) := WithConv.toConv (fbar.comp (Ideal.Quotient.mkₐ k I))
  have hgbar_kills : KillsIdeal k A I gbar := fun x hx => by
    change fbar (Ideal.Quotient.mkₐ k I x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hgbar_fix : ∀ γ : Γ, gbar.ofConv.comp (ρ γ).toAlgHom = gbar.ofConv :=
    (killsIdeal_fixedIdeal_iff _ gbar).mp hgbar_kills
  let g₀ : WithConv (A →ₐ[k] R) :=
    WithConv.toConv (Algebra.FormallySmooth.lift J ⟨2, hJ⟩ gbar.ofConv)
  have hg₀_proj : convPost k A (Ideal.Quotient.mkₐ k J) g₀ = gbar := by
    apply WithConv.ext; ext a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2, hJ⟩ gbar.ofConv) a
  -- Define the left action `act γ g := g ∘ ρ γ` on `G(R)`!
  let act : Γ → WithConv (A →ₐ[k] R) → WithConv (A →ₐ[k] R) :=
    fun γ g => WithConv.toConv (g.ofConv.comp (ρ γ).toAlgHom)
  have hact_mul : ∀ γ g₁ g₂, act γ (g₁ * g₂) = act γ g₁ * act γ g₂ := fun γ g₁ g₂ => by
    apply WithConv.ext
    rw [AlgHom.convMul_def, AlgHom.convMul_def]
    apply AlgHom.toLinearMap_injective; ext a
    change (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap
      ((TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap)
        (Coalgebra.comul (R := k) (ρ γ a))) =
      (Algebra.TensorProduct.lmul' k (S := R)).toLinearMap
        ((TensorProduct.map (g₁.ofConv.comp (ρ γ).toAlgHom).toLinearMap
          (g₂.ofConv.comp (ρ γ).toAlgHom).toLinearMap) (Coalgebra.comul (R := k) a))
    rw [bialgHom_map_comul]
    congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  have hact_inv : ∀ γ g, act γ g⁻¹ = (act γ g)⁻¹ := fun γ g => by
    apply WithConv.ext; ext a
    change g.ofConv (HopfAlgebra.antipode k (ρ γ a)) =
      g.ofConv (ρ γ (HopfAlgebra.antipode k a))
    rw [bialgHom_map_antipode (ρ γ) a]
  have hact_comp : ∀ γ₁ γ₂ g, act γ₁ (act γ₂ g) = act (γ₁ * γ₂) g := fun γ₁ γ₂ g => by
    apply WithConv.ext; ext a
    change g.ofConv (ρ γ₂ (ρ γ₁ a)) = g.ofConv (ρ (γ₁ * γ₂) a)
    rw [hρ_mul]
  -- Action on `AugDeriv k A J`: `actD γ D a = D (ρ γ a)`!
  let actD : Γ → AugDeriv k A J →ₗ[k] AugDeriv k A J := fun γ =>
    { toFun := fun D =>
        { toLinearMap := D.toLinearMap ∘ₗ (ρ γ).toAlgHom.toLinearMap
          leibniz := fun a b => by
            change D (ρ γ (a * b)) = _
            rw [map_mul, D.map_mul_leibniz, bialgHom_counit_apply, bialgHom_counit_apply]
            rfl }
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl }
  have hact_toConv : ∀ γ (D : AugDeriv k A J), act γ (D.toConv hJ) = (actD γ D).toConv hJ := by
    intro γ D
    apply WithConv.ext; ext a
    change algebraMap k R (Coalgebra.counit (R := k) (ρ γ a)) + (D (ρ γ a)).1 =
      algebraMap k R (Coalgebra.counit (R := k) a) + (D (ρ γ a)).1
    rw [bialgHom_counit_apply]
  -- Define `u γ : AugDeriv k A J` corresponding to `act γ g₀ * g₀⁻¹ ∈ ker(G(R) → G(R/J))`!
  have hu_ker : ∀ γ : Γ, convPost k A (Ideal.Quotient.mkₐ k J) (act γ g₀ * g₀⁻¹) = 1 := fun γ => by
    rw [map_mul, map_inv]
    have hact_proj : convPost k A (Ideal.Quotient.mkₐ k J) (act γ g₀) = gbar := by
      apply WithConv.ext; ext a
      rw [convPost_ofConv_apply]
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hg₀_proj) (ρ γ a)
      rw [convPost_ofConv_apply] at h1
      change Ideal.Quotient.mkₐ k J (g₀.ofConv (ρ γ a)) = gbar.ofConv a
      rw [h1]
      exact AlgHom.congr_fun (hgbar_fix γ) a
    rw [hact_proj, hg₀_proj, mul_inv_cancel]
  let u : Γ → AugDeriv k A J := fun γ => AugDeriv.ofKer hJ (hu_ker γ)
  -- Cocycle identity: `actD τ (u γ) = u (τ * γ) - u τ`!
  have hcocycle : ∀ τ γ : Γ, actD τ (u γ) = u (τ * γ) - u τ := fun τ γ => by
    apply AugDeriv.toConv_injective hJ
    rw [← hact_toConv, AugDeriv.toConv_ofKer, sub_eq_add_neg, AugDeriv.toConv_add,
      AugDeriv.toConv_neg, AugDeriv.toConv_ofKer, AugDeriv.toConv_ofKer,
      hact_mul, hact_inv, hact_comp]
    group
  -- Average: `v := (|Γ| : k)⁻¹ • ∑ γ, u γ` satisfies `actD τ v = v - u τ`!
  let v : AugDeriv k A J := (Fintype.card Γ : k)⁻¹ • ∑ γ : Γ, u γ
  have hv_act : ∀ τ : Γ, actD τ v = v - u τ := fun τ => by
    dsimp only [v]
    rw [map_smul, map_sum]
    simp_rw [hcocycle τ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_sub, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
  -- Set `g := v.toConv hJ * g₀`! Then `g` is `Γ`-fixed and lifts `gbar`!
  let g : WithConv (A →ₐ[k] R) := v.toConv hJ * g₀
  have hg_fix : ∀ τ : Γ, act τ g = g := fun τ => by
    dsimp only [g]
    rw [hact_mul, hact_toConv, hv_act τ, sub_eq_add_neg, AugDeriv.toConv_add,
      AugDeriv.toConv_neg, AugDeriv.toConv_ofKer]
    group
  have hg_kills : KillsIdeal k A I g :=
    (killsIdeal_fixedIdeal_iff _ g).mpr fun τ => congrArg WithConv.ofConv (hg_fix τ)
  refine ⟨Ideal.Quotient.liftₐ I g.ofConv hg_kills, ?_⟩
  apply Ideal.Quotient.algHom_ext; ext a
  change Ideal.Quotient.mkₐ k J (g.ofConv a) = gbar.ofConv a
  have hproj : convPost k A (Ideal.Quotient.mkₐ k J) g = gbar := by
    dsimp only [g]
    rw [map_mul, AugDeriv.toConv_ker, one_mul, hg₀_proj]
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) g a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv hproj) a)

/-! #### 2b. Smoothness of diagonalizable centralizers `C_G(D)` (arbitrary characteristic!) -/

section DiagCentralizer

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
variable {M : Type u} [AddCommGroup M]

/-- The conjugation map `G(T) →* G(T[M])` induced by a bialgebra homomorphism
`φ : A →ₐc[k] AddMonoidAlgebra k M` (representing a homomorphism `DiagGroup k M ⟶ Spec A`). -/
noncomputable def diagCharT (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    WithConv (A →ₐ[k] AddMonoidAlgebra T M) :=
  WithConv.toConv ((AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T)).comp φ.toAlgHom)

/-- The conjugation orbit homomorphism `g ↦ d · g · d⁻¹` into `G(T[M])`. -/
noncomputable def diagOrbitHom (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    WithConv (A →ₐ[k] T) →* WithConv (A →ₐ[k] AddMonoidAlgebra T M) where
  toFun g := diagCharT T φ * convPost k A AddMonoidAlgebra.singleZeroAlgHom g * (diagCharT T φ)⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel]
  map_mul' g h := by rw [map_mul]; group

/-- The universal `D`-conjugation homomorphism `A →ₐ[k] AddMonoidAlgebra A M`. -/
noncomputable def diagUnivOrbit (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    A →ₐ[k] AddMonoidAlgebra A M :=
  (diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A))).ofConv

/-- The `m`-th weight coefficient `A →ₗ[k] A` of the universal `D`-conjugation. -/
noncomputable def diagConjCoeff (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) : A →ₗ[k] A where
  toFun a := (diagUnivOrbit φ a).coeff m
  map_add' a b := by simp [diagUnivOrbit]
  map_smul' c a := by simp [diagUnivOrbit]

lemma diagOrbitHom_eq_convPost (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (g : WithConv (A →ₐ[k] T)) :
    diagOrbitHom T φ g =
      convPost k A (AddMonoidAlgebra.mapAlgHom M g.ofConv)
        (diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A))) := by
  dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv]
  have hchar : diagCharT T φ = convPost k A (AddMonoidAlgebra.mapAlgHom M g.ofConv) (diagCharT A φ) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ a) =
      AddMonoidAlgebra.mapAlgHom M g.ofConv (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ a))
    rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
    exact congrArg (fun f => AddMonoidAlgebra.mapAlgHom M f (φ a)) (Subsingleton.elim _ _)
  have hconst : convPost k A AddMonoidAlgebra.singleZeroAlgHom g =
      convPost k A (AddMonoidAlgebra.mapAlgHom M g.ofConv)
        (convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv (AlgHom.id k A))) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change AddMonoidAlgebra.single 0 (g.ofConv a) =
      AddMonoidAlgebra.mapAlgHom M g.ofConv (AddMonoidAlgebra.single 0 a)
    exact (AddMonoidAlgebra.mapAlgHom_single g.ofConv 0 a).symm
  rw [hchar, hconst]

lemma diagOrbitHom_coeff (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (g : WithConv (A →ₐ[k] T)) (a : A) (m : M) :
    ((diagOrbitHom T φ g).ofConv a).coeff m = g.ofConv (diagConjCoeff φ m a) := by
  rw [diagOrbitHom_eq_convPost, convPost_ofConv_apply]
  change (AddMonoidAlgebra.mapAlgHom M g.ofConv (diagUnivOrbit φ a)).coeff m =
    g.ofConv ((diagUnivOrbit φ a).coeff m)
  exact AddMonoidAlgebra.coeff_mapAlgHom g.ofConv _ m

open Classical in
lemma counit_diagConjCoeff (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (a : A) :
    Coalgebra.counit (R := k) (diagConjCoeff φ m a) =
      if m = 0 then Coalgebra.counit (R := k) a else 0 := by
  have h1 := diagOrbitHom_coeff k φ 1 a m
  rw [map_one] at h1
  change (AddMonoidAlgebra.single (0 : M) (Coalgebra.counit (R := k) a)).coeff m =
    Coalgebra.counit (R := k) (diagConjCoeff φ m a) at h1
  rw [← h1, AddMonoidAlgebra.coeff_single]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, Finsupp.single_eq_of_ne hm]

/-- The centralizer ideal `I_{C_G(D)}` of a diagonalizable morphism `φ : A →ₐc[k] k[M]`,
generated by `diagConjCoeff φ m a` for all `m ≠ 0` and `a : A`. -/
def diagCentralizerIdeal (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    {M : Type u} [AddCommGroup M] (φ : A →ₐc[k] AddMonoidAlgebra k M) : Ideal A :=
  Ideal.span {x : A | ∃ (a : A) (m : M), m ≠ 0 ∧ x = diagConjCoeff φ m a}

lemma killsIdeal_diagCentralizerIdeal_iff (T : Type u) [CommRing T] [Algebra k T]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (g : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (diagCentralizerIdeal k A φ) g ↔
      diagOrbitHom T φ g = convPost k A AddMonoidAlgebra.singleZeroAlgHom g := by
  classical
  rw [diagCentralizerIdeal, killsIdeal_span_iff]
  constructor
  · intro h
    apply WithConv.ext; apply AlgHom.ext; intro a
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    rw [convPost_ofConv_apply]
    change ((diagOrbitHom T φ g).ofConv a).coeff m = (AddMonoidAlgebra.single (0 : M) (g.ofConv a)).coeff m
    rw [diagOrbitHom_coeff, AddMonoidAlgebra.coeff_single]
    by_cases hm : m = 0
    · subst hm
      simp only [Finsupp.single_eq_same]
      -- Evaluate `diagOrbitHom T φ g` at `1 ∈ D(T)` (via counit `k[M] → k`, sending `single m 1 ↦ 1`)!
      let ev1 : AddMonoidAlgebra T M →ₐ[k] T := AddMonoidAlgebra.liftNCAlgHom
        (AlgHom.id k T) (1 : Multiplicative M →* T) (fun _ _ => Commute.all _ _)
      have hev1_char : convPost k A ev1 (diagCharT T φ) = 1 := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]
        change ev1 (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ x)) =
          algebraMap k T (Coalgebra.counit (R := k) x)
        have hcomp : ev1.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T)) =
            (Algebra.ofId k T).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)) := by
          apply AddMonoidAlgebra.algHom_ext
          · intro n; simp [ev1, AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
        change algebraMap k T (Coalgebra.counit (R := k) (φ x)) =
          algebraMap k T (Coalgebra.counit (R := k) x)
        rw [bialgHom_counit_apply]
      have hev1_const : ∀ u : T, ev1 (AddMonoidAlgebra.single 0 u) = u := fun u => by
        simp [ev1]
      have hev1_orb : convPost k A ev1 (diagOrbitHom T φ g) = g := by
        dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv, hev1_char, inv_one, one_mul, mul_one]
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        exact hev1_const _
      have hev1_a := AlgHom.congr_fun (congrArg WithConv.ofConv hev1_orb) a
      rw [convPost_ofConv_apply] at hev1_a
      have hsum : ev1 ((diagOrbitHom T φ g).ofConv a) =
          ∑ n ∈ ((diagOrbitHom T φ g).ofConv a).coeff.support, ((diagOrbitHom T φ g).ofConv a).coeff n := by
        conv_lhs => rw [addMonoidAlgebra_as_sum ((diagOrbitHom T φ g).ofConv a)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [ev1]
      rw [hsum] at hev1_a
      have h0_only : ∑ n ∈ ((diagOrbitHom T φ g).ofConv a).coeff.support,
            ((diagOrbitHom T φ g).ofConv a).coeff n =
          ((diagOrbitHom T φ g).ofConv a).coeff 0 := by
        by_cases h0 : (0 : M) ∈ ((diagOrbitHom T φ g).ofConv a).coeff.support
        · rw [Finset.sum_eq_single 0]
          · intro n _ hn
            rw [diagOrbitHom_coeff]; exact h _ ⟨a, n, hn, rfl⟩
          · intro hnot; exact absurd h0 hnot
        · rw [Finsupp.notMem_support_iff.mp h0]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hne : n ≠ 0 := fun h' => h0 (h' ▸ hn)
          rw [diagOrbitHom_coeff]; exact h _ ⟨a, n, hne, rfl⟩
      rw [h0_only, diagOrbitHom_coeff] at hev1_a
      exact hev1_a
    · rw [Finsupp.single_eq_of_ne hm]
      exact h _ ⟨a, m, hm, rfl⟩
  · rintro heq _ ⟨a, m, hm, rfl⟩
    rw [← diagOrbitHom_coeff T φ g a m, heq, convPost_ofConv_apply]
    change (AddMonoidAlgebra.single (0 : M) (g.ofConv a)).coeff m = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm]

/-- `diagCentralizerIdeal k A φ` is a Hopf ideal of `A`! -/
instance isHopfIdeal_diagCentralizerIdeal (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    (diagCentralizerIdeal k A φ).IsHopfIdeal k := by
  refine isHopfIdeal_of_forall_subgroup k A _ fun T _ _ => ?_
  refine ⟨(MonoidHom.eqLocus (diagOrbitHom T φ)
    (convPost k A AddMonoidAlgebra.singleZeroAlgHom)), fun g =>
      (killsIdeal_diagCentralizerIdeal_iff T φ g).symm⟩

/-- Action of `diagConjCoeff φ m` on `AugDeriv k A J` is again an `AugDeriv k A J`! -/
noncomputable def diagWeightProj {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (D : AugDeriv k A J) : AugDeriv k A J where
  toLinearMap := D.toLinearMap ∘ₗ diagConjCoeff φ m
  leibniz a b := by
    classical
    change D ((diagUnivOrbit φ (a * b)).coeff m) = _
    rw [map_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
    have hterm : ∀ m₁ : M, D (((diagUnivOrbit φ a).coeff m₁) * ((diagUnivOrbit φ b).coeff (-m₁ + m))) =
        (if m₁ = 0 then Coalgebra.counit (R := k) a • D (diagConjCoeff φ m b) else 0) +
        (if m₁ = m then Coalgebra.counit (R := k) b • D (diagConjCoeff φ m a) else 0) := by
      intro m₁
      rw [D.map_mul_leibniz]
      change Coalgebra.counit (R := k) (diagConjCoeff φ m₁ a) • D (diagConjCoeff φ (-m₁ + m) b) +
          Coalgebra.counit (R := k) (diagConjCoeff φ (-m₁ + m) b) • D (diagConjCoeff φ m₁ a) = _
      rw [counit_diagConjCoeff, counit_diagConjCoeff]
      have hneg : (-m₁ + m = 0) ↔ (m₁ = m) := by
        constructor
        · intro h; exact (neg_add_eq_zero.mp h)
        · rintro rfl; exact neg_add_cancel m₁
      congr 1
      · split_ifs with h0
        · subst h0; simp
        · simp
      · by_cases h2 : m₁ = m
        · subst h2; simp
        · simp [h2, hneg]
    let S := insert (0 : M) (insert m (diagUnivOrbit φ a).coeff.support)
    have hsub : (diagUnivOrbit φ a).coeff.support ⊆ S := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_subset hsub (fun x _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul, map_zero])]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro x _ hx; simp [hx]
      · intro hnot; exact absurd (Finset.mem_insert_self 0 _) hnot
    · rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hx; simp [hx]
      · intro hnot; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)) hnot

/-- For a finitely generated Hopf algebra `A`, `diagWeightProj φ m D = 0` for all `m` outside a
finite set `S : Finset M` (uniform in `R, J, D`)! -/
lemma exists_finset_diagWeightProj_eq_zero [Algebra.FiniteType k A]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    ∃ S : Finset M, ∀ {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
      (D : AugDeriv k A J) (m : M), m ∉ S → diagWeightProj φ m D = 0 := by
  classical
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType k A›.out
  refine ⟨T.biUnion fun a => (diagUnivOrbit φ a).coeff.support, ?_⟩
  intro R _ _ J D m hm
  have hzero : ∀ a ∈ Algebra.adjoin k (T : Set A), diagWeightProj φ m D a = 0 := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hx_not : m ∉ (diagUnivOrbit φ x).coeff.support := fun h =>
        hm (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
      change D ((diagUnivOrbit φ x).coeff m) = 0
      rw [Finsupp.notMem_support_iff.mp hx_not, map_zero]
    · intro r
      exact (diagWeightProj φ m D).map_algebraMap r
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro x y _ _ hx hy
      rw [(diagWeightProj φ m D).map_mul_leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  apply AugDeriv.ext; intro a
  exact hzero a (hT.symm ▸ Algebra.mem_top)

open Classical in
/-- Key cocycle/weight identity for `diagOrbitHom` on `D.toConv hJ`:
the `m`-th coefficient in `R[M]` is `δ_{m, 0} ε(a) + (diagWeightProj φ m D a)`. -/
lemma diagOrbitHom_toConv_coeff {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
    (hJ : J ^ 2 = ⊥) (φ : A →ₐc[k] AddMonoidAlgebra k M) (D : AugDeriv k A J) (a : A) (m : M) :
    ((diagOrbitHom R φ (D.toConv hJ)).ofConv a).coeff m =
      (if m = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0) +
        (diagWeightProj φ m D a).1 := by
  rw [diagOrbitHom_coeff, AugDeriv.toConv_apply, counit_diagConjCoeff]
  split_ifs <;> simp [diagWeightProj]
  · rfl
  · rfl

private lemma group_cocycle_id {G : Type*} [Group G] (a b g : G) :
    a * b * g * (a * b)⁻¹ * g⁻¹ =
      a * (b * g * b⁻¹ * g⁻¹) * a⁻¹ * (a * g * a⁻¹ * g⁻¹) := by
  group

/-- **Smoothness of `C_G(D)` for ANY diagonalizable group scheme `D = Spec k[M]`**
(arbitrary characteristic, via Haar-integral cocycle cancellation `g = C(0) · g₀`!):
if `A` is formally smooth over `k`, then `A ⧸ diagCentralizerIdeal k A φ` is formally smooth! -/
theorem formallySmooth_diagCentralizer [Algebra.FormallySmooth k A]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    Algebra.FormallySmooth k (A ⧸ diagCentralizerIdeal k A φ) := by
  classical
  let I := diagCentralizerIdeal k A φ
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ fbar
  let gbar : WithConv (A →ₐ[k] R ⧸ J) := WithConv.toConv (fbar.comp (Ideal.Quotient.mkₐ k I))
  have hgbar_kills : KillsIdeal k A I gbar := fun x hx => by
    change fbar (Ideal.Quotient.mkₐ k I x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hgbar_cent : diagOrbitHom (R ⧸ J) φ gbar =
      convPost k A AddMonoidAlgebra.singleZeroAlgHom gbar :=
    (killsIdeal_diagCentralizerIdeal_iff (R ⧸ J) φ gbar).mp hgbar_kills
  -- Lift `gbar` to `g₀ ∈ G(R)`.
  let g₀ : WithConv (A →ₐ[k] R) :=
    WithConv.toConv (Algebra.FormallySmooth.lift J ⟨2, hJ⟩ gbar.ofConv)
  have hg₀_proj : convPost k A (Ideal.Quotient.mkₐ k J) g₀ = gbar := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2, hJ⟩ gbar.ofConv) a
  -- Form the coboundary `h₀ := diagOrbitHom R φ g₀ * (const g₀)⁻¹` in `G(R[M])`!
  let JM : Ideal (AddMonoidAlgebra R M) :=
    Ideal.map (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := R) (M := M)).toRingHom J
  have hJM_sq : JM ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  have hJM_mem : ∀ p : AddMonoidAlgebra R M, p ∈ JM ↔ ∀ m : M, p.coeff m ∈ J := by
    intro p
    constructor
    · intro hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨r, hr, rfl⟩ m
        change (AddMonoidAlgebra.single (0 : M) r).coeff m ∈ J
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hm : m = 0
        · subst hm; simpa using hr
        · rw [Finsupp.single_eq_of_ne hm]; exact J.zero_mem
      · intro m; simp
      · intro _ _ _ _ hu hv m; exact J.add_mem (hu m) (hv m)
      · intro q u _ hu m
        rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
        exact J.sum_mem fun n _ => J.mul_mem_left _ (hu (-n + m))
    · intro hp
      rw [addMonoidAlgebra_as_sum p]
      refine Ideal.sum_mem _ fun m _ => ?_
      have hsingle : AddMonoidAlgebra.single m (p.coeff m) =
          AddMonoidAlgebra.single m (1 : R) * AddMonoidAlgebra.single 0 (p.coeff m) := by
        rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      rw [hsingle]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hp m))
  let h₀ : WithConv (A →ₐ[k] AddMonoidAlgebra R M) :=
    diagOrbitHom R φ g₀ * (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀)⁻¹
  have hh₀_ker : convPost k A (Ideal.Quotient.mkₐ k JM) h₀ = 1 := by
    -- Check `ker (AddMonoidAlgebra.mapAlgHom M (mkₐ J)) = JM`!
    let qM : AddMonoidAlgebra R M →ₐ[k] AddMonoidAlgebra (R ⧸ J) M :=
      AddMonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ k J)
    have hqM_ker : ∀ p : AddMonoidAlgebra R M, qM p = 0 ↔ p ∈ JM := fun p => by
      rw [hJM_mem]
      constructor
      · intro hp m
        have := congrArg (fun f : AddMonoidAlgebra (R ⧸ J) M => f.coeff m) hp
        rw [AddMonoidAlgebra.coeff_mapAlgHom] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      · intro hp
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
        change (qM p).coeff m = 0
        rw [AddMonoidAlgebra.coeff_mapAlgHom]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp m)
    have hqM_h₀ : convPost k A qM h₀ = 1 := by
      dsimp only [h₀]
      rw [map_mul, map_inv]
      have h1 : convPost k A qM (diagOrbitHom R φ g₀) = diagOrbitHom (R ⧸ J) φ gbar := by
        dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv]
        have hchar : convPost k A qM (diagCharT R φ) = diagCharT (R ⧸ J) φ := by
          apply WithConv.ext; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]
          change AddMonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ k J)
              (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R) (φ a)) =
            AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k (R ⧸ J)) (φ a)
          rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
          exact congrArg (fun f => AddMonoidAlgebra.mapAlgHom M f (φ a)) (Subsingleton.elim _ _)
        have hconst : convPost k A qM (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) =
            convPost k A AddMonoidAlgebra.singleZeroAlgHom gbar := by
          apply WithConv.ext; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          change qM (AddMonoidAlgebra.single 0 (g₀.ofConv a)) =
            AddMonoidAlgebra.single 0 (gbar.ofConv a)
          rw [AddMonoidAlgebra.mapAlgHom_single]
          congr 1
          have h := AlgHom.congr_fun (congrArg WithConv.ofConv hg₀_proj) a
          rwa [convPost_ofConv_apply] at h
        rw [hchar, hconst]
      have h2 : convPost k A qM (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) =
          convPost k A AddMonoidAlgebra.singleZeroAlgHom gbar := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change qM (AddMonoidAlgebra.single 0 (g₀.ofConv a)) =
          AddMonoidAlgebra.single 0 (gbar.ofConv a)
        rw [AddMonoidAlgebra.mapAlgHom_single]
        congr 1
        have h := AlgHom.congr_fun (congrArg WithConv.ofConv hg₀_proj) a
        rwa [convPost_ofConv_apply] at h
      rw [h1, h2, hgbar_cent, mul_inv_cancel]
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change Ideal.Quotient.mk JM (h₀.ofConv a) =
      Ideal.Quotient.mk JM (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a))
    rw [Ideal.Quotient.eq, ← hqM_ker, map_sub, AlgHom.commutes]
    have ha := AlgHom.congr_fun (congrArg WithConv.ofConv hqM_h₀) a
    rw [convPost_ofConv_apply] at ha
    change qM (h₀.ofConv a) = algebraMap k (AddMonoidAlgebra (R ⧸ J) M) (Coalgebra.counit (R := k) a) at ha
    rw [ha, sub_self]
  let H₀ : AugDeriv k A JM := AugDeriv.ofKer hJM_sq hh₀_ker
  -- Extract coefficient derivations `C m : AugDeriv k A J`!
  let C : M → AugDeriv k A J := fun m =>
    { toLinearMap :=
        { toFun := fun a => ⟨(H₀ a).1.coeff m, (hJM_mem _).mp (H₀ a).2 m⟩
          map_add' := fun a b => Subtype.ext (by simp [map_add])
          map_smul' := fun r a => Subtype.ext (by
            change (H₀ (r • a)).1.coeff m = r • ((H₀ a).1.coeff m)
            rw [map_smul, Submodule.coe_smul_of_tower]
            exact AddMonoidAlgebra.coeff_smul_apply r (H₀ a).1 m) }
      leibniz := fun a b => Subtype.ext (by
        change (H₀ (a * b)).1.coeff m = _
        rw [H₀.map_mul_leibniz]
        simp) }
  -- Prove the 1-cocycle identity at `(m, 0)` in `R[M][M]`:
  -- `diagWeightProj φ m (C 0) + C m = if m = 0 then C 0 else 0`!
  have hcocycle0 : ∀ m : M, diagWeightProj φ m (C 0) + C m = if m = 0 then C 0 else 0 := by
    let RMM := AddMonoidAlgebra (AddMonoidAlgebra R M) M
    let π₁ : AddMonoidAlgebra R M →ₐ[k] RMM := AddMonoidAlgebra.singleZeroAlgHom
    let π₂ : AddMonoidAlgebra R M →ₐ[k] RMM := AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
    let π₁₂' : AddMonoidAlgebra R M →ₐ[k] RMM :=
      AddMonoidAlgebra.liftNCAlgHom (π₁.comp AddMonoidAlgebra.singleZeroAlgHom)
        { toFun := fun n => AddMonoidAlgebra.single (Multiplicative.toAdd n)
            (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : R))
          map_one' := by
            change AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) (1 : R)) = 1
            rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
          map_mul' := fun x y => by
            rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
              one_mul] }
        (fun _ _ => Commute.all _ _)
    have hπ₁₂'_single : ∀ (n : M) (r : R),
        π₁₂' (AddMonoidAlgebra.single n r) = AddMonoidAlgebra.single n (AddMonoidAlgebra.single n r) := by
      intro n r
      simp only [π₁₂', AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, π₁]
      change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 r) *
          AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : R)) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
        zero_add, mul_one]
    have hπ₁₂'_coeff : ∀ (p : AddMonoidAlgebra R M) (m₂ m₁ : M),
        ((π₁₂' p).coeff m₂).coeff m₁ = if m₁ = m₂ then p.coeff m₁ else 0 := by
      intro p m₂ m₁
      conv_lhs => rw [addMonoidAlgebra_as_sum p]
      rw [map_sum]
      simp_rw [hπ₁₂'_single]
      rw [addMonoidAlgebra_coeff_sum, addMonoidAlgebra_coeff_sum]
      by_cases h12 : m₁ = m₂
      · subst h12
        simp only [↓reduceIte]
        by_cases hmem : m₁ ∈ p.coeff.support
        · rw [Finset.sum_eq_single m₁]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro n _ hne
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]; simp
          · intro hnot; exact absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hne : n ≠ m₁ := fun h => hmem (h ▸ hn)
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]; simp
      · simp only [h12, ↓reduceIte]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn2 : n = m₂
        · subst hn2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne h12]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hn2)]; simp
    -- Check `convPost k A π₁₂' (diagCharT R φ) = convPost k A π₁ (diagCharT R φ) * convPost k A π₂ (diagCharT R φ)`!
    let d₁ := convPost k A π₁ (diagCharT R φ)
    let d₂ := convPost k A π₂ (diagCharT R φ)
    have hd₁₂ : convPost k A π₁₂' (diagCharT R φ) = d₁ * d₂ := by
      apply WithConv.ext
      rw [AlgHom.convMul_def]
      apply AlgHom.toLinearMap_injective
      apply LinearMap.ext; intro a
      rw [AlgHom.toLinearMap_apply, convPost_ofConv_apply]
      change π₁₂' (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R) (φ a)) =
        (Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap
          (TensorProduct.map (d₁.ofConv.toLinearMap) (d₂.ofConv.toLinearMap) (Coalgebra.comul (R := k) a))
      have hd1_lin : d₁.ofConv.toLinearMap =
          (π₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R))).toLinearMap ∘ₗ φ.toAlgHom.toLinearMap := by
        apply LinearMap.ext; intro x; exact convPost_ofConv_apply k π₁ (diagCharT R φ) x
      have hd2_lin : d₂.ofConv.toLinearMap =
          (π₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R))).toLinearMap ∘ₗ φ.toAlgHom.toLinearMap := by
        apply LinearMap.ext; intro x; exact convPost_ofConv_apply k π₂ (diagCharT R φ) x
      rw [hd1_lin, hd2_lin, TensorProduct.map_comp, LinearMap.comp_apply, ← bialgHom_map_comul]
      have hlin : (π₁₂'.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R))).toLinearMap =
          ((Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap ∘ₗ
            TensorProduct.map (π₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R))).toLinearMap
              (π₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R))).toLinearMap) ∘ₗ
            Coalgebra.comul (R := k) (A := AddMonoidAlgebra k M) := by
        apply AddMonoidAlgebra.lhom_ext'; intro n
        apply LinearMap.ext_ring
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, AddMonoidAlgebra.mapAlgHom_single, map_one,
          hπ₁₂'_single]
        dsimp only [π₁, π₂]
        rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
        change AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : R)) =
          AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single n (1 : R)) *
            AddMonoidAlgebra.single n (1 : AddMonoidAlgebra R M)
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      exact LinearMap.congr_fun hlin (φ a)
    -- Cocycle identity in `G(RMM)`: `convPost π₁₂' h₀ = (d₁ * convPost π₂ h₀ * d₁⁻¹) * convPost π₁ h₀`!
    have hconst_eq : convPost k A π₁₂' (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) =
        convPost k A π₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) ∧
        convPost k A π₂ (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) =
        convPost k A π₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀) := by
      constructor
      · apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change π₁₂' (AddMonoidAlgebra.single 0 (g₀.ofConv a)) =
          AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (g₀.ofConv a))
        exact hπ₁₂'_single 0 (g₀.ofConv a)
      · apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
            (AddMonoidAlgebra.single 0 (g₀.ofConv a)) =
          AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (g₀.ofConv a))
        exact AddMonoidAlgebra.mapAlgHom_single _ 0 _
    have hcoc_grp : convPost k A π₁₂' h₀ =
        (d₁ * convPost k A π₂ h₀ * d₁⁻¹) * convPost k A π₁ h₀ := by
      dsimp only [h₀, diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv, hd₁₂, hconst_eq.1, hconst_eq.2]
      dsimp only [d₁, d₂]
      exact group_cocycle_id (G := WithConv (A →ₐ[k] RMM)) _ _ _
    let JMM : Ideal RMM :=
      Ideal.map (π₁.comp (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := R) (M := M))).toRingHom J
    have hJMM_sq : JMM ^ 2 = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
    have hJMM_mem : ∀ p : RMM, p ∈ JMM ↔ ∀ m₂ m₁ : M, (p.coeff m₂).coeff m₁ ∈ J := by
      intro p
      constructor
      · intro hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ ⟨r, hr, rfl⟩ m₂ m₁
          change ((AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) r)).coeff m₂).coeff m₁ ∈ J
          rw [AddMonoidAlgebra.coeff_single]
          by_cases h2 : m₂ = 0
          · subst h2
            simp only [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
            by_cases h1 : m₁ = 0
            · subst h1; simpa using hr
            · rw [Finsupp.single_eq_of_ne h1]; exact J.zero_mem
          · rw [Finsupp.single_eq_of_ne h2]; simp
        · intro _ _; simp
        · intro _ _ _ _ hu hv m₂ m₁; exact J.add_mem (hu m₂ m₁) (hv m₂ m₁)
        · intro q u _ hu m₂ m₁
          rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum,
            addMonoidAlgebra_coeff_sum]
          refine J.sum_mem fun n₂ _ => ?_
          rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
          exact J.sum_mem fun n₁ _ => J.mul_mem_left _ (hu (-n₂ + m₂) (-n₁ + m₁))
      · intro hp
        rw [addMonoidAlgebra_as_sum p]
        refine Ideal.sum_mem _ fun m₂ _ => ?_
        rw [addMonoidAlgebra_as_sum (p.coeff m₂)]
        have hsum_single : AddMonoidAlgebra.single m₂
            (∑ m₁ ∈ (p.coeff m₂).coeff.support, AddMonoidAlgebra.single m₁ ((p.coeff m₂).coeff m₁)) =
            ∑ m₁ ∈ (p.coeff m₂).coeff.support,
              AddMonoidAlgebra.single m₂ (AddMonoidAlgebra.single m₁ (1 : R)) *
                AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 ((p.coeff m₂).coeff m₁)) := by
          rw [addMonoidAlgebra_single_sum]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
            add_zero, one_mul]
        rw [hsum_single]
        exact Ideal.sum_mem _ fun m₁ _ =>
          Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hp m₂ m₁))
    -- Express the three factors in `hcoc_grp` via `AugDeriv k A JMM`!
    have hπ_map_JM : ∀ (ψ : AddMonoidAlgebra R M →ₐ[k] RMM),
        (∀ r ∈ J, ψ (AddMonoidAlgebra.single 0 r) ∈ JMM) →
        ∀ x ∈ JM, ψ x ∈ JMM := by
      intro ψ hψ x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨r, hr, rfl⟩; exact hψ r hr
      · exact (map_zero ψ).symm ▸ JMM.zero_mem
      · intro _ _ _ _ hu hv; rw [map_add]; exact JMM.add_mem hu hv
      · intro c _ _ hu; rw [smul_eq_mul, map_mul]; exact JMM.mul_mem_left _ hu
    have hD_lift : ∀ (ψ : AddMonoidAlgebra R M →ₐ[k] RMM)
        (hψ : ∀ r ∈ J, ψ (AddMonoidAlgebra.single 0 r) ∈ JMM),
        ∃ D : AugDeriv k A JMM, D.toConv hJMM_sq = convPost k A ψ h₀ ∧
          ∀ a : A, (D a).1 = ψ (H₀ a).1 := fun ψ hψ => by
      let D : AugDeriv k A JMM :=
        { toLinearMap :=
            { toFun := fun a => ⟨ψ (H₀ a).1, hπ_map_JM ψ hψ _ (H₀ a).2⟩
              map_add' := fun a b => Subtype.ext (by simp [map_add])
              map_smul' := fun r a => Subtype.ext (by
                change ψ (H₀ (r • a)).1 = r • ψ (H₀ a).1
                rw [map_smul, Submodule.coe_smul_of_tower, map_smul]) }
          leibniz := fun a b => Subtype.ext (by
            change ψ (H₀ (a * b)).1 = _
            rw [H₀.map_mul_leibniz]
            simp [map_add, map_smul]) }
      refine ⟨D, ?_, fun _ => rfl⟩
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      have hh₀_a : h₀.ofConv a = algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a) + (H₀ a).1 :=
        congrArg (fun f : WithConv (A →ₐ[k] AddMonoidAlgebra R M) => f.ofConv a)
          (AugDeriv.toConv_ofKer hJM_sq hh₀_ker).symm
      change algebraMap k RMM (Coalgebra.counit (R := k) a) + ψ (H₀ a).1 = ψ (h₀.ofConv a)
      rw [hh₀_a, map_add, AlgHom.commutes]
    obtain ⟨D₁₂, hD₁₂_eq, hD₁₂_val⟩ := hD_lift π₁₂' (fun r hr => by
      rw [hπ₁₂'_single]; exact Ideal.mem_map_of_mem _ hr)
    obtain ⟨D₁, hD₁_eq, hD₁_val⟩ := hD_lift π₁ (fun r hr => Ideal.mem_map_of_mem _ hr)
    obtain ⟨D₂, hD₂_eq, hD₂_val⟩ := hD_lift π₂ (fun r hr => by
      change AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom (AddMonoidAlgebra.single 0 r) ∈ JMM
      rw [AddMonoidAlgebra.mapAlgHom_single]
      exact Ideal.mem_map_of_mem _ hr)
    have hd₁_D₂_ker := hD₂_eq ▸ AugDeriv.toConv_ker_conj hJMM_sq D₂ d₁
    let D_conj : AugDeriv k A JMM := AugDeriv.ofKer hJMM_sq hd₁_D₂_ker
    have hD_sum : D₁₂ = D_conj + D₁ := by
      apply AugDeriv.toConv_injective hJMM_sq
      rw [AugDeriv.toConv_add, hD₁₂_eq, hD₁_eq, AugDeriv.toConv_ofKer]
      exact hcoc_grp
    -- Compute `((D_conj a).1.coeff 0).coeff m = (diagWeightProj φ m (C 0) a).1`!
    have hD_conj_coeff : ∀ (a : A) (m : M),
        (((D_conj a).1).coeff 0).coeff m = (diagWeightProj φ m (C 0) a).1 := by
      intro a m
      have hmul_π₁ : ∀ (p : AddMonoidAlgebra R M) (q : RMM),
          (π₁ p * q).coeff 0 = p * q.coeff 0 := fun p q => by
        change (AddMonoidAlgebra.single (0 : M) p * q).coeff 0 = p * q.coeff 0
        rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
      have hmul_π₁_right : ∀ (q : RMM) (p : AddMonoidAlgebra R M),
          (q * π₁ p).coeff 0 = q.coeff 0 * p := fun q p => by
        rw [mul_comm, hmul_π₁, mul_comm]
      have hinner : ((d₁ * convPost k A π₂ h₀ * d₁⁻¹).ofConv a).coeff 0 =
          (diagOrbitHom R φ ((C 0).toConv hJ)).ofConv a := by
        let c0L : RMM →ₗ[k] AddMonoidAlgebra R M :=
          { toFun := fun q => q.coeff 0
            map_add' := fun _ _ => rfl
            map_smul' := fun r q => by
              change (r • q).coeff 0 = r • (q.coeff 0)
              exact AddMonoidAlgebra.coeff_smul_apply r q 0 }
        have hstep1 : ∀ (f₁ f₂ : WithConv (A →ₐ[k] AddMonoidAlgebra R M)) (g : WithConv (A →ₐ[k] RMM)),
            ∀ x : A, ((convPost k A π₁ f₁ * g * convPost k A π₁ f₂).ofConv x).coeff 0 =
              (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap
                (TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap ∘ₗ
                    TensorProduct.map f₁.ofConv.toLinearMap (c0L ∘ₗ g.ofConv.toLinearMap))
                  f₂.ofConv.toLinearMap
                  ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) x))) := by
          intro f₁ f₂ g x
          have hmul3 : (convPost k A π₁ f₁ * g * convPost k A π₁ f₂).ofConv x =
              (Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap
                (TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap ∘ₗ
                    TensorProduct.map (π₁.comp f₁.ofConv).toLinearMap g.ofConv.toLinearMap)
                  (π₁.comp f₂.ofConv).toLinearMap
                  ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) x))) := by
            have hf1 : (convPost k A π₁ f₁).ofConv.toLinearMap = (π₁.comp f₁.ofConv).toLinearMap := by
              apply LinearMap.ext; intro y; exact convPost_ofConv_apply k π₁ f₁ y
            have hf2 : (convPost k A π₁ f₂).ofConv.toLinearMap = (π₁.comp f₂.ofConv).toLinearMap := by
              apply LinearMap.ext; intro y; exact convPost_ofConv_apply k π₁ f₂ y
            change (Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap
              (TensorProduct.map
                (((Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap ∘ₗ
                  TensorProduct.map (convPost k A π₁ f₁).ofConv.toLinearMap g.ofConv.toLinearMap) ∘ₗ
                    Coalgebra.comul (R := k))
                (convPost k A π₁ f₂).ofConv.toLinearMap
                (Coalgebra.comul (R := k) x)) = _
            rw [hf1, hf2]
            congr 1
            rw [LinearMap.rTensor_def]
            simpa only [LinearMap.comp_id, LinearMap.comp_apply] using
              LinearMap.congr_fun (TensorProduct.map_comp _ _ _ LinearMap.id) (Coalgebra.comul (R := k) x)
          change c0L ((convPost k A π₁ f₁ * g * convPost k A π₁ f₂).ofConv x) = _
          rw [hmul3]
          have hlin : c0L ∘ₗ (Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap ∘ₗ
                TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := RMM)).toLinearMap ∘ₗ
                    TensorProduct.map (π₁.comp f₁.ofConv).toLinearMap g.ofConv.toLinearMap)
                  (π₁.comp f₂.ofConv).toLinearMap =
              (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap ∘ₗ
                TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap ∘ₗ
                    TensorProduct.map f₁.ofConv.toLinearMap (c0L ∘ₗ g.ofConv.toLinearMap))
                  f₂.ofConv.toLinearMap := by
            apply TensorProduct.ext'; intro t c
            induction t using TensorProduct.inductionOn with
            | tmul a₁ b₁ =>
              simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
                AlgHom.toLinearMap_apply, Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.comp_apply]
              change ((π₁ (f₁.ofConv a₁) * g.ofConv b₁) * π₁ (f₂.ofConv c)).coeff 0 =
                (f₁.ofConv a₁ * (g.ofConv b₁).coeff 0) * f₂.ofConv c
              rw [hmul_π₁_right, hmul_π₁]
            | add t₁ t₂ ht₁ ht₂ =>
              simp only [TensorProduct.add_tmul, map_add, ht₁, ht₂]
          exact LinearMap.congr_fun hlin _
        have hcg : c0L ∘ₗ (convPost k A π₂ h₀).ofConv.toLinearMap =
            (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ)).ofConv.toLinearMap := by
          apply LinearMap.ext; intro x
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
          have hh₀_x : h₀.ofConv x =
              algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) x) + (H₀ x).1 :=
            congrArg (fun f : WithConv (A →ₐ[k] AddMonoidAlgebra R M) => f.ofConv x)
              (AugDeriv.toConv_ofKer hJM_sq hh₀_ker).symm
          change (π₂ (h₀.ofConv x)).coeff 0 =
            AddMonoidAlgebra.single 0 (algebraMap k R (Coalgebra.counit (R := k) x) + ((H₀ x).1).coeff 0)
          rw [hh₀_x, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have h1 : (π₂ (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) x))).coeff 0 =
              AddMonoidAlgebra.single 0 (algebraMap k R (Coalgebra.counit (R := k) x)) := by
            change (AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
              (AddMonoidAlgebra.single 0 (algebraMap k R (Coalgebra.counit (R := k) x)))).coeff 0 = _
            rw [AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
            rfl
          have h2 : (π₂ (H₀ x).1).coeff 0 = AddMonoidAlgebra.single 0 ((H₀ x).1.coeff 0) :=
            AddMonoidAlgebra.coeff_mapAlgHom AddMonoidAlgebra.singleZeroAlgHom (H₀ x).1 0
          rw [h1, h2, AddMonoidAlgebra.single_add]
        have hstep := hstep1 (diagCharT R φ) (diagCharT R φ)⁻¹ (convPost k A π₂ h₀) a
        rw [hcg, show convPost k A π₁ (diagCharT R φ)⁻¹ = d₁⁻¹ from map_inv _ _] at hstep
        refine hstep.trans ?_
        change (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap
          (TensorProduct.map
            ((Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap ∘ₗ
              TensorProduct.map (diagCharT R φ).ofConv.toLinearMap
                (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ)).ofConv.toLinearMap)
            ((diagCharT R φ)⁻¹).ofConv.toLinearMap
            ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) =
          (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap
            (TensorProduct.map
              (((Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra R M)).toLinearMap ∘ₗ
                TensorProduct.map (diagCharT R φ).ofConv.toLinearMap
                  (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ)).ofConv.toLinearMap) ∘ₗ
                Coalgebra.comul (R := k))
              ((diagCharT R φ)⁻¹).ofConv.toLinearMap
              (Coalgebra.comul (R := k) a))
        congr 1
        rw [LinearMap.rTensor_def]
        simpa only [LinearMap.comp_id, LinearMap.comp_apply] using
          (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ LinearMap.id) (Coalgebra.comul (R := k) a)).symm
      have hconj_a : (d₁ * convPost k A π₂ h₀ * d₁⁻¹).ofConv a =
          algebraMap k RMM (Coalgebra.counit (R := k) a) + (D_conj a).1 :=
        congrArg (fun f : WithConv (A →ₐ[k] RMM) => f.ofConv a)
          (AugDeriv.toConv_ofKer hJMM_sq hd₁_D₂_ker).symm
      have h0_eq := congrArg (fun q : RMM => (q.coeff 0).coeff m) hconj_a
      rw [hinner, diagOrbitHom_toConv_coeff hJ φ (C 0) a m, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0_eq
      have hconst_m : ((algebraMap k RMM (Coalgebra.counit (R := k) a)).coeff 0).coeff m =
          if m = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0 := by
        change ((AddMonoidAlgebra.single (0 : M)
            (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a)))).coeff 0).coeff m = _
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
        by_cases hm : m = 0
        · subst hm; simp
        · simp [hm, Finsupp.single_eq_of_ne hm]
      rw [hconst_m] at h0_eq
      exact (add_left_cancel h0_eq).symm
    -- Now take `(coeff 0).coeff m` of `hD_sum : D₁₂ = D_conj + D₁`!
    intro m
    apply AugDeriv.ext; intro a
    apply Subtype.ext
    have hval := congrArg (fun D : AugDeriv k A JMM => ((D a).1.coeff 0).coeff m) hD_sum
    dsimp only [RMM] at hval
    simp only [AugDeriv.add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hval
    rw [hD₁₂_val, hπ₁₂'_coeff, hD_conj_coeff, hD₁_val] at hval
    have hπ₁_coeff : ((π₁ (H₀ a).1).coeff 0).coeff m = (C m a).1 := by
      change ((AddMonoidAlgebra.single (0 : M) (H₀ a).1).coeff 0).coeff m = ((H₀ a).1).coeff m
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [hπ₁_coeff] at hval
    change (diagWeightProj φ m (C 0) a).1 + (C m a).1 = ((if m = 0 then C 0 else 0) a).1
    rw [← hval]
    split_ifs with hm
    · subst hm; rfl
    · rfl
  -- NOW SET `g := (C 0).toConv hJ * g₀`!!
  let g : WithConv (A →ₐ[k] R) := (C 0).toConv hJ * g₀
  have hg_cent : diagOrbitHom R φ g = convPost k A AddMonoidAlgebra.singleZeroAlgHom g := by
    apply eq_of_mul_inv_eq_one
    dsimp only [g]
    rw [map_mul, map_mul, mul_inv_rev]
    have hrew : diagOrbitHom R φ ((C 0).toConv hJ) * diagOrbitHom R φ g₀ *
          ((convPost k A AddMonoidAlgebra.singleZeroAlgHom g₀)⁻¹ *
            (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ))⁻¹) =
        diagOrbitHom R φ ((C 0).toConv hJ) * h₀ *
          (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ))⁻¹ := by
      dsimp only [h₀]; group
    rw [hrew]
    have h1_ker : convPost k A (Ideal.Quotient.mkₐ k JM) (diagOrbitHom R φ ((C 0).toConv hJ)) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      change Ideal.Quotient.mk JM ((diagOrbitHom R φ ((C 0).toConv hJ)).ofConv a) =
        Ideal.Quotient.mk JM (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a))
      rw [Ideal.Quotient.eq, hJM_mem]
      intro m
      rw [AddMonoidAlgebra.coeff_sub_apply, diagOrbitHom_toConv_coeff]
      have hconst : (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a)).coeff m =
          if m = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0 := by
        change (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a))).coeff m = _
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hm : m = 0
        · subst hm; simp
        · simp [hm, Finsupp.single_eq_of_ne hm]
      rw [hconst, add_sub_cancel_left]
      exact (diagWeightProj φ m (C 0) a).2
    have h3_ker : convPost k A (Ideal.Quotient.mkₐ k JM)
        (convPost k A AddMonoidAlgebra.singleZeroAlgHom ((C 0).toConv hJ)) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      change Ideal.Quotient.mk JM (AddMonoidAlgebra.single 0
          (algebraMap k R (Coalgebra.counit (R := k) a) + (C 0 a).1)) =
        Ideal.Quotient.mk JM (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a))
      rw [Ideal.Quotient.eq, hJM_mem]
      intro m
      rw [AddMonoidAlgebra.coeff_sub_apply]
      change (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a) + (C 0 a).1)).coeff m -
          (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a))).coeff m ∈ J
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hm : m = 0
      · subst hm; simp [(C 0 a).2]
      · simp [Finsupp.single_eq_of_ne hm]
    let E₁ := AugDeriv.ofKer hJM_sq h1_ker
    let E₃ := AugDeriv.ofKer hJM_sq h3_ker
    rw [← AugDeriv.toConv_ofKer hJM_sq h1_ker, ← AugDeriv.toConv_ofKer hJM_sq hh₀_ker,
      ← AugDeriv.toConv_ofKer hJM_sq h3_ker, ← AugDeriv.toConv_neg,
      ← AugDeriv.toConv_add, ← AugDeriv.toConv_add]
    have hsum0 : E₁ + H₀ + (-E₃) = 0 := by
      apply AugDeriv.ext; intro a
      apply Subtype.ext
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
      change (E₁ a).1.coeff m + (H₀ a).1.coeff m + (-(E₃ a).1).coeff m = 0
      have hE₁ : (E₁ a).1.coeff m = (diagWeightProj φ m (C 0) a).1 := by
        have h := congrArg (fun f : WithConv (A →ₐ[k] AddMonoidAlgebra R M) => (f.ofConv a).coeff m)
          (AugDeriv.toConv_ofKer hJM_sq h1_ker)
        rw [diagOrbitHom_toConv_coeff, AugDeriv.toConv_apply, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply] at h
        have hconst : (algebraMap k (AddMonoidAlgebra R M) (Coalgebra.counit (R := k) a)).coeff m =
            if m = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0 := by
          change (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a))).coeff m = _
          rw [AddMonoidAlgebra.coeff_single]
          by_cases hm : m = 0
          · subst hm; simp
          · simp [hm, Finsupp.single_eq_of_ne hm]
        rw [hconst] at h
        exact add_left_cancel h
      have hE₃ : (E₃ a).1.coeff m = if m = 0 then (C 0 a).1 else 0 := by
        have h := congrArg (fun f : WithConv (A →ₐ[k] AddMonoidAlgebra R M) => (f.ofConv a).coeff m)
          (AugDeriv.toConv_ofKer hJM_sq h3_ker)
        rw [AugDeriv.toConv_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          convPost_ofConv_apply] at h
        change (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a))).coeff m +
            (E₃ a).1.coeff m =
          (AddMonoidAlgebra.single (0 : M) (algebraMap k R (Coalgebra.counit (R := k) a) + (C 0 a).1)).coeff m at h
        rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at h
        by_cases hm : m = 0
        · subst hm; simp only [Finsupp.single_eq_same, ↓reduceIte] at h ⊢; exact add_left_cancel h
        · simp only [Finsupp.single_eq_of_ne hm, zero_add, hm, ↓reduceIte] at h ⊢; exact h
      rw [hE₁, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hE₃]
      have hc := congrArg (fun D : AugDeriv k A J => (D a).1) (hcocycle0 m)
      change (diagWeightProj φ m (C 0) a).1 + (H₀ a).1.coeff m =
          ((if m = 0 then C 0 else 0) a).1 at hc
      rw [hc]
      split_ifs
      · ring
      · simp
    rw [hsum0, AugDeriv.toConv_zero]
  have hg_kills : KillsIdeal k A I g :=
    (killsIdeal_diagCentralizerIdeal_iff R φ g).mpr hg_cent
  refine ⟨Ideal.Quotient.liftₐ I g.ofConv hg_kills, ?_⟩
  apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
  change Ideal.Quotient.mkₐ k J (g.ofConv a) = gbar.ofConv a
  have hproj : convPost k A (Ideal.Quotient.mkₐ k J) g = gbar := by
    dsimp only [g]
    rw [map_mul, AugDeriv.toConv_ker, one_mul, hg₀_proj]
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) g a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv hproj) a)

/-- **Reducedness of `C_G(D)`** for any diagonalizable subgroup scheme `D = Spec k[M]` in a smooth
affine group scheme `G = Spec A` over `k = k̄` (arbitrary characteristic!). -/
theorem isReduced_diagCentralizer [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    _root_.IsReduced (A ⧸ diagCentralizerIdeal k A φ) := by
  have : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  have : Algebra.FormallySmooth k (A ⧸ diagCentralizerIdeal k A φ) :=
    formallySmooth_diagCentralizer φ
  exact isReduced_of_formallySmooth (k := k)

end DiagCentralizer

/-! #### 2c. Smoothness & Reducedness of Dynamic Subgroups `P_G(c)`, `L_G(c)`, `U_G(c)` -/

section DynamicSubgroupsSmooth

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The cocharacter algebra hom `cocharAlg k c : A →ₐ[k] GmHopf k` is a bialgebra homomorphism! -/
noncomputable def cocharBialgHom (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    A →ₐc[k] GmHopf k :=
  haveI := c.isMonHom
  (hopfSpecPreimage k c.hom).hom

lemma cocharBialgHom_toAlgHom (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (cocharBialgHom c).toAlgHom = cocharAlg k c := by
  have := c.isMonHom
  have h1 : hopfSpecHom k (hopfSpecPreimage k c.hom) = c.hom := hopfSpec_map_preimage k c.hom
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
  rw [mapMulEquiv_cocharAlg, ← h1]
  ext1; rfl

/-- Universe-lift `k`-algebra map `GmHopf T = T[ℤ] →ₐ[k] T[ULift.{u} ℤ]`. -/
noncomputable def gmHopfToULiftT (k T : Type u) [CommRing k] [CommRing T] [Algebra k T] :
    GmHopf T →ₐ[k] AddMonoidAlgebra T (ULift.{u} ℤ) :=
  AddMonoidAlgebra.liftNCAlgHom (AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := T))
    { toFun := fun n => AddMonoidAlgebra.single (ULift.up (Multiplicative.toAdd n)) (1 : T)
      map_one' := by
        change AddMonoidAlgebra.single (0 : ULift.{u} ℤ) (1 : T) = 1
        rw [← AddMonoidAlgebra.one_def]
      map_mul' := fun x y => by
        rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        rfl }
    (fun _ _ => Commute.all _ _)

lemma gmHopfToULiftT_single {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]
    (n : ℤ) (t : T) :
    gmHopfToULiftT k T (AddMonoidAlgebra.single n t) = AddMonoidAlgebra.single (ULift.up n) t := by
  simp only [gmHopfToULiftT, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  change AddMonoidAlgebra.single (0 : ULift.{u} ℤ) t * AddMonoidAlgebra.single (ULift.up n) (1 : T) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma gmHopfToULiftT_coeff {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]
    (p : GmHopf T) (n : ℤ) :
    (gmHopfToULiftT k T p).coeff (ULift.up n) = p.coeff n := by
  classical
  conv_lhs => rw [addMonoidAlgebra_as_sum p]
  rw [map_sum, addMonoidAlgebra_coeff_sum]
  simp_rw [gmHopfToULiftT_single, AddMonoidAlgebra.coeff_single]
  by_cases hn : n ∈ p.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hne
      have hne' : ULift.up.{u} n ≠ ULift.up.{u} m := fun h => hne (congrArg ULift.down h).symm
      exact Finsupp.single_eq_of_ne hne'
    · intro hnot; exact absurd hn hnot
  · rw [Finsupp.notMem_support_iff.mp hn]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne' : m ≠ n := fun h => hn (h ▸ hm)
    have hne : ULift.up.{u} n ≠ ULift.up.{u} m := fun h => hne' (congrArg ULift.down h).symm
    exact Finsupp.single_eq_of_ne hne

/-- Universe-lift bialgebra hom `GmHopf k →ₐc[k] k[ULift.{u} ℤ]`. -/
noncomputable def gmHopfToULift (k : Type u) [CommRing k] :
    GmHopf k →ₐc[k] AddMonoidAlgebra k (ULift.{u} ℤ) :=
  { __ := gmHopfToULiftT k k
    map_smul' := fun c x => map_smul (gmHopfToULiftT k k) c x
    counit_comp := by
      apply AddMonoidAlgebra.lhom_ext'; intro n
      apply LinearMap.ext_ring
      change Coalgebra.counit (R := k) (gmHopfToULiftT k k (AddMonoidAlgebra.single n (1 : k))) =
        Coalgebra.counit (R := k) (AddMonoidAlgebra.single n (1 : k))
      rw [gmHopfToULiftT_single, AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
    map_comp_comul := by
      apply AddMonoidAlgebra.lhom_ext'; intro n
      apply LinearMap.ext_ring
      change TensorProduct.map (gmHopfToULiftT k k).toLinearMap (gmHopfToULiftT k k).toLinearMap
          (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n (1 : k))) =
        Coalgebra.comul (R := k) (gmHopfToULiftT k k (AddMonoidAlgebra.single n (1 : k)))
      rw [gmHopfToULiftT_single, AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp only [AddMonoidAlgebra.lsingle_apply, AlgHom.toLinearMap_apply]
      rw [gmHopfToULiftT_single] }

/-- Universe-lifted cocharacter bialgebra hom `A →ₐc[k] k[ULift.{u} ℤ]`. -/
noncomputable def cocharULift (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    A →ₐc[k] AddMonoidAlgebra k (ULift.{u} ℤ) :=
  (gmHopfToULift k).comp (cocharBialgHom c)

lemma diagCharT_cocharULift (T : Type u) [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    diagCharT T (cocharULift c) = convPost k A (gmHopfToULiftT k T) (cocharT k T c) := by
  apply WithConv.ext; apply AlgHom.ext; intro a
  rw [convPost_ofConv_apply]
  change (AddMonoidAlgebra.mapAlgHom (ULift.{u} ℤ) (Algebra.ofId k T))
      (gmHopfToULiftT k k (cocharBialgHom c a)) =
    gmHopfToULiftT k T (laurentMap k (Algebra.ofId k T) (cocharAlg k c a))
  rw [← cocharBialgHom_toAlgHom]
  have hcomp : (AddMonoidAlgebra.mapAlgHom (ULift.{u} ℤ) (Algebra.ofId k T)).comp (gmHopfToULiftT k k) =
      (gmHopfToULiftT k T).comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T)) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro n
      simp only [AlgHom.comp_apply, gmHopfToULiftT_single, AddMonoidAlgebra.mapAlgHom_single, map_one]
    · exact Subsingleton.elim _ _
  exact AlgHom.congr_fun hcomp (cocharBialgHom c a)

lemma diagOrbitHom_cocharULift (T : Type u) [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (g : WithConv (A →ₐ[k] T)) :
    diagOrbitHom T (cocharULift c) g = convPost k A (gmHopfToULiftT k T) (orbitHom k T c g) := by
  dsimp only [diagOrbitHom, orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_inv, diagCharT_cocharULift]
  have hconst : convPost k A AddMonoidAlgebra.singleZeroAlgHom g =
      convPost k A (gmHopfToULiftT k T) (convPost k A (laurentConst k T) g) := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change AddMonoidAlgebra.single (0 : ULift.{u} ℤ) (g.ofConv a) =
      gmHopfToULiftT k T (AddMonoidAlgebra.single (0 : ℤ) (g.ofConv a))
    rw [gmHopfToULiftT_single]; rfl
  rw [hconst]

lemma dynCoeff_eq_diagConjCoeff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (a : A) :
    dynCoeff k c n a = diagConjCoeff (cocharULift c) (ULift.up n) a := by
  change ((orbitHom k A c (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff n =
    ((diagOrbitHom A (cocharULift c) (WithConv.toConv (AlgHom.id k A))).ofConv a).coeff (ULift.up n)
  rw [diagOrbitHom_cocharULift, convPost_ofConv_apply, gmHopfToULiftT_coeff]

lemma dynamicLeviIdeal_eq_diagCentralizerIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicLeviIdeal k A c = diagCentralizerIdeal k A (cocharULift c) := by
  unfold dynamicLeviIdeal dynamicNonzeroGens diagCentralizerIdeal
  congr 1; ext x
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    refine ⟨a, ULift.up n, fun h0 => hn (congrArg ULift.down h0), dynCoeff_eq_diagConjCoeff c n a⟩
  · rintro ⟨a, ⟨n⟩, hn, rfl⟩
    refine ⟨a, n, fun h0 => hn (by rw [h0]; rfl), (dynCoeff_eq_diagConjCoeff c n a).symm⟩

/-- Weight-`n` projection on `AugDeriv k A J` for a cocharacter `c : 𝔾ₘ ⟶ Spec A`. -/
noncomputable def dynWeightProj {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (D : AugDeriv k A J) :
    AugDeriv k A J :=
  diagWeightProj (cocharULift c) (ULift.up n) D

lemma dynWeightProj_apply {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (D : AugDeriv k A J) (a : A) :
    dynWeightProj c n D a = D (dynCoeff k c n a) := by
  change D (diagConjCoeff (cocharULift c) (ULift.up n) a) = D (dynCoeff k c n a)
  rw [dynCoeff_eq_diagConjCoeff]

open Classical in
lemma orbitHom_toConv_coeff {R : Type u} [CommRing R] [Algebra k R] {J : Ideal R}
    (hJ : J ^ 2 = ⊥) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (D : AugDeriv k A J)
    (a : A) (n : ℤ) :
    ((orbitHom k R c (D.toConv hJ)).ofConv a).coeff n =
      (if n = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0) +
        (dynWeightProj c n D a).1 := by
  have h := diagOrbitHom_toConv_coeff hJ (cocharULift c) D a (ULift.up n)
  rw [diagOrbitHom_cocharULift, convPost_ofConv_apply, gmHopfToULiftT_coeff] at h
  have hiff : (ULift.up.{u} n = (0 : ULift.{u} ℤ)) ↔ (n = 0) :=
    ⟨fun h0 => congrArg ULift.down h0, fun h0 => by rw [h0]; rfl⟩
  simpa [hiff, dynWeightProj] using h

/-- **Smoothness of `L_G(c)`**: for formally smooth `A` over `k`, `A ⧸ dynamicLeviIdeal k A c`
is formally smooth over `k`! -/
theorem formallySmooth_dynamicLevi [Algebra.FormallySmooth k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Algebra.FormallySmooth k (A ⧸ dynamicLeviIdeal k A c) := by
  rw [dynamicLeviIdeal_eq_diagCentralizerIdeal]
  exact formallySmooth_diagCentralizer (cocharULift c)

/-- **Reducedness of `L_G(c)`** for reduced finite-type Hopf `A` over `k = k̄`. -/
theorem isReduced_dynamicLevi [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    _root_.IsReduced (A ⧸ dynamicLeviIdeal k A c) := by
  rw [dynamicLeviIdeal_eq_diagCentralizerIdeal]
  exact isReduced_diagCentralizer (cocharULift c)

/-- **Smoothness of `P_G(c)`** (Conrad–Gabber–Prasad Prop. 2.1.8, via `𝔾ₘ`-equivariant lifting
`h(t) = w(t) · h̃(t)` in `G(R[t])`!): if `A` is formally smooth over `k`, then
`A ⧸ dynamicParabolicIdeal k A c` is formally smooth over `k`! -/
theorem formallySmooth_dynamicParabolic [Algebra.FormallySmooth k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Algebra.FormallySmooth k (A ⧸ dynamicParabolicIdeal k A c) := by
  classical
  let φ := cocharBialgHom c
  have hcocharT_ofConv : ∀ (T : Type u) [CommRing T] [Algebra k T] (a : A),
      (cocharT k T c).ofConv a = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (φ a) := fun T _ _ a => by
    change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharAlg k c a) = _
    rw [← cocharBialgHom_toAlgHom]; rfl
  let I := dynamicParabolicIdeal k A c
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ fbar
  let gbar : WithConv (A →ₐ[k] R ⧸ J) := WithConv.toConv (fbar.comp (Ideal.Quotient.mkₐ k I))
  have hgbar_kills : KillsIdeal k A I gbar := fun x hx => by
    change fbar (Ideal.Quotient.mkₐ k I x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hgbar_par : gbar ∈ parSubgroup k (R ⧸ J) c := (killsIdeal_parabolic_iff (R ⧸ J) gbar).mp hgbar_kills
  obtain ⟨hbar, hhbar⟩ := hgbar_par
  -- Step 1: Lift `hbar ∈ G((R/J)[t])` to `h₀ ∈ G(R[t])` using formal smoothness of `A`!
  let Jt : Ideal (Polynomial R) := Ideal.map Polynomial.C J
  have hJt_sq : Jt ^ 2 = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  have hJt_mem : ∀ p : Polynomial R, p ∈ Jt ↔ ∀ r : ℕ, p.coeff r ∈ J := by
    intro p
    constructor
    · intro hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, ha, rfl⟩ r
        rw [Polynomial.coeff_C]
        split_ifs <;> [exact ha; exact J.zero_mem]
      · intro r; simp
      · intro _ _ _ _ hu hv r; exact J.add_mem (hu r) (hv r)
      · intro q u _ hu r
        rw [smul_eq_mul, Polynomial.coeff_mul]
        exact J.sum_mem fun xy _ => J.mul_mem_left _ (hu xy.2)
    · intro hp
      rw [p.as_sum_range_C_mul_X_pow]
      refine Ideal.sum_mem _ fun r _ => ?_
      rw [mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hp r))
  let qPoly : Polynomial R →ₐ[k] Polynomial (R ⧸ J) := Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k J)
  have hqPoly_surj : Function.Surjective qPoly :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hqPoly_ker : RingHom.ker qPoly.toRingHom = Jt := by
    ext p
    rw [RingHom.mem_ker, hJt_mem]
    constructor
    · intro hp r
      have h1 := congrArg (fun f : Polynomial (R ⧸ J) => f.coeff r) hp
      change (Polynomial.map (Ideal.Quotient.mk J) p).coeff r = 0 at h1
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    · intro hp
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
      change (Polynomial.map (Ideal.Quotient.mk J) p).coeff r = 0
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact hp r
  have hqPoly_nilp : IsNilpotent (RingHom.ker qPoly.toRingHom) := ⟨2, by rw [hqPoly_ker]; exact hJt_sq⟩
  let h₀ : WithConv (A →ₐ[k] Polynomial R) :=
    WithConv.toConv (Algebra.FormallySmooth.liftOfSurjective hbar.ofConv qPoly hqPoly_surj hqPoly_nilp)
  have hh₀_proj : convPost k A qPoly h₀ = hbar := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun
      (Algebra.FormallySmooth.comp_liftOfSurjective hbar.ofConv qPoly hqPoly_surj hqPoly_nilp) a
  -- Step 2: Form the `𝔾ₘ`-equivariance coboundary in `G(R[t][s, s⁻¹])`:
  -- `c₀(s, t) := c(s) · h₀(t) · c(s)⁻¹ · h₀(st)⁻¹`!
  let Rts := GmHopf (Polynomial R)
  let scaleR : Polynomial R →ₐ[R] Rts :=
    Polynomial.aeval (R := R) (AddMonoidAlgebra.single (1 : ℤ) (Polynomial.X : Polynomial R))
  let scale : Polynomial R →ₐ[k] Rts := scaleR.restrictScalars k
  have hscale_C : ∀ r : R, scale (Polynomial.C r) = AddMonoidAlgebra.single 0 (Polynomial.C r) := fun r => by
    change Polynomial.aeval _ (Polynomial.C r) = _
    rw [Polynomial.aeval_C]; rfl
  have hscale_X : scale Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) Polynomial.X :=
    Polynomial.aeval_X _
  have hscale_coeff : ∀ (p : Polynomial R) (q : ℤ) (r : ℕ),
      ((scale p).coeff q).coeff r = if q = (r : ℤ) then p.coeff r else 0 := by
    intro p q r
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [map_sum, addMonoidAlgebra_coeff_sum, poly_finset_sum_coeff]
    have hterm : ∀ j : ℕ, scale (Polynomial.C (p.coeff j) * Polynomial.X ^ j) =
        AddMonoidAlgebra.single (j : ℤ) (Polynomial.C (p.coeff j) * Polynomial.X ^ j) := fun j => by
      rw [map_mul, map_pow, hscale_C, hscale_X]
      have hpow : (AddMonoidAlgebra.single (1 : ℤ) (Polynomial.X : Polynomial R)) ^ j =
          AddMonoidAlgebra.single (j : ℤ) (Polynomial.X ^ j) := by
        induction j with
        | zero =>
          change 1 = AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)
          rw [AddMonoidAlgebra.one_def]
        | succ j ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, pow_succ]
          congr 1
      rw [hpow, AddMonoidAlgebra.single_mul_single, zero_add]
    simp_rw [hterm, AddMonoidAlgebra.coeff_single]
    by_cases hqr : q = (r : ℤ)
    · subst hqr
      simp only [↓reduceIte]
      by_cases hlt : r < p.natDegree + 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          have hne : (r : ℤ) ≠ (j : ℤ) := by omega
          rw [Finsupp.single_eq_of_ne hne, Polynomial.coeff_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hltj := Finset.mem_range.mp hj
        have hne : (r : ℤ) ≠ (j : ℤ) := by omega
        rw [Finsupp.single_eq_of_ne hne, Polynomial.coeff_zero]
    · simp only [hqr, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjq : (j : ℤ) = q
      · rw [hjq, Finsupp.single_eq_same, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right (fun h => by omega)]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hjq), Polynomial.coeff_zero]
  -- Define `c₀ := orbitHom k (Polynomial R) c h₀ * (convPost k A scale h₀)⁻¹` in `G(R[t][s, s⁻¹])`!
  let c₀ : WithConv (A →ₐ[k] Rts) :=
    orbitHom k (Polynomial R) c h₀ * (convPost k A scale h₀)⁻¹
  let Jts : Ideal Rts :=
    Ideal.map ((AddMonoidAlgebra.singleZeroAlgHom (R := k) (A := Polynomial R) (M := ℤ)).toRingHom.comp Polynomial.C) J
  have hJts_sq : Jts ^ 2 = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  have hJts_mem : ∀ p : Rts, p ∈ Jts ↔ ∀ (q : ℤ) (r : ℕ), (p.coeff q).coeff r ∈ J := by
    intro p
    constructor
    · intro hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, ha, rfl⟩ q r
        change ((AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C a)).coeff q).coeff r ∈ J
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hq : q = 0
        · subst hq; simp only [Finsupp.single_eq_same, Polynomial.coeff_C]
          split_ifs <;> [exact ha; exact J.zero_mem]
        · rw [Finsupp.single_eq_of_ne hq]; simp
      · intro _ _; simp
      · intro _ _ _ _ hu hv q r; exact J.add_mem (hu q r) (hv q r)
      · intro f u _ hu q r
        rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, poly_finset_sum_coeff]
        refine J.sum_mem fun q₁ _ => ?_
        rw [Polynomial.coeff_mul]
        exact J.sum_mem fun zw _ => J.mul_mem_left _ (hu (-q₁ + q) zw.2)
    · intro hp
      rw [addMonoidAlgebra_as_sum p]
      refine Ideal.sum_mem _ fun q _ => ?_
      rw [(p.coeff q).as_sum_range_C_mul_X_pow]
      have hsum_single : AddMonoidAlgebra.single q
          (∑ r ∈ Finset.range ((p.coeff q).natDegree + 1),
            Polynomial.C ((p.coeff q).coeff r) * Polynomial.X ^ r) =
          ∑ r ∈ Finset.range ((p.coeff q).natDegree + 1),
            AddMonoidAlgebra.single q (Polynomial.X ^ r) *
              AddMonoidAlgebra.single 0 (Polynomial.C ((p.coeff q).coeff r)) := by
        rw [addMonoidAlgebra_single_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_comm]
      rw [hsum_single]
      exact Ideal.sum_mem _ fun r _ =>
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hp q r))
  -- Check that `c₀` reduces to `1` modulo `Jts`!
  have hc₀_ker : convPost k A (Ideal.Quotient.mkₐ k Jts) c₀ = 1 := by
    let qts : Rts →ₐ[k] GmHopf (Polynomial (R ⧸ J)) := AddMonoidAlgebra.mapAlgHom ℤ qPoly
    have hqts_ker : ∀ p : Rts, qts p = 0 ↔ p ∈ Jts := fun p => by
      rw [hJts_mem]
      constructor
      · intro hp q r
        have h1 := congrArg (fun f : GmHopf (Polynomial (R ⧸ J)) => (f.coeff q).coeff r) hp
        rw [AddMonoidAlgebra.coeff_mapAlgHom] at h1
        change (Polynomial.map (Ideal.Quotient.mk J) (p.coeff q)).coeff r = 0 at h1
        rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at h1
        exact h1
      · intro hp
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
        change (Polynomial.map (Ideal.Quotient.mk J) (p.coeff q)).coeff r = 0
        rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
        exact hp q r
    let scalebarR : Polynomial (R ⧸ J) →ₐ[R ⧸ J] GmHopf (Polynomial (R ⧸ J)) :=
      Polynomial.aeval (R := R ⧸ J) (AddMonoidAlgebra.single (1 : ℤ) (Polynomial.X : Polynomial (R ⧸ J)))
    let scalebar : Polynomial (R ⧸ J) →ₐ[k] GmHopf (Polynomial (R ⧸ J)) := scalebarR.restrictScalars k
    have hbar_equiv : orbitHom k (Polynomial (R ⧸ J)) c hbar = convPost k A scalebar hbar := by
      let emb : GmHopf (Polynomial (R ⧸ J)) →ₐ[k] GmHopf (GmHopf (R ⧸ J)) :=
        AddMonoidAlgebra.mapAlgHom ℤ (polyT k (R ⧸ J))
      have hemb_inj : Function.Injective emb := by
        intro p₁ p₂ h
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
        exact polyT_injective k (R ⧸ J) (by
          have := congrArg (fun f : GmHopf (GmHopf (R ⧸ J)) => f.coeff q) h
          simpa [emb, AddMonoidAlgebra.coeff_mapAlgHom] using this)
      apply WithConv.ext; apply AlgHom.ext; intro a
      apply hemb_inj
      let T2 := GmHopf (GmHopf (R ⧸ J))
      let π₁ : GmHopf (R ⧸ J) →ₐ[k] T2 := AddMonoidAlgebra.singleZeroAlgHom
      let π₂ : GmHopf (R ⧸ J) →ₐ[k] T2 := AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
      let π₁₂ : GmHopf (R ⧸ J) →ₐ[k] T2 :=
        AddMonoidAlgebra.liftNCAlgHom (π₁.comp AddMonoidAlgebra.singleZeroAlgHom)
          { toFun := fun n => AddMonoidAlgebra.single (Multiplicative.toAdd n)
              (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : R ⧸ J))
            map_one' := by
              change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : R ⧸ J)) = 1
              rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
            map_mul' := fun x y => by
              rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
                one_mul] }
          (fun _ _ => Commute.all _ _)
      have hπ₁₂_single : ∀ (n : ℤ) (u : R ⧸ J),
          π₁₂ (AddMonoidAlgebra.single n u) = AddMonoidAlgebra.single n (AddMonoidAlgebra.single n u) := by
        intro n u
        simp only [π₁₂, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, π₁]
        change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 u) *
            AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : R ⧸ J)) = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
          zero_add, mul_one]
      have hLHS_grp : convPost k A emb (orbitHom k (Polynomial (R ⧸ J)) c hbar) =
          convPost k A π₂ (cocharT k (R ⧸ J) c) *
            convPost k A π₁ (orbitHom k (R ⧸ J) c gbar) *
            (convPost k A π₂ (cocharT k (R ⧸ J) c))⁻¹ := by
        dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv]
        have hchar : convPost k A emb (cocharT k (Polynomial (R ⧸ J)) c) =
            convPost k A π₂ (cocharT k (R ⧸ J) c) := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, convPost_ofConv_apply, hcocharT_ofConv, hcocharT_ofConv]
          change AddMonoidAlgebra.mapAlgHom ℤ (polyT k (R ⧸ J))
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial (R ⧸ J))) (φ x)) =
            AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)) (φ x))
          rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp,
            ← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
          congr 2; apply AlgHom.ext; intro r; simp
        have hconst : convPost k A emb (convPost k A (laurentConst k (Polynomial (R ⧸ J))) hbar) =
            convPost k A π₁ (orbitHom k (R ⧸ J) c gbar) := by
          rw [← hhbar]
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          change AddMonoidAlgebra.mapAlgHom ℤ (polyT k (R ⧸ J))
              (AddMonoidAlgebra.single 0 (hbar.ofConv x)) =
            AddMonoidAlgebra.single 0 (polyT k (R ⧸ J) (hbar.ofConv x))
          exact AddMonoidAlgebra.mapAlgHom_single _ 0 _
        rw [hchar, hconst]; rfl
      have hRHS_grp : convPost k A emb (convPost k A scalebar hbar) =
          convPost k A π₁₂ (orbitHom k (R ⧸ J) c gbar) := by
        rw [← hhbar]
        have hcomp : emb.comp scalebar = π₁₂.comp (polyT k (R ⧸ J)) := by
          apply Polynomial.algHom_ext'
          · apply AlgHom.ext; intro r
            change emb (scalebar (Polynomial.C r)) = π₁₂ (polyT k (R ⧸ J) (Polynomial.C r))
            have h1 : scalebar (Polynomial.C r) = AddMonoidAlgebra.single 0 (Polynomial.C r) := by
              change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
            have h2 : polyT k (R ⧸ J) (Polynomial.C r) = AddMonoidAlgebra.single 0 r := by
              change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
            rw [h1, h2, AddMonoidAlgebra.mapAlgHom_single, h2, hπ₁₂_single]
          · simp only [AlgHom.comp_apply]
            have hscX : scalebar Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (Polynomial.X : Polynomial (R ⧸ J)) :=
              Polynomial.aeval_X _
            have hX : polyT k (R ⧸ J) Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (1 : R ⧸ J) := by
              change Polynomial.aeval _ Polynomial.X = _; rw [Polynomial.aeval_X]; rfl
            rw [hscX, hX, hπ₁₂_single, AddMonoidAlgebra.mapAlgHom_single, hX]
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        exact AlgHom.congr_fun hcomp (hbar.ofConv x)
      have hd₁₂ : convPost k A π₁₂ (cocharT k (R ⧸ J) c) =
          convPost k A π₂ (cocharT k (R ⧸ J) c) * convPost k A π₁ (cocharT k (R ⧸ J) c) := by
        apply WithConv.ext
        rw [AlgHom.convMul_def]
        apply AlgHom.toLinearMap_injective; apply LinearMap.ext; intro x
        rw [AlgHom.toLinearMap_apply, convPost_ofConv_apply, hcocharT_ofConv]
        change π₁₂ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)) (φ x)) =
          (Algebra.TensorProduct.lmul' k (S := T2)).toLinearMap
            (TensorProduct.map (convPost k A π₂ (cocharT k (R ⧸ J) c)).ofConv.toLinearMap
              (convPost k A π₁ (cocharT k (R ⧸ J) c)).ofConv.toLinearMap (Coalgebra.comul (R := k) x))
        have hp2 : (convPost k A π₂ (cocharT k (R ⧸ J) c)).ofConv.toLinearMap =
            (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)))).toLinearMap ∘ₗ
              φ.toAlgHom.toLinearMap := by
          apply LinearMap.ext; intro y
          exact (convPost_ofConv_apply k π₂ (cocharT k (R ⧸ J) c) y).trans (congrArg π₂ (hcocharT_ofConv _ y))
        have hp1 : (convPost k A π₁ (cocharT k (R ⧸ J) c)).ofConv.toLinearMap =
            (π₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)))).toLinearMap ∘ₗ
              φ.toAlgHom.toLinearMap := by
          apply LinearMap.ext; intro y
          exact (convPost_ofConv_apply k π₁ (cocharT k (R ⧸ J) c) y).trans (congrArg π₁ (hcocharT_ofConv _ y))
        rw [hp2, hp1, TensorProduct.map_comp, LinearMap.comp_apply, ← bialgHom_map_comul]
        have hlin : (π₁₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)))).toLinearMap =
            ((Algebra.TensorProduct.lmul' k (S := T2)).toLinearMap ∘ₗ
              TensorProduct.map (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)))).toLinearMap
                (π₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (R ⧸ J)))).toLinearMap) ∘ₗ
              Coalgebra.comul (R := k) (A := GmHopf k) := by
          apply AddMonoidAlgebra.lhom_ext'; intro n
          apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
            AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
            Algebra.TensorProduct.lmul'_apply_tmul, AddMonoidAlgebra.mapAlgHom_single, map_one,
            hπ₁₂_single]
          dsimp only [π₁, π₂]
          rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
          change AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : R ⧸ J)) =
            AddMonoidAlgebra.single n (1 : GmHopf (R ⧸ J)) *
              AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single n (1 : R ⧸ J))
          rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
        exact LinearMap.congr_fun hlin (φ x)
      have hboth : convPost k A emb (orbitHom k (Polynomial (R ⧸ J)) c hbar) =
          convPost k A emb (convPost k A scalebar hbar) := by
        rw [hLHS_grp, hRHS_grp]
        dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hd₁₂]
        have hconst : convPost k A π₁ (convPost k A (laurentConst k (R ⧸ J)) gbar) =
            convPost k A π₁₂ (convPost k A (laurentConst k (R ⧸ J)) gbar) := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (gbar.ofConv x)) =
            π₁₂ (AddMonoidAlgebra.single 0 (gbar.ofConv x))
          exact (hπ₁₂_single 0 _).symm
        rw [hconst]; group
      have hb := AlgHom.congr_fun (congrArg WithConv.ofConv hboth) a
      rwa [convPost_ofConv_apply, convPost_ofConv_apply] at hb
    have hqts_c₀ : convPost k A qts c₀ = 1 := by
      dsimp only [c₀]
      rw [map_mul, map_inv]
      have h1 : convPost k A qts (orbitHom k (Polynomial R) c h₀) =
          orbitHom k (Polynomial (R ⧸ J)) c hbar := by
        dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv]
        have hchar : convPost k A qts (cocharT k (Polynomial R) c) =
            cocharT k (Polynomial (R ⧸ J)) c := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, hcocharT_ofConv, hcocharT_ofConv]
          change AddMonoidAlgebra.mapAlgHom ℤ qPoly
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ x)) =
            AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial (R ⧸ J))) (φ x)
          rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
          congr 2; apply AlgHom.ext; intro r; simp
        have hconst : convPost k A qts (convPost k A (laurentConst k (Polynomial R)) h₀) =
            convPost k A (laurentConst k (Polynomial (R ⧸ J))) hbar := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          change qts (AddMonoidAlgebra.single 0 (h₀.ofConv x)) =
            AddMonoidAlgebra.single 0 (hbar.ofConv x)
          rw [AddMonoidAlgebra.mapAlgHom_single]
          congr 1
          have h := AlgHom.congr_fun (congrArg WithConv.ofConv hh₀_proj) x
          rwa [convPost_ofConv_apply] at h
        rw [hchar, hconst]
      have h2 : convPost k A qts (convPost k A scale h₀) = convPost k A scalebar hbar := by
        have hcomp : qts.comp scale = scalebar.comp qPoly := by
          apply Polynomial.algHom_ext'
          · apply AlgHom.ext; intro r
            change qts (scale (Polynomial.C r)) = scalebar (qPoly (Polynomial.C r))
            have h1 : scale (Polynomial.C r) = AddMonoidAlgebra.single 0 (Polynomial.C r) := hscale_C r
            have h2 : qPoly (Polynomial.C r) = Polynomial.C (Ideal.Quotient.mk J r) := Polynomial.map_C _
            have h3 : scalebar (Polynomial.C (Ideal.Quotient.mk J r)) =
                AddMonoidAlgebra.single 0 (Polynomial.C (Ideal.Quotient.mk J r)) := by
              change Polynomial.aeval _ (Polynomial.C _) = _; rw [Polynomial.aeval_C]; rfl
            rw [h1, AddMonoidAlgebra.mapAlgHom_single, h2, h3]
          · simp only [AlgHom.comp_apply]
            have hscX : scale Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) Polynomial.X := hscale_X
            have hscbX : scalebar Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) Polynomial.X :=
              Polynomial.aeval_X _
            have hqX : qPoly Polynomial.X = (Polynomial.X : Polynomial (R ⧸ J)) := Polynomial.map_X _
            rw [hscX, hqX, hscbX, AddMonoidAlgebra.mapAlgHom_single, hqX]
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change (qts.comp scale) (h₀.ofConv x) = scalebar (hbar.ofConv x)
        rw [hcomp, AlgHom.comp_apply]
        congr 1
        have h := AlgHom.congr_fun (congrArg WithConv.ofConv hh₀_proj) x
        rwa [convPost_ofConv_apply] at h
      rw [h1, h2, hbar_equiv, mul_inv_cancel]
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change Ideal.Quotient.mk Jts (c₀.ofConv a) =
      Ideal.Quotient.mk Jts (algebraMap k Rts (Coalgebra.counit (R := k) a))
    rw [Ideal.Quotient.eq, ← hqts_ker, map_sub, AlgHom.commutes]
    have ha := AlgHom.congr_fun (congrArg WithConv.ofConv hqts_c₀) a
    rw [convPost_ofConv_apply] at ha
    change qts (c₀.ofConv a) = algebraMap k _ (Coalgebra.counit (R := k) a) at ha
    rw [ha, sub_self]
  let C₀ : AugDeriv k A Jts := AugDeriv.ofKer hJts_sq hc₀_ker
  -- Extract coefficient derivations `C r q : AugDeriv k A J` (coeff of `t^r s^q`)!
  let C : ℕ → ℤ → AugDeriv k A J := fun r q =>
    { toLinearMap :=
        { toFun := fun a => ⟨((C₀ a).1.coeff q).coeff r, (hJts_mem _).mp (C₀ a).2 q r⟩
          map_add' := fun a b => Subtype.ext (by
            change (((C₀ (a + b)).1).coeff q).coeff r =
              (((C₀ a).1).coeff q).coeff r + (((C₀ b).1).coeff q).coeff r
            rw [map_add, Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              Polynomial.coeff_add])
          map_smul' := fun u a => Subtype.ext (by
            change (((C₀ (u • a)).1).coeff q).coeff r = u • (((C₀ a).1).coeff q).coeff r
            rw [map_smul, Submodule.coe_smul_of_tower, AddMonoidAlgebra.coeff_smul_apply,
              AddMonoidAlgebra.coeff_smul_apply]) }
      leibniz := fun a b => Subtype.ext (by
        change (((C₀ (a * b)).1).coeff q).coeff r =
          Coalgebra.counit (R := k) a • (((C₀ b).1).coeff q).coeff r +
            Coalgebra.counit (R := k) b • (((C₀ a).1).coeff q).coeff r
        rw [C₀.map_mul_leibniz, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
          AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
          AddMonoidAlgebra.coeff_smul_apply]) }
  -- Step 3: Prove the 1-cocycle identity at `q₂ = r` in `R[t][s₁, s₁⁻¹][s₂, s₂⁻¹]`:
  -- `dynWeightProj c q (C r r) + C r q = if q = r then C r r else 0`!
  have hcoc_r : ∀ (r : ℕ) (q : ℤ),
      dynWeightProj c q (C r r) + C r q = if q = (r : ℤ) then C r r else 0 := by
    intro r q
    let R2 := GmHopf Rts -- outer variable `s₂`, inner variable `s₁`!
    let τ₁ : Rts →ₐ[k] R2 := AddMonoidAlgebra.singleZeroAlgHom -- `t ↦ t, s ↦ s₁`
    let emb_t : Polynomial R →ₐ[k] R2 := τ₁.comp AddMonoidAlgebra.singleZeroAlgHom
    let scale₂R : Polynomial R →ₐ[R] R2 :=
      Polynomial.aeval (R := R) (AddMonoidAlgebra.single (1 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) Polynomial.X))
    let scale₂ : Polynomial R →ₐ[k] R2 := scale₂R.restrictScalars k
    let π₂ : Rts →ₐ[k] R2 := AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
    let π₁_sc : Rts →ₐ[k] R2 :=
      AddMonoidAlgebra.liftNCAlgHom scale₂
        { toFun := fun n => AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (Multiplicative.toAdd n) 1)
          map_one' := by
            change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)) = 1
            rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
          map_mul' := fun x y => by
            rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, add_zero,
              AddMonoidAlgebra.single_mul_single, one_mul] }
        (fun _ _ => Commute.all _ _)
    let π₁₂ : Rts →ₐ[k] R2 :=
      AddMonoidAlgebra.liftNCAlgHom emb_t
        { toFun := fun n => AddMonoidAlgebra.single (Multiplicative.toAdd n)
            (AddMonoidAlgebra.single (Multiplicative.toAdd n) 1)
          map_one' := by
            change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)) = 1
            rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
          map_mul' := fun x y => by
            rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
              one_mul] }
        (fun _ _ => Commute.all _ _)
    have hπ₁₂_single : ∀ (n : ℤ) (p : Polynomial R),
        π₁₂ (AddMonoidAlgebra.single n p) = AddMonoidAlgebra.single n (AddMonoidAlgebra.single n p) := by
      intro n p
      dsimp only [π₁₂, emb_t, τ₁, R2, Rts]
      rw [AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
      change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 p) *
          AddMonoidAlgebra.single n (AddMonoidAlgebra.single n 1) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
        zero_add, mul_one]
    have hscale₂_coeff : ∀ (p : Polynomial R) (q₂ q₁ : ℤ) (r : ℕ),
        (((scale₂ p).coeff q₂).coeff q₁).coeff r =
          if q₂ = (r : ℤ) ∧ q₁ = 0 then p.coeff r else 0 := by
      intro p q₂ q₁ r
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [map_sum, addMonoidAlgebra_coeff_sum, addMonoidAlgebra_coeff_sum, poly_finset_sum_coeff]
      have hpow : ∀ j : ℕ, (AddMonoidAlgebra.single (1 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X : Polynomial R))) ^ j =
          AddMonoidAlgebra.single (j : ℤ) (AddMonoidAlgebra.single 0 (Polynomial.X ^ j)) := by
        intro j
        induction j with
        | zero =>
          change 1 = AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R))
          rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
        | succ j ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            add_zero, pow_succ]
          congr 1
      have hterm : ∀ j : ℕ, scale₂ (Polynomial.C (p.coeff j) * Polynomial.X ^ j) =
          AddMonoidAlgebra.single (j : ℤ) (AddMonoidAlgebra.single (0 : ℤ)
            (Polynomial.C (p.coeff j) * Polynomial.X ^ j)) := fun j => by
        rw [map_mul, map_pow]
        have hC : scale₂ (Polynomial.C (p.coeff j)) =
            AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (Polynomial.C (p.coeff j))) := by
          change Polynomial.aeval _ (Polynomial.C (p.coeff j)) = _
          rw [Polynomial.aeval_C]; rfl
        have hX : scale₂ Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (AddMonoidAlgebra.single 0 Polynomial.X) :=
          Polynomial.aeval_X _
        rw [hC, hX, hpow j, AddMonoidAlgebra.single_mul_single, zero_add,
          AddMonoidAlgebra.single_mul_single, zero_add]
      simp_rw [hterm, AddMonoidAlgebra.coeff_single]
      by_cases hcond : q₂ = (r : ℤ) ∧ q₁ = 0
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        by_cases hlt : r < p.natDegree + 1
        · rw [Finset.sum_eq_single r]
          · simp only [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single,
              Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          · intro j _ hjr
            have hne : (r : ℤ) ≠ (j : ℤ) := by omega
            rw [Finsupp.single_eq_of_ne hne]; simp
          · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hltj := Finset.mem_range.mp hj
          have hne : (r : ℤ) ≠ (j : ℤ) := by omega
          rw [Finsupp.single_eq_of_ne hne]; simp
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj2 : (j : ℤ) = q₂
        · rw [hj2, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
          by_cases hq1 : q₁ = 0
          · subst hq1
            simp only [Finsupp.single_eq_same, Polynomial.coeff_C_mul_X_pow]
            rw [ite_eq_right (fun h => hcond ⟨hj2.symm.trans (by omega), rfl⟩)]
          · rw [Finsupp.single_eq_of_ne hq1, Polynomial.coeff_zero]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj2)]; simp
    have hπ₁_sc_single : ∀ (n : ℤ) (p : Polynomial R),
        π₁_sc (AddMonoidAlgebra.single n p) =
          scale₂ p * AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single n 1) := by
      intro n p
      dsimp only [π₁_sc, R2, Rts]
      rw [AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
      rfl
    have hπ₁_sc_coeff : ∀ (f : Rts) (q₂ q₁ : ℤ) (r : ℕ),
        (((π₁_sc f).coeff q₂).coeff q₁).coeff r =
          if q₂ = (r : ℤ) then (f.coeff q₁).coeff r else 0 := by
      intro f q₂ q₁ r
      conv_lhs => rw [addMonoidAlgebra_as_sum f]
      rw [map_sum, addMonoidAlgebra_coeff_sum, addMonoidAlgebra_coeff_sum, poly_finset_sum_coeff]
      have hterm : ∀ n : ℤ,
          (((π₁_sc (AddMonoidAlgebra.single n (f.coeff n))).coeff q₂).coeff q₁).coeff r =
            if q₂ = (r : ℤ) ∧ n = q₁ then (f.coeff n).coeff r else 0 := fun n => by
        rw [hπ₁_sc_single]
        have hmul_inner : ∀ (u : R2),
            ((u * AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single n (1 : Polynomial R))).coeff q₂).coeff q₁ =
              (u.coeff q₂).coeff (q₁ - n) := fun u => by
          rw [AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero,
            AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]
        rw [hmul_inner, hscale₂_coeff]
        by_cases hq2 : q₂ = (r : ℤ)
        · by_cases hnq : n = q₁
          · subst hnq; simp [hq2]
          · have hne : q₁ - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnq)
            simp [hq2, hnq, hne]
        · simp [hq2]
      simp_rw [hterm]
      by_cases hq2 : q₂ = (r : ℤ)
      · simp only [hq2, ↓reduceIte]
        by_cases hmem : q₁ ∈ f.coeff.support
        · rw [Finset.sum_eq_single q₁]
          · simp
          · intro n _ hne; simp [hne]
          · intro hnot; exact absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hne : n ≠ q₁ := fun h => hmem (h ▸ hn)
          simp [hne]
      · simp only [hq2, ↓reduceIte]
        exact Finset.sum_eq_zero fun n _ => by simp
    have hπ₁₂_coeff : ∀ (f : Rts) (q₂ q₁ : ℤ) (r : ℕ),
        (((π₁₂ f).coeff q₂).coeff q₁).coeff r = if q₁ = q₂ then (f.coeff q₁).coeff r else 0 := by
      intro f q₂ q₁ r
      conv_lhs => rw [addMonoidAlgebra_as_sum f]
      rw [map_sum]
      simp_rw [hπ₁₂_single]
      rw [addMonoidAlgebra_coeff_sum, addMonoidAlgebra_coeff_sum, poly_finset_sum_coeff]
      by_cases h12 : q₁ = q₂
      · subst h12
        simp only [↓reduceIte]
        by_cases hmem : q₁ ∈ f.coeff.support
        · rw [Finset.sum_eq_single q₁]
          · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          · intro n _ hne
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]; simp
          · intro hnot; exact absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hne : n ≠ q₁ := fun h => hmem (h ▸ hn)
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]; simp
      · simp only [h12, ↓reduceIte]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn2 : n = q₂
        · subst hn2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne h12, Polynomial.coeff_zero]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hn2)]; simp
    -- Group cocycle identity in `G(R2)`:
    -- `convPost π₁₂ c₀ = (d₁ * convPost π₂ c₀ * d₁⁻¹) * convPost π₁_sc c₀`!
    let d₁ := convPost k A τ₁ (cocharT k (Polynomial R) c)
    let d₂ := convPost k A π₂ (cocharT k (Polynomial R) c)
    have hd₁₂ : convPost k A π₁₂ (cocharT k (Polynomial R) c) = d₁ * d₂ := by
      apply WithConv.ext
      rw [AlgHom.convMul_def]
      apply AlgHom.toLinearMap_injective; apply LinearMap.ext; intro x
      rw [AlgHom.toLinearMap_apply, convPost_ofConv_apply, hcocharT_ofConv]
      change π₁₂ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ x)) =
        (Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap
          (TensorProduct.map d₁.ofConv.toLinearMap d₂.ofConv.toLinearMap (Coalgebra.comul (R := k) x))
      have hd1_lin : d₁.ofConv.toLinearMap =
          (τ₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)))).toLinearMap ∘ₗ
            φ.toAlgHom.toLinearMap := by
        apply LinearMap.ext; intro y
        exact (convPost_ofConv_apply k τ₁ (cocharT k (Polynomial R) c) y).trans (congrArg τ₁ (hcocharT_ofConv _ y))
      have hd2_lin : d₂.ofConv.toLinearMap =
          (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)))).toLinearMap ∘ₗ
            φ.toAlgHom.toLinearMap := by
        apply LinearMap.ext; intro y
        exact (convPost_ofConv_apply k π₂ (cocharT k (Polynomial R) c) y).trans (congrArg π₂ (hcocharT_ofConv _ y))
      rw [hd1_lin, hd2_lin, TensorProduct.map_comp, LinearMap.comp_apply, ← bialgHom_map_comul]
      have hlin : (π₁₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)))).toLinearMap =
          ((Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap ∘ₗ
            TensorProduct.map (τ₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)))).toLinearMap
              (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)))).toLinearMap) ∘ₗ
            Coalgebra.comul (R := k) (A := GmHopf k) := by
        apply AddMonoidAlgebra.lhom_ext'; intro n
        apply LinearMap.ext_ring
        dsimp only [R2, Rts]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul]
        rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hπ₁₂_single]
        dsimp only [τ₁, π₂]
        rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
        change AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : Polynomial R)) =
          AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single n (1 : Polynomial R)) *
            AddMonoidAlgebra.single n (1 : GmHopf (Polynomial R))
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      exact LinearMap.congr_fun hlin (φ x)
    have hπ₁_sc_d : convPost k A π₁_sc (cocharT k (Polynomial R) c) = d₁ := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, convPost_ofConv_apply, hcocharT_ofConv]
      have hcomp : π₁_sc.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R))) =
          τ₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R))) := by
        apply AddMonoidAlgebra.algHom_ext
        · intro n
          simp only [AlgHom.comp_apply]
          rw [AddMonoidAlgebra.mapAlgHom_single, map_one, hπ₁_sc_single, map_one, one_mul]
          rfl
        · exact Subsingleton.elim _ _
      exact AlgHom.congr_fun hcomp (φ x)
    have hscale_comp : π₁_sc.comp scale = π₁₂.comp scale := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext; intro r
        change π₁_sc (scale (Polynomial.C r)) = π₁₂ (scale (Polynomial.C r))
        rw [hscale_C, hπ₁_sc_single, hπ₁₂_single]
        have hC2 : scale₂ (Polynomial.C r) = AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (Polynomial.C r)) := by
          change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
        rw [hC2, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
          add_zero, mul_one]
      · simp only [AlgHom.comp_apply, hscale_X]
        rw [hπ₁_sc_single, hπ₁₂_single]
        have hX2 : scale₂ Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X : Polynomial R)) :=
          Polynomial.aeval_X _
        rw [hX2, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
          zero_add, mul_one]
    have hπ₂_const : π₂.comp (laurentConst k (Polynomial R)) = π₁₂.comp (laurentConst k (Polynomial R)) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext; intro r
        change AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
            (AddMonoidAlgebra.single 0 (Polynomial.C r)) =
          π₁₂ (AddMonoidAlgebra.single 0 (Polynomial.C r))
        rw [AddMonoidAlgebra.mapAlgHom_single, hπ₁₂_single]; rfl
      · change AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (AddMonoidAlgebra.single 0 Polynomial.X) =
          π₁₂ (AddMonoidAlgebra.single 0 Polynomial.X)
        rw [AddMonoidAlgebra.mapAlgHom_single, hπ₁₂_single]; rfl
    have hπ₁_sc_const : π₁_sc.comp (laurentConst k (Polynomial R)) = π₂.comp scale := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext; intro r
        change π₁_sc (AddMonoidAlgebra.single 0 (Polynomial.C r)) =
          AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (scale (Polynomial.C r))
        rw [hπ₁_sc_single, hscale_C, AddMonoidAlgebra.mapAlgHom_single]
        have hC2 : scale₂ (Polynomial.C r) = AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 (Polynomial.C r)) := by
          change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
        rw [hC2, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
          add_zero, mul_one]; rfl
      · simp only [AlgHom.comp_apply, hscale_X]
        change π₁_sc (AddMonoidAlgebra.single 0 Polynomial.X) =
          AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (AddMonoidAlgebra.single 1 Polynomial.X)
        rw [hπ₁_sc_single, AddMonoidAlgebra.mapAlgHom_single]
        have hX2 : scale₂ Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X : Polynomial R)) :=
          Polynomial.aeval_X _
        rw [hX2, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
          add_zero, mul_one]; rfl
    have hcoc_grp : convPost k A π₁₂ c₀ =
        (d₁ * convPost k A π₂ c₀ * d₁⁻¹) * convPost k A π₁_sc c₀ := by
      dsimp only [c₀, orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv,
        map_mul, map_mul, map_mul, map_inv, map_inv,
        hd₁₂, hπ₁_sc_d]
      have hsc : convPost k A π₁_sc (convPost k A scale h₀) = convPost k A π₁₂ (convPost k A scale h₀) := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        exact AlgHom.congr_fun hscale_comp (h₀.ofConv x)
      have hc1 : convPost k A π₂ (convPost k A (laurentConst k (Polynomial R)) h₀) =
          convPost k A π₁₂ (convPost k A (laurentConst k (Polynomial R)) h₀) := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        exact AlgHom.congr_fun hπ₂_const (h₀.ofConv x)
      have hc2 : convPost k A π₁_sc (convPost k A (laurentConst k (Polynomial R)) h₀) =
          convPost k A π₂ (convPost k A scale h₀) := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        exact AlgHom.congr_fun hπ₁_sc_const (h₀.ofConv x)
      rw [hsc, hc1, hc2]
      dsimp only [d₁, d₂]
      group
    -- Express all three terms as `AugDeriv k A J2` and take the `(q₂ = r, q₁ = q, deg = r)` coefficient!
    let J2 : Ideal R2 := Ideal.map (emb_t.toRingHom.comp Polynomial.C) J
    have hJ2_sq : J2 ^ 2 = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
    have hπ_map_Jts : ∀ (ψ : Rts →ₐ[k] R2),
        (∀ a ∈ J, ψ (AddMonoidAlgebra.single 0 (Polynomial.C a)) ∈ J2) →
        ∀ x ∈ Jts, ψ x ∈ J2 := by
      intro ψ hψ x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, rfl⟩; exact hψ a ha
      · exact (map_zero ψ).symm ▸ J2.zero_mem
      · intro _ _ _ _ hu hv; rw [map_add]; exact J2.add_mem hu hv
      · intro u _ _ hu; rw [smul_eq_mul, map_mul]; exact J2.mul_mem_left _ hu
    have hD_lift : ∀ (ψ : Rts →ₐ[k] R2)
        (hψ : ∀ a ∈ J, ψ (AddMonoidAlgebra.single 0 (Polynomial.C a)) ∈ J2),
        ∃ D : AugDeriv k A J2, D.toConv hJ2_sq = convPost k A ψ c₀ ∧
          ∀ a : A, (D a).1 = ψ (C₀ a).1 := fun ψ hψ => by
      let D : AugDeriv k A J2 :=
        { toLinearMap :=
            { toFun := fun a => ⟨ψ (C₀ a).1, hπ_map_Jts ψ hψ _ (C₀ a).2⟩
              map_add' := fun a b => Subtype.ext (by simp [map_add])
              map_smul' := fun u a => Subtype.ext (by
                change ψ (C₀ (u • a)).1 = u • ψ (C₀ a).1
                rw [map_smul, Submodule.coe_smul_of_tower, map_smul]) }
          leibniz := fun a b => Subtype.ext (by
            change ψ (C₀ (a * b)).1 = _
            rw [C₀.map_mul_leibniz]
            simp [map_add, map_smul]) }
      refine ⟨D, ?_, fun _ => rfl⟩
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      have hc₀_a : c₀.ofConv a = algebraMap k Rts (Coalgebra.counit (R := k) a) + (C₀ a).1 :=
        congrArg (fun f : WithConv (A →ₐ[k] Rts) => f.ofConv a)
          (AugDeriv.toConv_ofKer hJts_sq hc₀_ker).symm
      change algebraMap k R2 (Coalgebra.counit (R := k) a) + ψ (C₀ a).1 = ψ (c₀.ofConv a)
      rw [hc₀_a, map_add, AlgHom.commutes]
    obtain ⟨D₁₂, hD₁₂_eq, hD₁₂_val⟩ := hD_lift π₁₂ (fun a ha => by
      rw [hπ₁₂_single]; exact Ideal.mem_map_of_mem _ ha)
    obtain ⟨D₁, hD₁_eq, hD₁_val⟩ := hD_lift π₁_sc (fun a ha => by
      rw [hπ₁_sc_single]
      change scale₂ (Polynomial.C a) * AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 1) ∈ J2
      have hC : scale₂ (Polynomial.C a) = emb_t (Polynomial.C a) := by
        change Polynomial.aeval _ (Polynomial.C a) = _; rw [Polynomial.aeval_C]; rfl
      rw [hC, show AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)) = 1 from by
        rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def], mul_one]
      exact Ideal.mem_map_of_mem _ ha)
    obtain ⟨D₂, hD₂_eq, hD₂_val⟩ := hD_lift π₂ (fun a ha => by
      change AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
        (AddMonoidAlgebra.single 0 (Polynomial.C a)) ∈ J2
      rw [AddMonoidAlgebra.mapAlgHom_single]
      exact Ideal.mem_map_of_mem _ ha)
    have hd₁_D₂_ker := hD₂_eq ▸ AugDeriv.toConv_ker_conj hJ2_sq D₂ d₁
    let D_conj : AugDeriv k A J2 := AugDeriv.ofKer hJ2_sq hd₁_D₂_ker
    have hD_sum : D₁₂ = D_conj + D₁ := by
      apply AugDeriv.toConv_injective hJ2_sq
      rw [AugDeriv.toConv_add, hD₁₂_eq, hD₁_eq, AugDeriv.toConv_ofKer]
      exact hcoc_grp
    -- Compute `(((D_conj a).1.coeff r).coeff q).coeff r = (dynWeightProj c q (C r r) a).1`!
    have hD_conj_coeff : ∀ (a : A),
        ((((D_conj a).1).coeff (r : ℤ)).coeff q).coeff r = (dynWeightProj c q (C r r) a).1 := by
      intro a
      have hmul_τ₁ : ∀ (p : Rts) (u : R2), (τ₁ p * u).coeff (r : ℤ) = p * u.coeff (r : ℤ) := fun p u => by
        change (AddMonoidAlgebra.single (0 : ℤ) p * u).coeff (r : ℤ) = p * u.coeff (r : ℤ)
        rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
      have hmul_τ₁_right : ∀ (u : R2) (p : Rts), (u * τ₁ p).coeff (r : ℤ) = u.coeff (r : ℤ) * p :=
        fun u p => by rw [mul_comm, hmul_τ₁, mul_comm]
      -- Define `ev_r : R2 →ₗ[k] GmHopf R` taking `(u.coeff (r : ℤ))` then taking polynomial `coeff r`!
      let ev_r : R2 →ₗ[k] GmHopf R :=
        { toFun := fun u =>
            AddMonoidAlgebra.ofCoeff ((u.coeff (r : ℤ)).coeff.mapRange (fun p => p.coeff r) (Polynomial.coeff_zero r))
          map_add' := fun u₁ u₂ => by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
            change (((u₁ + u₂).coeff (r : ℤ)).coeff n).coeff r =
              ((u₁.coeff (r : ℤ)).coeff n).coeff r + ((u₂.coeff (r : ℤ)).coeff n).coeff r
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, Polynomial.coeff_add]
          map_smul' := fun u₁ u₂ => by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
            change (((u₁ • u₂).coeff (r : ℤ)).coeff n).coeff r = u₁ • (((u₂.coeff (r : ℤ)).coeff n).coeff r)
            rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
              AddMonoidAlgebra.coeff_smul_apply] }
      have hev_r_apply : ∀ (u : R2) (n : ℤ), (ev_r u).coeff n = ((u.coeff (r : ℤ)).coeff n).coeff r :=
        fun _ _ => rfl
      -- Notice `d₁` has ONLY constant polynomials in `Polynomial R`!
      have hconst_d₁ : ∀ (x : A),
          (cocharT k (Polynomial R) c).ofConv x =
            AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R))
              ((cocharT k R c).ofConv x) := fun x => by
        rw [hcocharT_ofConv, hcocharT_ofConv]
        change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ x) =
          AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R))
            (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (φ x))
        rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
        exact congrArg (fun f => AddMonoidAlgebra.mapAlgHom ℤ f (φ x)) (Subsingleton.elim _ _)
      have hconst_d₁_inv : ∀ (x : A),
          ((cocharT k (Polynomial R) c)⁻¹).ofConv x =
            AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R))
              (((cocharT k R c)⁻¹).ofConv x) := fun x => hconst_d₁ (HopfAlgebra.antipode k x)
      -- For `f ∈ GmHopf R` (lifted to `Rts` via `Polynomial.C`) and `u ∈ R2`, `ev_r (τ₁ (C f) * u) = f * ev_r u`!
      have hev_r_mul_left : ∀ (f : GmHopf R) (u : R2),
          ev_r (τ₁ (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R)) f) * u) =
            f * ev_r u := by
        intro f u
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
        rw [hev_r_apply, hmul_τ₁, AddMonoidAlgebra.coeff_mul_apply_left,
          AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finsupp.sum, poly_finset_sum_coeff]
        have hsub : (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R)) f).coeff.support ⊆
            f.coeff.support := by
          intro x hx
          rw [Finsupp.mem_support_iff] at hx ⊢
          intro h0; apply hx
          change (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R)) f).coeff x = 0
          rw [AddMonoidAlgebra.coeff_mapAlgHom, h0, map_zero]
        rw [Finset.sum_subset hsub (fun x _ hnot => by
          have h0 : (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R)) f).coeff x = 0 :=
            Finsupp.notMem_support_iff.mp hnot
          rw [h0, zero_mul, Polynomial.coeff_zero])]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AddMonoidAlgebra.coeff_mapAlgHom, hev_r_apply]
        change (Polynomial.C (f.coeff x) * (u.coeff (r : ℤ)).coeff (-x + n)).coeff r =
          f.coeff x * ((u.coeff (r : ℤ)).coeff (-x + n)).coeff r
        exact Polynomial.coeff_C_mul _
      have hev_r_mul_right : ∀ (u : R2) (f : GmHopf R),
          ev_r (u * τ₁ (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R)) f)) =
            ev_r u * f := fun u f => by
        rw [mul_comm, hev_r_mul_left, mul_comm]
      -- Compute `ev_r ((d₁ * convPost π₂ c₀ * d₁⁻¹).ofConv a)`:
      have hev_inner : ev_r ((d₁ * convPost k A π₂ c₀ * d₁⁻¹).ofConv a) =
          (if r = 0 then algebraMap k (GmHopf R) (Coalgebra.counit (R := k) a) else 0) +
            ((orbitHom k R c ((C r r).toConv hJ)).ofConv a -
              algebraMap k (GmHopf R) (Coalgebra.counit (R := k) a)) := by
        -- Compare `ev_r ∘ (convPost π₂ c₀)` with `(if r = 0 then ε else 0) + C r r`:
        have hmid : ∀ x : A, ev_r ((convPost k A π₂ c₀).ofConv x) =
            AddMonoidAlgebra.single (0 : ℤ)
              ((if r = 0 then algebraMap k R (Coalgebra.counit (R := k) x) else 0) + (C r r x).1) := by
          intro x
          have hc₀_x : c₀.ofConv x = algebraMap k Rts (Coalgebra.counit (R := k) x) + (C₀ x).1 :=
            congrArg (fun f : WithConv (A →ₐ[k] Rts) => f.ofConv x)
              (AugDeriv.toConv_ofKer hJts_sq hc₀_ker).symm
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
          rw [hev_r_apply, convPost_ofConv_apply]
          change ((AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom (c₀.ofConv x)).coeff (r : ℤ)
              |>.coeff n).coeff r = _
          rw [AddMonoidAlgebra.coeff_mapAlgHom, hc₀_x, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            Polynomial.coeff_add, AddMonoidAlgebra.coeff_single]
          have hconst : (((AddMonoidAlgebra.single (0 : ℤ)
                ((algebraMap k Rts (Coalgebra.counit (R := k) x)).coeff (r : ℤ))).coeff n)).coeff r =
              if n = 0 then (if r = 0 then algebraMap k R (Coalgebra.counit (R := k) x) else 0) else 0 := by
            change ((AddMonoidAlgebra.single (0 : ℤ)
              ((AddMonoidAlgebra.single (0 : ℤ)
                (Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) x)))).coeff (r : ℤ))).coeff n).coeff r = _
            rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
            by_cases hn : n = 0
            · subst hn
              simp only [Finsupp.single_eq_same, ↓reduceIte]
              by_cases hr : r = 0
              · subst hr; simp
              · have hr0 : (0 : ℤ) ≠ (r : ℤ) := by omega
                rw [Finsupp.single_eq_of_ne hr0.symm, Polynomial.coeff_zero, ite_eq_right (fun h => absurd h hr)]
            · rw [Finsupp.single_eq_of_ne hn, Polynomial.coeff_zero, ite_eq_right (fun h => absurd h hn)]
          have hC0 : ((AddMonoidAlgebra.single (0 : ℤ) ((C₀ x).1.coeff (r : ℤ))).coeff n).coeff r =
              if n = 0 then (C r r x).1 else 0 := by
            rw [AddMonoidAlgebra.coeff_single]
            by_cases hn : n = 0
            · subst hn; simp only [Finsupp.single_eq_same, ↓reduceIte]; rfl
            · rw [Finsupp.single_eq_of_ne hn, Polynomial.coeff_zero, ite_eq_right (fun h => absurd h hn)]
          change ((AddMonoidAlgebra.single (0 : ℤ)
                ((algebraMap k Rts (Coalgebra.counit (R := k) x)).coeff (r : ℤ))).coeff n).coeff r +
              ((AddMonoidAlgebra.single (0 : ℤ) ((C₀ x).1.coeff (r : ℤ))).coeff n).coeff r = _
          rw [hconst, hC0]
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn, Finsupp.single_eq_of_ne hn]
        -- Push `ev_r` through `d₁ * _ * d₁⁻¹`!
        let midL : A →ₗ[k] GmHopf R := ev_r ∘ₗ (convPost k A π₂ c₀).ofConv.toLinearMap
        have hlin_push : ev_r ((d₁ * convPost k A π₂ c₀ * d₁⁻¹).ofConv a) =
            (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
              (TensorProduct.map
                ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                  TensorProduct.map (cocharT k R c).ofConv.toLinearMap midL)
                ((cocharT k R c)⁻¹).ofConv.toLinearMap
                ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) := by
          have hmul3 : (d₁ * convPost k A π₂ c₀ * d₁⁻¹).ofConv a =
              (Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap
                (TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap ∘ₗ
                    TensorProduct.map d₁.ofConv.toLinearMap (convPost k A π₂ c₀).ofConv.toLinearMap)
                  (d₁⁻¹).ofConv.toLinearMap
                  ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) := by
            change (Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap
              (TensorProduct.map
                (((Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap ∘ₗ
                  TensorProduct.map d₁.ofConv.toLinearMap (convPost k A π₂ c₀).ofConv.toLinearMap) ∘ₗ
                    Coalgebra.comul (R := k))
                (d₁⁻¹).ofConv.toLinearMap
                (Coalgebra.comul (R := k) a)) = _
            congr 1
            rw [LinearMap.rTensor_def]
            simpa only [LinearMap.comp_id, LinearMap.comp_apply] using
              LinearMap.congr_fun (TensorProduct.map_comp _ _ _ LinearMap.id) (Coalgebra.comul (R := k) a)
          rw [hmul3]
          have hmap : ev_r ∘ₗ (Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap ∘ₗ
                TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := R2)).toLinearMap ∘ₗ
                    TensorProduct.map d₁.ofConv.toLinearMap (convPost k A π₂ c₀).ofConv.toLinearMap)
                  (d₁⁻¹).ofConv.toLinearMap =
              (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                TensorProduct.map
                  ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                    TensorProduct.map (cocharT k R c).ofConv.toLinearMap midL)
                  ((cocharT k R c)⁻¹).ofConv.toLinearMap := by
            apply TensorProduct.ext'; intro t x₃
            induction t using TensorProduct.inductionOn with
            | tmul x₁ x₂ =>
              simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
                AlgHom.toLinearMap_apply, Algebra.TensorProduct.lmul'_apply_tmul]
              have hd1 : d₁.ofConv x₁ =
                  τ₁ (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R))
                    ((cocharT k R c).ofConv x₁)) := by
                rw [convPost_ofConv_apply, hconst_d₁]
              have hd1' : (d₁⁻¹).ofConv x₃ =
                  τ₁ (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.CAlgHom (R := k) (A := R))
                    (((cocharT k R c)⁻¹).ofConv x₃)) := by
                rw [← map_inv, convPost_ofConv_apply, hconst_d₁_inv]
              rw [hd1, hd1', hev_r_mul_right, hev_r_mul_left]
              rfl
            | add t₁ t₂ ht₁ ht₂ =>
              simp only [TensorProduct.add_tmul, map_add, ht₁, ht₂]
          exact LinearMap.congr_fun hmap _
        rw [hlin_push]
        -- Split `midL` into `(const (if r = 0 then ε else 0)) + (const (C r r))`!
        let epsL : A →ₗ[k] GmHopf R :=
          (Algebra.ofId k (GmHopf R)).toLinearMap ∘ₗ Coalgebra.counit (R := k) (A := A)
        let CrrL : A →ₗ[k] GmHopf R :=
          (convPost k A (laurentConst k R) ((C r r).toConv hJ)).ofConv.toLinearMap - epsL
        have hmid_eq : midL = (if r = 0 then epsL else 0) + CrrL := by
          apply LinearMap.ext; intro x
          change ev_r ((convPost k A π₂ c₀).ofConv x) = _
          rw [hmid x]
          by_cases hr : r = 0
          · subst hr
            simp only [↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply, epsL, CrrL,
              LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply, convPost_ofConv_apply]
            change AddMonoidAlgebra.single (0 : ℤ)
                (algebraMap k R (Coalgebra.counit (R := k) x) + (C 0 0 x).1) =
              AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) x)) +
              (AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) x) + (C 0 0 x).1) -
                AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) x)))
            abel
          · simp only [hr, ↓reduceIte, LinearMap.sub_apply,
              zero_add, epsL, CrrL, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Algebra.ofId_apply, convPost_ofConv_apply]
            change AddMonoidAlgebra.single (0 : ℤ) (C r r x).1 =
              AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) x) + (C r r x).1) -
                AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) x))
            rw [AddMonoidAlgebra.single_add, add_sub_cancel_left]
        -- Note `cocharT * epsL * cocharT⁻¹ = epsL` (conjugating `1` gives `1`)!
        have heps_conj : (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
            (TensorProduct.map
              ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                TensorProduct.map (cocharT k R c).ofConv.toLinearMap epsL)
              ((cocharT k R c)⁻¹).ofConv.toLinearMap
              ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) =
            algebraMap k (GmHopf R) (Coalgebra.counit (R := k) a) := by
          have h1 : (cocharT k R c * 1 * (cocharT k R c)⁻¹).ofConv a =
              algebraMap k (GmHopf R) (Coalgebra.counit (R := k) a) := by
            rw [mul_one, mul_inv_cancel]; rfl
          refine Eq.trans ?_ h1
          change _ = (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
            (TensorProduct.map
              (((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                TensorProduct.map (cocharT k R c).ofConv.toLinearMap epsL) ∘ₗ
                  Coalgebra.comul (R := k))
              ((cocharT k R c)⁻¹).ofConv.toLinearMap
              (Coalgebra.comul (R := k) a))
          congr 1
          rw [LinearMap.rTensor_def]
          simpa only [LinearMap.comp_id, LinearMap.comp_apply] using
            (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ LinearMap.id) (Coalgebra.comul (R := k) a)).symm
        have htot_conj : (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
            (TensorProduct.map
              ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                TensorProduct.map (cocharT k R c).ofConv.toLinearMap
                  (convPost k A (laurentConst k R) ((C r r).toConv hJ)).ofConv.toLinearMap)
              ((cocharT k R c)⁻¹).ofConv.toLinearMap
              ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) =
            (orbitHom k R c ((C r r).toConv hJ)).ofConv a := by
          change _ = (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
            (TensorProduct.map
              (((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                TensorProduct.map (cocharT k R c).ofConv.toLinearMap
                  (convPost k A (laurentConst k R) ((C r r).toConv hJ)).ofConv.toLinearMap) ∘ₗ
                    Coalgebra.comul (R := k))
              ((cocharT k R c)⁻¹).ofConv.toLinearMap
              (Coalgebra.comul (R := k) a))
          congr 1
          rw [LinearMap.rTensor_def]
          simpa only [LinearMap.comp_id, LinearMap.comp_apply] using
            (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ LinearMap.id) (Coalgebra.comul (R := k) a)).symm
        have hconj_sub : ∀ f g : A →ₗ[k] GmHopf R,
            (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
              (TensorProduct.map
                ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                  TensorProduct.map (cocharT k R c).ofConv.toLinearMap (f - g))
                ((cocharT k R c)⁻¹).ofConv.toLinearMap
                ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) =
            (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
              (TensorProduct.map
                ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                  TensorProduct.map (cocharT k R c).ofConv.toLinearMap f)
                ((cocharT k R c)⁻¹).ofConv.toLinearMap
                ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) -
            (Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap
              (TensorProduct.map
                ((Algebra.TensorProduct.lmul' k (S := GmHopf R)).toLinearMap ∘ₗ
                  TensorProduct.map (cocharT k R c).ofConv.toLinearMap g)
                ((cocharT k R c)⁻¹).ofConv.toLinearMap
                ((Coalgebra.comul (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) a))) := by
          intro f g
          have hsub : TensorProduct.map (cocharT k R c).ofConv.toLinearMap (f - g) =
              TensorProduct.map (cocharT k R c).ofConv.toLinearMap f -
                TensorProduct.map (cocharT k R c).ofConv.toLinearMap g := by
            apply TensorProduct.ext'; intro x y; simp [TensorProduct.tmul_sub]
          have hsub2 : ∀ h₁ h₂ : A ⊗[k] A →ₗ[k] GmHopf R,
              TensorProduct.map (h₁ - h₂) ((cocharT k R c)⁻¹).ofConv.toLinearMap =
                TensorProduct.map h₁ ((cocharT k R c)⁻¹).ofConv.toLinearMap -
                  TensorProduct.map h₂ ((cocharT k R c)⁻¹).ofConv.toLinearMap := by
            intro h₁ h₂; apply TensorProduct.ext'; intro x y; simp [TensorProduct.sub_tmul]
          rw [hsub, LinearMap.comp_sub, hsub2, LinearMap.sub_apply, map_sub]
        rw [hmid_eq, TensorProduct.map_add_right, LinearMap.comp_add, TensorProduct.map_add_left,
          LinearMap.add_apply, map_add, hconj_sub, htot_conj, heps_conj]
        by_cases hr : r = 0
        · simp only [hr, ↓reduceIte, heps_conj]
        · simp only [hr, ↓reduceIte]
          have h0 : TensorProduct.map (cocharT k R c).ofConv.toLinearMap (0 : A →ₗ[k] GmHopf R) = 0 := by
            apply TensorProduct.ext'; intro x y; simp
          have h0' : TensorProduct.map (0 : A ⊗[k] A →ₗ[k] GmHopf R) ((cocharT k R c)⁻¹).ofConv.toLinearMap = 0 := by
            apply TensorProduct.ext'; intro x y; simp
          rw [h0, LinearMap.comp_zero, h0', LinearMap.zero_apply, map_zero, zero_add]
      -- Compare with `D_conj`!
      have hconj_a : (d₁ * convPost k A π₂ c₀ * d₁⁻¹).ofConv a =
          algebraMap k R2 (Coalgebra.counit (R := k) a) + (D_conj a).1 :=
        congrArg (fun f : WithConv (A →ₐ[k] R2) => f.ofConv a)
          (AugDeriv.toConv_ofKer hJ2_sq hd₁_D₂_ker).symm
      have h1 := congrArg (fun u : R2 => (ev_r u).coeff q) hconj_a
      rw [hev_inner, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub_apply,
        orbitHom_toConv_coeff hJ c (C r r) a q] at h1
      have hconst_R2 : (ev_r (algebraMap k R2 (Coalgebra.counit (R := k) a))).coeff q =
          if r = 0 then (if q = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0) else 0 := by
        rw [hev_r_apply]
        change (((AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ)
          (Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) a))))).coeff (r : ℤ)).coeff q).coeff r = _
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hr : r = 0
        · subst hr
          simp only [Nat.cast_zero, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single, ↓reduceIte]
          by_cases hq : q = 0
          · subst hq; simp
          · simp [hq, Finsupp.single_eq_of_ne hq]
        · have hr0 : (0 : ℤ) ≠ (r : ℤ) := by omega
          rw [Finsupp.single_eq_of_ne hr0.symm, ite_eq_right (fun h => absurd h hr)]; simp
      have hconst_Gm : (algebraMap k (GmHopf R) (Coalgebra.counit (R := k) a)).coeff q =
          if q = 0 then algebraMap k R (Coalgebra.counit (R := k) a) else 0 := by
        change (AddMonoidAlgebra.single (0 : ℤ) (algebraMap k R (Coalgebra.counit (R := k) a))).coeff q = _
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hq : q = 0
        · subst hq; simp
        · simp [hq, Finsupp.single_eq_of_ne hq]
      rw [hconst_R2, hconst_Gm, hev_r_apply] at h1
      by_cases hr : r = 0
      · subst hr
        simp only [↓reduceIte, hconst_Gm] at h1
        linear_combination -h1
      · simp only [hr, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_add] at h1
        linear_combination -h1
    -- Take the `(q₂ = r, q₁ = q, deg = r)` coefficient of `hD_sum : D₁₂ = D_conj + D₁`!
    apply AugDeriv.ext; intro a
    apply Subtype.ext
    have hval := congrArg (fun D : AugDeriv k A J2 => (((D a).1.coeff (r : ℤ)).coeff q).coeff r) hD_sum
    dsimp only [R2, Rts] at hval
    simp only [AugDeriv.add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hval
    rw [hD₁₂_val, hπ₁₂_coeff, hD_conj_coeff, hD₁_val, hπ₁_sc_coeff] at hval
    simp only [↓reduceIte] at hval
    change (dynWeightProj c q (C r r) a).1 + (((C₀ a).1).coeff q).coeff r = ((if q = (r : ℤ) then C r r else 0) a).1
    rw [← hval]
    split_ifs with hqr
    · subst hqr; rfl
    · rfl
  -- Step 4: Construct the polynomial `W : AugDeriv k A Jt` whose `r`-th coefficient is `C r r`!
  let W : AugDeriv k A Jt :=
    { toLinearMap :=
        { toFun := fun a =>
            ⟨∑ r ∈ Finset.range ((∑ q ∈ (C₀ a).1.coeff.support, ((C₀ a).1.coeff q).natDegree) + 1),
                Polynomial.C (C r r a).1 * Polynomial.X ^ r,
             (hJt_mem _).mpr fun r => by
               rw [poly_finset_sum_coeff]
               refine J.sum_mem fun j _ => ?_
               rw [Polynomial.coeff_C_mul_X_pow]
               split_ifs <;> [exact (C j j a).2; exact J.zero_mem]⟩
          map_add' := fun a b => Subtype.ext (by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
            simp only [Submodule.coe_add, Polynomial.coeff_add, poly_finset_sum_coeff,
              Polynomial.coeff_C_mul_X_pow]
            have hW_coeff : ∀ (x : A) (N : ℕ),
                (∀ j, N ≤ j → (C j j x).1 = 0) →
                (∑ j ∈ Finset.range N, if r = j then (C j j x).1 else 0) = (C r r x).1 := fun x N hN => by
              by_cases hr : r < N
              · rw [Finset.sum_eq_single r]
                · simp
                · intro j _ hjr; simp [Ne.symm hjr]
                · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
              · rw [hN r (by omega)]
                exact Finset.sum_eq_zero fun j hj => by
                  have := Finset.mem_range.mp hj
                  simp [show r ≠ j by omega]
            have hbound : ∀ (x : A) (j : ℕ),
                (∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree) + 1 ≤ j →
                (C j j x).1 = 0 := fun x j hj => by
              change (((C₀ x).1.coeff (j : ℤ)).coeff j) = 0
              by_cases hmem : (j : ℤ) ∈ (C₀ x).1.coeff.support
              · apply Polynomial.coeff_eq_zero_of_natDegree_lt
                have hle : (((C₀ x).1.coeff (j : ℤ)).natDegree) ≤
                    ∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree :=
                  Finset.single_le_sum (f := fun q : ℤ => ((C₀ x).1.coeff q).natDegree)
                    (fun _ _ => Nat.zero_le _) hmem
                omega
              · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
            rw [hW_coeff (a + b) _ (hbound (a + b)), hW_coeff a _ (hbound a),
              hW_coeff b _ (hbound b)]
            exact congrArg Subtype.val (map_add (C r r) a b))
          map_smul' := fun u a => Subtype.ext (by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
            simp only [RingHom.id_apply, Submodule.coe_smul_of_tower,
              AddMonoidAlgebra.coeff_smul_apply, poly_finset_sum_coeff,
              Polynomial.coeff_C_mul_X_pow]
            have hbound : ∀ (x : A) (j : ℕ),
                (∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree) + 1 ≤ j →
                (C j j x).1 = 0 := fun x j hj => by
              change (((C₀ x).1.coeff (j : ℤ)).coeff j) = 0
              by_cases hmem : (j : ℤ) ∈ (C₀ x).1.coeff.support
              · apply Polynomial.coeff_eq_zero_of_natDegree_lt
                have hle : (((C₀ x).1.coeff (j : ℤ)).natDegree) ≤
                    ∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree :=
                  Finset.single_le_sum (f := fun q : ℤ => ((C₀ x).1.coeff q).natDegree)
                    (fun _ _ => Nat.zero_le _) hmem
                omega
              · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
            have hW_coeff : ∀ (x : A) (N : ℕ),
                (∀ j, N ≤ j → (C j j x).1 = 0) →
                (∑ j ∈ Finset.range N, if r = j then (C j j x).1 else 0) = (C r r x).1 := fun x N hN => by
              by_cases hr : r < N
              · rw [Finset.sum_eq_single r]
                · simp
                · intro j _ hjr; simp [Ne.symm hjr]
                · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
              · rw [hN r (by omega)]
                exact Finset.sum_eq_zero fun j hj => by
                  have := Finset.mem_range.mp hj
                  simp [show r ≠ j by omega]
            rw [hW_coeff (u • a) _ (hbound (u • a)), hW_coeff a _ (hbound a)]
            exact congrArg Subtype.val (map_smul (C r r) u a)) }
      leibniz := fun a b => Subtype.ext (by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Polynomial.coeff_add,
          AddMonoidAlgebra.coeff_smul_apply, poly_finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
        have hbound : ∀ (x : A) (j : ℕ),
            (∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree) + 1 ≤ j →
            (C j j x).1 = 0 := fun x j hj => by
          change (((C₀ x).1.coeff (j : ℤ)).coeff j) = 0
          by_cases hmem : (j : ℤ) ∈ (C₀ x).1.coeff.support
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hle : (((C₀ x).1.coeff (j : ℤ)).natDegree) ≤
                ∑ q ∈ (C₀ x).1.coeff.support, ((C₀ x).1.coeff q).natDegree :=
              Finset.single_le_sum (f := fun q : ℤ => ((C₀ x).1.coeff q).natDegree)
                (fun _ _ => Nat.zero_le _) hmem
            omega
          · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
        have hW_coeff : ∀ (x : A) (N : ℕ),
            (∀ j, N ≤ j → (C j j x).1 = 0) →
            (∑ j ∈ Finset.range N, if r = j then (C j j x).1 else 0) = (C r r x).1 := fun x N hN => by
          by_cases hr : r < N
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hjr; simp [Ne.symm hjr]
            · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
          · rw [hN r (by omega)]
            exact Finset.sum_eq_zero fun j hj => by
              have := Finset.mem_range.mp hj
              simp [show r ≠ j by omega]
        rw [hW_coeff (a * b) _ (hbound (a * b)), hW_coeff a _ (hbound a),
          hW_coeff b _ (hbound b)]
        exact congrArg Subtype.val ((C r r).map_mul_leibniz a b)) }
  have hW_coeff : ∀ (a : A) (r : ℕ), (W a).1.coeff r = (C r r a).1 := fun a r => by
    change (∑ j ∈ Finset.range _, Polynomial.C (C j j a).1 * Polynomial.X ^ j).coeff r = (C r r a).1
    rw [poly_finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r < (∑ q ∈ (C₀ a).1.coeff.support, ((C₀ a).1.coeff q).natDegree) + 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [Ne.symm hjr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · have h0 : (C r r a).1 = 0 := by
        change (((C₀ a).1.coeff (r : ℤ)).coeff r) = 0
        by_cases hmem : (r : ℤ) ∈ (C₀ a).1.coeff.support
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hle : (((C₀ a).1.coeff (r : ℤ)).natDegree) ≤
              ∑ q ∈ (C₀ a).1.coeff.support, ((C₀ a).1.coeff q).natDegree :=
            Finset.single_le_sum (f := fun q : ℤ => ((C₀ a).1.coeff q).natDegree)
              (fun _ _ => Nat.zero_le _) hmem
          omega
        · rw [Finsupp.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
      rw [h0]
      exact Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        simp [show r ≠ j by omega]
  -- Step 5: Twist `h := W.toConv hJt_sq * h₀ ∈ G(R[t])` and verify `orbitHom h = convPost scale h`!
  let h : WithConv (A →ₐ[k] Polynomial R) := W.toConv hJt_sq * h₀
  have hh_equiv : orbitHom k (Polynomial R) c h = convPost k A scale h := by
    apply eq_of_mul_inv_eq_one
    dsimp only [h]
    rw [map_mul, map_mul, mul_inv_rev]
    have hrew : orbitHom k (Polynomial R) c (W.toConv hJt_sq) * orbitHom k (Polynomial R) c h₀ *
          ((convPost k A scale h₀)⁻¹ * (convPost k A scale (W.toConv hJt_sq))⁻¹) =
        orbitHom k (Polynomial R) c (W.toConv hJt_sq) * c₀ *
          (convPost k A scale (W.toConv hJt_sq))⁻¹ := by
      dsimp only [c₀]; group
    rw [hrew]
    have h1_ker : convPost k A (Ideal.Quotient.mkₐ k Jts)
        (orbitHom k (Polynomial R) c (W.toConv hJt_sq)) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply]
      change Ideal.Quotient.mk Jts ((orbitHom k (Polynomial R) c (W.toConv hJt_sq)).ofConv a) =
        Ideal.Quotient.mk Jts (algebraMap k Rts (Coalgebra.counit (R := k) a))
      rw [Ideal.Quotient.eq, hJts_mem]
      intro q r
      rw [AddMonoidAlgebra.coeff_sub_apply, orbitHom_toConv_coeff hJt_sq c W a q]
      have hconst : (algebraMap k Rts (Coalgebra.counit (R := k) a)).coeff q =
          if q = 0 then Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) a)) else 0 := by
        change (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) a)))).coeff q = _
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hq : q = 0
        · subst hq; simp
        · simp [hq, Finsupp.single_eq_of_ne hq]
      rw [hconst]
      have hadd_sub : ((if q = 0 then algebraMap k (Polynomial R) (Coalgebra.counit (R := k) a) else 0) +
            (dynWeightProj c q W a).1 -
            if q = 0 then Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) a)) else 0) =
          (dynWeightProj c q W a).1 := by
        split_ifs <;> simp
      rw [hadd_sub]
      exact (hJt_mem _).mp (dynWeightProj c q W a).2 r
    have h3_ker : convPost k A (Ideal.Quotient.mkₐ k Jts)
        (convPost k A scale (W.toConv hJt_sq)) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro a
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      change Ideal.Quotient.mk Jts (scale (algebraMap k (Polynomial R) (Coalgebra.counit (R := k) a) + (W a).1)) =
        Ideal.Quotient.mk Jts (algebraMap k Rts (Coalgebra.counit (R := k) a))
      rw [map_add, AlgHom.commutes, Ideal.Quotient.eq, add_sub_cancel_left, hJts_mem]
      intro q r
      rw [hscale_coeff, hW_coeff]
      split_ifs <;> [exact (C r r a).2; exact J.zero_mem]
    let E₁ := AugDeriv.ofKer hJts_sq h1_ker
    let E₃ := AugDeriv.ofKer hJts_sq h3_ker
    rw [← AugDeriv.toConv_ofKer hJts_sq h1_ker, ← AugDeriv.toConv_ofKer hJts_sq hc₀_ker,
      ← AugDeriv.toConv_ofKer hJts_sq h3_ker, ← AugDeriv.toConv_neg,
      ← AugDeriv.toConv_add, ← AugDeriv.toConv_add]
    have hsum0 : E₁ + C₀ + (-E₃) = 0 := by
      apply AugDeriv.ext; intro a
      apply Subtype.ext
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro r
      change ((E₁ a).1.coeff q).coeff r + ((C₀ a).1.coeff q).coeff r + ((-(E₃ a).1).coeff q).coeff r = 0
      have hE₁ : ((E₁ a).1.coeff q).coeff r = (dynWeightProj c q (C r r) a).1 := by
        have h := congrArg (fun f : WithConv (A →ₐ[k] Rts) => ((f.ofConv a).coeff q).coeff r)
          (AugDeriv.toConv_ofKer hJts_sq h1_ker)
        rw [orbitHom_toConv_coeff hJt_sq c W a q, AugDeriv.toConv_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Polynomial.coeff_add, Polynomial.coeff_add] at h
        have hconst : ((algebraMap k Rts (Coalgebra.counit (R := k) a)).coeff q).coeff r =
            ((if q = 0 then algebraMap k (Polynomial R) (Coalgebra.counit (R := k) a) else 0)).coeff r := by
          change ((AddMonoidAlgebra.single (0 : ℤ)
            (Polynomial.C (algebraMap k R (Coalgebra.counit (R := k) a)))).coeff q).coeff r = _
          rw [AddMonoidAlgebra.coeff_single]
          by_cases hq : q = 0
          · subst hq; simp
          · simp [hq, Finsupp.single_eq_of_ne hq]
        rw [hconst] at h
        have h2 := add_left_cancel h
        rw [h2, dynWeightProj_apply, dynWeightProj_apply]
        exact hW_coeff (dynCoeff k c q a) r
      have hE₃ : ((E₃ a).1.coeff q).coeff r = if q = (r : ℤ) then (C r r a).1 else 0 := by
        have h := congrArg (fun f : WithConv (A →ₐ[k] Rts) => ((f.ofConv a).coeff q).coeff r)
          (AugDeriv.toConv_ofKer hJts_sq h3_ker)
        rw [AugDeriv.toConv_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Polynomial.coeff_add, convPost_ofConv_apply] at h
        change ((algebraMap k Rts (Coalgebra.counit (R := k) a)).coeff q).coeff r + ((E₃ a).1.coeff q).coeff r =
          ((scale (algebraMap k (Polynomial R) (Coalgebra.counit (R := k) a) + (W a).1)).coeff q).coeff r at h
        rw [map_add, AlgHom.commutes, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Polynomial.coeff_add] at h
        have h2 := add_left_cancel h
        rw [h2, hscale_coeff, hW_coeff]
      rw [hE₁, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Polynomial.coeff_neg, hE₃]
      have hc := congrArg (fun D : AugDeriv k A J => (D a).1) (hcoc_r r q)
      change (dynWeightProj c q (C r r) a).1 + ((C₀ a).1.coeff q).coeff r =
          ((if q = (r : ℤ) then C r r else 0) a).1 at hc
      rw [hc]
      split_ifs
      · ring
      · simp
    rw [hsum0, AugDeriv.toConv_zero]
  -- Step 6: Evaluate `h` at `t = 1` to get `g ∈ P_G(c)(R)` lifting `gbar`!
  let ev1 : Polynomial R →ₐ[k] R := (Polynomial.aeval (1 : R)).restrictScalars k
  let g : WithConv (A →ₐ[k] R) := convPost k A ev1 h
  have hg_par : g ∈ parSubgroup k R c := by
    refine ⟨h, ?_⟩
    let ev1_s : Rts →ₐ[k] GmHopf R := AddMonoidAlgebra.mapAlgHom ℤ ev1
    have h1 := congrArg (convPost k A ev1_s) hh_equiv
    have hLHS : convPost k A ev1_s (orbitHom k (Polynomial R) c h) = orbitHom k R c g := by
      dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk, g]
      rw [map_mul, map_mul, map_inv]
      have hchar : convPost k A ev1_s (cocharT k (Polynomial R) c) = cocharT k R c := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, hcocharT_ofConv, hcocharT_ofConv]
        change AddMonoidAlgebra.mapAlgHom ℤ ev1
            (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ x)) =
          AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (φ x)
        rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
        congr 2; apply AlgHom.ext; intro r; simp
      have hconst : convPost k A ev1_s (convPost k A (laurentConst k (Polynomial R)) h) =
          convPost k A (laurentConst k R) (convPost k A ev1 h) := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom ℤ ev1 (AddMonoidAlgebra.single 0 (h.ofConv x)) =
          AddMonoidAlgebra.single 0 (ev1 (h.ofConv x))
        exact AddMonoidAlgebra.mapAlgHom_single ev1 0 _
      rw [hchar, hconst]
    have hRHS : convPost k A ev1_s (convPost k A scale h) = convPost k A (polyT k R) h := by
      have hcomp : ev1_s.comp scale = polyT k R := by
        apply Polynomial.algHom_ext'
        · apply AlgHom.ext; intro r
          change ev1_s (scale (Polynomial.C r)) = polyT k R (Polynomial.C r)
          rw [hscale_C, AddMonoidAlgebra.mapAlgHom_single]
          have hev : ev1 (Polynomial.C r) = r := Polynomial.aeval_C _ r
          have hp : polyT k R (Polynomial.C r) = AddMonoidAlgebra.single 0 r := by
            change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
          rw [hev, hp]
        · simp only [AlgHom.comp_apply, hscale_X]
          change AddMonoidAlgebra.mapAlgHom ℤ ev1 (AddMonoidAlgebra.single (1 : ℤ) Polynomial.X) =
            polyT k R Polynomial.X
          rw [AddMonoidAlgebra.mapAlgHom_single]
          have hev : ev1 Polynomial.X = (1 : R) := Polynomial.aeval_X _
          have hp : polyT k R Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (1 : R) := by
            change Polynomial.aeval _ Polynomial.X = _; rw [Polynomial.aeval_X]; rfl
          rw [hev, hp]
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      exact AlgHom.congr_fun hcomp (h.ofConv x)
    rw [hLHS, hRHS] at h1
    exact h1.symm
  have hg_kills : KillsIdeal k A I g := (killsIdeal_parabolic_iff R g).mpr hg_par
  refine ⟨Ideal.Quotient.liftₐ I g.ofConv hg_kills, ?_⟩
  apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
  change Ideal.Quotient.mkₐ k J (g.ofConv a) = gbar.ofConv a
  have hproj_h : convPost k A qPoly h = hbar := by
    dsimp only [h]
    rw [map_mul]
    have hW_ker : convPost k A qPoly (W.toConv hJt_sq) = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply]
      change qPoly (algebraMap k (Polynomial R) (Coalgebra.counit (R := k) x) + (W x).1) =
        algebraMap k (Polynomial (R ⧸ J)) (Coalgebra.counit (R := k) x)
      rw [map_add, AlgHom.commutes]
      have h0 : qPoly (W x).1 = 0 := by
        change (W x).1 ∈ RingHom.ker qPoly.toRingHom
        rw [hqPoly_ker]; exact (W x).2
      rw [h0, add_zero]
    rw [hW_ker]
    exact (one_mul _).trans hh₀_proj
  let ev1bar : Polynomial (R ⧸ J) →ₐ[k] R ⧸ J := (Polynomial.aeval (1 : R ⧸ J)).restrictScalars k
  have hev1_comm : (Ideal.Quotient.mkₐ k J).comp ev1 = ev1bar.comp qPoly := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext; intro r
      change Ideal.Quotient.mk J (ev1 (Polynomial.C r)) = ev1bar (qPoly (Polynomial.C r))
      have h1 : ev1 (Polynomial.C r) = r := Polynomial.aeval_C _ r
      have h2 : qPoly (Polynomial.C r) = Polynomial.C (Ideal.Quotient.mk J r) := Polynomial.map_C _
      have h3 : ev1bar (Polynomial.C (Ideal.Quotient.mk J r)) = Ideal.Quotient.mk J r :=
        Polynomial.aeval_C _ _
      rw [h1, h2, h3]
    · change Ideal.Quotient.mk J (ev1 Polynomial.X) = ev1bar (qPoly Polynomial.X)
      have h1 : ev1 Polynomial.X = (1 : R) := Polynomial.aeval_X _
      have h2 : qPoly Polynomial.X = (Polynomial.X : Polynomial (R ⧸ J)) := Polynomial.map_X _
      have h3 : ev1bar Polynomial.X = (1 : R ⧸ J) := Polynomial.aeval_X _
      rw [h1, h2, h3, map_one]
  have hgbar_ev1 : convPost k A ev1bar hbar = gbar := by
    have h1 := congrArg (convPost k A (evalOneT k (R ⧸ J))) hhbar
    have hL : convPost k A (evalOneT k (R ⧸ J)) (convPost k A (polyT k (R ⧸ J)) hbar) =
        convPost k A ev1bar hbar := by
      have hcomp : (evalOneT k (R ⧸ J)).comp (polyT k (R ⧸ J)) = ev1bar := by
        apply Polynomial.algHom_ext'
        · apply AlgHom.ext; intro r
          change evalOneT k (R ⧸ J) (polyT k (R ⧸ J) (Polynomial.C r)) = ev1bar (Polynomial.C r)
          have h2 : polyT k (R ⧸ J) (Polynomial.C r) = laurentConst k (R ⧸ J) r := by
            change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
          have h3 : ev1bar (Polynomial.C r) = r := Polynomial.aeval_C _ r
          rw [h2, ← AlgHom.comp_apply, evalOneT_comp_const, AlgHom.id_apply, h3]
        · change evalOneT k (R ⧸ J) (polyT k (R ⧸ J) Polynomial.X) = ev1bar Polynomial.X
          have h2 : polyT k (R ⧸ J) Polynomial.X = (LaurentPolynomial.T (1 : ℤ) : GmHopf (R ⧸ J)) := by
            change Polynomial.aeval _ Polynomial.X = _; rw [Polynomial.aeval_X]
          have h3 : ev1bar Polynomial.X = (1 : R ⧸ J) := Polynomial.aeval_X _
          rw [h2, h3]
          change (GmHopf.evalUnit (R ⧸ J) (1 : (R ⧸ J)ˣ)) (LaurentPolynomial.T (1 : ℤ)) = 1
          rw [GmHopf.evalUnit_T]; simp
      apply WithConv.ext; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
      exact AlgHom.congr_fun hcomp (hbar.ofConv x)
    rw [hL, convPost_evalOneT_orbitHom] at h1
    exact h1
  have hproj_g : convPost k A (Ideal.Quotient.mkₐ k J) g = gbar := by
    rw [← hgbar_ev1, ← hproj_h]
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    exact AlgHom.congr_fun hev1_comm (h.ofConv x)
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) g a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv hproj_g) a)

/-- **Smoothness of `U_G(c)`**: for formally smooth `A` over `k`,
`A ⧸ dynamicUnipotentIdeal k A c` is formally smooth over `k`! -/
theorem formallySmooth_dynamicUnipotent [Algebra.FormallySmooth k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Algebra.FormallySmooth k (A ⧸ dynamicUnipotentIdeal k A c) := by
  let IU := dynamicUnipotentIdeal k A c
  let IP := dynamicParabolicIdeal k A c
  have : Algebra.FormallySmooth k (A ⧸ IP) := formallySmooth_dynamicParabolic c
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ fbar
  let gbar : WithConv (A →ₐ[k] R ⧸ J) := WithConv.toConv (fbar.comp (Ideal.Quotient.mkₐ k IU))
  have hgbar_kills : KillsIdeal k A IU gbar := fun x hx => by
    change fbar (Ideal.Quotient.mkₐ k IU x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hgbar_uni : gbar ∈ uniSubgroup k (R ⧸ J) c :=
    (killsIdeal_unipotent_iff (R ⧸ J) gbar).mp hgbar_kills
  have hIP_le : IP ≤ IU := dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A c
  let fbarP : (A ⧸ IP) →ₐ[k] R ⧸ J :=
    Ideal.Quotient.liftₐ IP gbar.ofConv (fun x hx => hgbar_kills x (hIP_le hx))
  let g₀P : (A ⧸ IP) →ₐ[k] R := Algebra.FormallySmooth.lift J ⟨2, hJ⟩ fbarP
  let g₀ : WithConv (A →ₐ[k] R) := WithConv.toConv (g₀P.comp (Ideal.Quotient.mkₐ k IP))
  have hg₀_proj : convPost k A (Ideal.Quotient.mkₐ k J) g₀ = gbar := by
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change Ideal.Quotient.mk J (g₀P (Ideal.Quotient.mk IP a)) = gbar.ofConv a
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2, hJ⟩ fbarP) (Ideal.Quotient.mk IP a)
  have hg₀_killsP : KillsIdeal k A IP g₀ := fun x hx => by
    change g₀P (Ideal.Quotient.mkₐ k IP x) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  obtain ⟨ψ₀, hψ₀⟩ := (killsIdeal_parabolic_iff R g₀).mp hg₀_killsP
  let l₀ : WithConv (A →ₐ[k] R) := convPost k A (evalZeroT k R) ψ₀
  have hl₀_levi : l₀ ∈ leviSubgroup k R c := by
    rw [← killsIdeal_levi_iff, dynamicLeviIdeal, killsIdeal_span_iff]
    rintro _ ⟨a, n, hn, rfl⟩
    have hlim_comm : orbitHom k R c l₀ = convPost k A (laurentConst k R) l₀ := by
      let φ := cocharBialgHom c
      have hcocharT_ofConv : ∀ (T : Type u) [CommRing T] [Algebra k T] (a : A),
          (cocharT k T c).ofConv a = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (φ a) := fun T _ _ a => by
        change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (cocharAlg k c a) = _
        rw [← cocharBialgHom_toAlgHom]; rfl
      let Rts := GmHopf (Polynomial R)
      let scaleR : Polynomial R →ₐ[R] Rts :=
        Polynomial.aeval (R := R) (AddMonoidAlgebra.single (1 : ℤ) (Polynomial.X : Polynomial R))
      let scale : Polynomial R →ₐ[k] Rts := scaleR.restrictScalars k
      have hscale_C : ∀ r : R, scale (Polynomial.C r) = AddMonoidAlgebra.single 0 (Polynomial.C r) := fun r => by
        change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
      have hscale_X : scale Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) Polynomial.X :=
        Polynomial.aeval_X _
      have hψ_equiv : orbitHom k (Polynomial R) c ψ₀ = convPost k A scale ψ₀ := by
        let emb : Rts →ₐ[k] GmHopf (GmHopf R) := AddMonoidAlgebra.mapAlgHom ℤ (polyT k R)
        have hemb_inj : Function.Injective emb := by
          intro p₁ p₂ h
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
          apply polyT_injective k R
          have hq := congrArg (fun f : GmHopf (GmHopf R) => f.coeff q) h
          change (AddMonoidAlgebra.mapAlgHom ℤ (polyT k R) p₁).coeff q =
            (AddMonoidAlgebra.mapAlgHom ℤ (polyT k R) p₂).coeff q at hq
          rwa [AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_mapAlgHom] at hq
        apply WithConv.ext; apply AlgHom.ext; intro x
        apply hemb_inj
        let T2 := GmHopf (GmHopf R)
        let π₁ : GmHopf R →ₐ[k] T2 := AddMonoidAlgebra.singleZeroAlgHom
        let π₂ : GmHopf R →ₐ[k] T2 := AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
        let π₁₂ : GmHopf R →ₐ[k] T2 :=
          AddMonoidAlgebra.liftNCAlgHom (π₁.comp AddMonoidAlgebra.singleZeroAlgHom)
            { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m)
                (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R))
              map_one' := by
                change AddMonoidAlgebra.single (0 : ℤ) (AddMonoidAlgebra.single (0 : ℤ) (1 : R)) = 1
                rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
              map_mul' := fun x₁ y₁ => by
                rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
                  one_mul] }
            (fun _ _ => Commute.all _ _)
        have hπ₁₂_single : ∀ (m : ℤ) (u : R),
            π₁₂ (AddMonoidAlgebra.single m u) = AddMonoidAlgebra.single m (AddMonoidAlgebra.single m u) := by
          intro m u
          simp only [π₁₂, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, π₁]
          change AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 u) *
              AddMonoidAlgebra.single m (AddMonoidAlgebra.single m (1 : R)) = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
            zero_add, mul_one]
        have hd₁₂ : convPost k A π₁₂ (cocharT k R c) =
            convPost k A π₂ (cocharT k R c) * convPost k A π₁ (cocharT k R c) := by
          apply WithConv.ext; rw [AlgHom.convMul_def]
          apply AlgHom.toLinearMap_injective; apply LinearMap.ext; intro y
          rw [AlgHom.toLinearMap_apply, convPost_ofConv_apply, hcocharT_ofConv]
          change π₁₂ (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (φ y)) =
            (Algebra.TensorProduct.lmul' k (S := T2)).toLinearMap
              (TensorProduct.map (convPost k A π₂ (cocharT k R c)).ofConv.toLinearMap
                (convPost k A π₁ (cocharT k R c)).ofConv.toLinearMap (Coalgebra.comul (R := k) y))
          have hp2 : (convPost k A π₂ (cocharT k R c)).ofConv.toLinearMap =
              (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R))).toLinearMap ∘ₗ
                φ.toAlgHom.toLinearMap := by
            apply LinearMap.ext; intro z
            exact (convPost_ofConv_apply k π₂ (cocharT k R c) z).trans (congrArg π₂ (hcocharT_ofConv _ z))
          have hp1 : (convPost k A π₁ (cocharT k R c)).ofConv.toLinearMap =
              (π₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R))).toLinearMap ∘ₗ
                φ.toAlgHom.toLinearMap := by
            apply LinearMap.ext; intro z
            exact (convPost_ofConv_apply k π₁ (cocharT k R c) z).trans (congrArg π₁ (hcocharT_ofConv _ z))
          rw [hp2, hp1, TensorProduct.map_comp, LinearMap.comp_apply, ← bialgHom_map_comul]
          have hlin : (π₁₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R))).toLinearMap =
              ((Algebra.TensorProduct.lmul' k (S := T2)).toLinearMap ∘ₗ
                TensorProduct.map (π₂.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R))).toLinearMap
                  (π₁.comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R))).toLinearMap) ∘ₗ
                Coalgebra.comul (R := k) (A := GmHopf k) := by
            apply AddMonoidAlgebra.lhom_ext'; intro m
            apply LinearMap.ext_ring
            simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
              AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
              Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
              Algebra.TensorProduct.lmul'_apply_tmul, AddMonoidAlgebra.mapAlgHom_single, map_one,
              hπ₁₂_single]
            dsimp only [π₁, π₂]
            rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
            change AddMonoidAlgebra.single m (AddMonoidAlgebra.single m (1 : R)) =
              AddMonoidAlgebra.single m (1 : GmHopf R) *
                AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single m (1 : R))
            rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
          exact LinearMap.congr_fun hlin (φ y)
        have hLHS_grp : convPost k A emb (orbitHom k (Polynomial R) c ψ₀) =
            convPost k A π₂ (cocharT k R c) *
              convPost k A π₁ (orbitHom k R c g₀) *
              (convPost k A π₂ (cocharT k R c))⁻¹ := by
          dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, map_mul, map_inv]
          have hchar : convPost k A emb (cocharT k (Polynomial R) c) =
              convPost k A π₂ (cocharT k R c) := by
            apply WithConv.ext; apply AlgHom.ext; intro y
            rw [convPost_ofConv_apply, convPost_ofConv_apply, hcocharT_ofConv, hcocharT_ofConv]
            change AddMonoidAlgebra.mapAlgHom ℤ (polyT k R)
                (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ y)) =
              AddMonoidAlgebra.mapAlgHom ℤ AddMonoidAlgebra.singleZeroAlgHom
                (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (φ y))
            rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp,
              ← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
            congr 2; apply AlgHom.ext; intro r; simp
          have hconst : convPost k A emb (convPost k A (laurentConst k (Polynomial R)) ψ₀) =
              convPost k A π₁ (orbitHom k R c g₀) := by
            rw [← hψ₀]
            apply WithConv.ext; apply AlgHom.ext; intro y
            rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
            exact AddMonoidAlgebra.mapAlgHom_single (polyT k R) 0 (ψ₀.ofConv y)
          rw [hchar, hconst]; rfl
        have hRHS_grp : convPost k A emb (convPost k A scale ψ₀) =
            convPost k A π₁₂ (orbitHom k R c g₀) := by
          rw [← hψ₀]
          have hcomp : emb.comp scale = π₁₂.comp (polyT k R) := by
            apply Polynomial.algHom_ext'
            · apply AlgHom.ext; intro r
              change emb (scale (Polynomial.C r)) = π₁₂ (polyT k R (Polynomial.C r))
              have h2 : polyT k R (Polynomial.C r) = AddMonoidAlgebra.single 0 r := by
                change Polynomial.aeval _ (Polynomial.C r) = _; rw [Polynomial.aeval_C]; rfl
              rw [hscale_C, h2, AddMonoidAlgebra.mapAlgHom_single, h2, hπ₁₂_single]
            · simp only [AlgHom.comp_apply, hscale_X]
              have hX : polyT k R Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (1 : R) := by
                change Polynomial.aeval _ Polynomial.X = _; rw [Polynomial.aeval_X]; rfl
              rw [hX, hπ₁₂_single, AddMonoidAlgebra.mapAlgHom_single, hX]
          apply WithConv.ext; apply AlgHom.ext; intro y
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          exact AlgHom.congr_fun hcomp (ψ₀.ofConv y)
        have hboth : convPost k A emb (orbitHom k (Polynomial R) c ψ₀) =
            convPost k A emb (convPost k A scale ψ₀) := by
          rw [hLHS_grp, hRHS_grp]
          dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hd₁₂]
          have hconst : convPost k A π₁ (convPost k A (laurentConst k R) g₀) =
              convPost k A π₁₂ (convPost k A (laurentConst k R) g₀) := by
            apply WithConv.ext; apply AlgHom.ext; intro y
            rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
            exact (hπ₁₂_single 0 _).symm
          rw [hconst]; group
        have hb := AlgHom.congr_fun (congrArg WithConv.ofConv hboth) x
        rwa [convPost_ofConv_apply, convPost_ofConv_apply] at hb
      let ev0_s : Rts →ₐ[k] GmHopf R := AddMonoidAlgebra.mapAlgHom ℤ (evalZeroT k R)
      have h0 := congrArg (convPost k A ev0_s) hψ_equiv
      have hL0 : convPost k A ev0_s (orbitHom k (Polynomial R) c ψ₀) = orbitHom k R c l₀ := by
        dsimp only [orbitHom, MonoidHom.coe_mk, OneHom.coe_mk, l₀]
        rw [map_mul, map_mul, map_inv]
        have hchar : convPost k A ev0_s (cocharT k (Polynomial R) c) = cocharT k R c := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, hcocharT_ofConv, hcocharT_ofConv]
          change AddMonoidAlgebra.mapAlgHom ℤ (evalZeroT k R)
              (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k (Polynomial R)) (φ x)) =
            AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k R) (φ x)
          rw [← AlgHom.comp_apply, addMonoidAlgebra_mapAlgHom_comp]
          congr 2; apply AlgHom.ext; intro r; simp
        have hconst : convPost k A ev0_s (convPost k A (laurentConst k (Polynomial R)) ψ₀) =
            convPost k A (laurentConst k R) (convPost k A (evalZeroT k R) ψ₀) := by
          apply WithConv.ext; apply AlgHom.ext; intro x
          rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
          exact AddMonoidAlgebra.mapAlgHom_single (evalZeroT k R) 0 (ψ₀.ofConv x)
        rw [hchar, hconst]
      have hR0 : convPost k A ev0_s (convPost k A scale ψ₀) = convPost k A (laurentConst k R) l₀ := by
        have hcomp : ev0_s.comp scale = (laurentConst k R).comp (evalZeroT k R) := by
          apply Polynomial.algHom_ext'
          · apply AlgHom.ext; intro r
            change ev0_s (scale (Polynomial.C r)) = laurentConst k R (evalZeroT k R (Polynomial.C r))
            have h0r : evalZeroT k R (Polynomial.C r) = r := Polynomial.aeval_C _ r
            rw [hscale_C, AddMonoidAlgebra.mapAlgHom_single, h0r]; rfl
          · simp only [AlgHom.comp_apply, hscale_X]
            change AddMonoidAlgebra.mapAlgHom ℤ (evalZeroT k R) (AddMonoidAlgebra.single (1 : ℤ) Polynomial.X) =
              laurentConst k R (evalZeroT k R Polynomial.X)
            rw [AddMonoidAlgebra.mapAlgHom_single]
            have hX : evalZeroT k R Polynomial.X = (0 : R) := Polynomial.aeval_X _
            rw [hX, AddMonoidAlgebra.single_zero, map_zero]
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        exact AlgHom.congr_fun hcomp (ψ₀.ofConv x)
      rw [hL0, hR0] at h0
      exact h0
    have hl_kills := (killsIdeal_levi_iff R l₀).mpr hlim_comm
    exact hl_kills _ (Ideal.subset_span ⟨a, n, hn, rfl⟩)
  -- Now twist `g := l₀⁻¹ * g₀ ∈ U_G(c)(R)`!
  let g : WithConv (A →ₐ[k] R) := l₀⁻¹ * g₀
  have hg_uni : g ∈ uniSubgroup k R c := by
    let ψ : WithConv (A →ₐ[k] Polynomial R) := convPost k A (Polynomial.CAlgHom (R := k) (A := R)) l₀⁻¹ * ψ₀
    refine ⟨ψ, ?_, ?_⟩
    · change convPost k A (evalZeroT k R) ψ = 1
      dsimp only [ψ]
      rw [map_mul]
      have hC0 : convPost k A (evalZeroT k R) (convPost k A (Polynomial.CAlgHom (R := k) (A := R)) l₀⁻¹) = l₀⁻¹ := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        exact Polynomial.aeval_C _ _
      rw [hC0]
      exact inv_mul_cancel l₀
    · dsimp only [ψ, g]
      rw [map_mul, map_mul, hψ₀]
      congr 1
      rw [map_inv, map_inv, map_inv]
      congr 1
      rw [hl₀_levi]
      apply WithConv.ext; apply AlgHom.ext; intro a
      simp only [convPost_ofConv_apply]
      change Polynomial.aeval _ (Polynomial.C _) = _; rw [Polynomial.aeval_C]; rfl
  -- Check `g` lifts `gbar` (because `l₀` lifts `1` mod `J`!)!
  have hl₀_proj : convPost k A (Ideal.Quotient.mkₐ k J) l₀ = 1 := by
    have hcoeff0 : ∀ a : A, l₀.ofConv a = g₀.ofConv (dynCoeff k c 0 a) := fun a => by
      have h1 := congrArg (fun f : WithConv (A →ₐ[k] GmHopf R) => (f.ofConv a).coeff 0) hψ₀
      rw [orbitHom_coeff, convPost_ofConv_apply, polyT_coeff_zero] at h1
      rw [convPost_ofConv_apply]
      exact h1
    apply WithConv.ext; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change Ideal.Quotient.mk J (l₀.ofConv a) = algebraMap k (R ⧸ J) (Coalgebra.counit (R := k) a)
    rw [hcoeff0 a]
    have hg0a := AlgHom.congr_fun (congrArg WithConv.ofConv hg₀_proj) (dynCoeff k c 0 a)
    rw [convPost_ofConv_apply] at hg0a
    change Ideal.Quotient.mk J (g₀.ofConv (dynCoeff k c 0 a)) = gbar.ofConv (dynCoeff k c 0 a) at hg0a
    rw [hg0a]
    exact ((mem_uniSubgroup_iff k (R ⧸ J) c gbar).mp hgbar_uni).2 a
  have hg_kills : KillsIdeal k A IU g := (killsIdeal_unipotent_iff R g).mpr hg_uni
  refine ⟨Ideal.Quotient.liftₐ IU g.ofConv hg_kills, ?_⟩
  apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro a
  change Ideal.Quotient.mkₐ k J (g.ofConv a) = gbar.ofConv a
  have hproj_g : convPost k A (Ideal.Quotient.mkₐ k J) g = gbar := by
    dsimp only [g]
    rw [map_mul, map_inv, hl₀_proj, inv_one, one_mul, hg₀_proj]
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) g a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv hproj_g) a)

/-- **Reducedness of `P_G(c)`** for any reduced finite-type Hopf algebra `A` over `k = k̄`. -/
theorem isReduced_dynamicParabolic [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    _root_.IsReduced (A ⧸ dynamicParabolicIdeal k A c) := by
  have : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  have : Algebra.FormallySmooth k (A ⧸ dynamicParabolicIdeal k A c) :=
    formallySmooth_dynamicParabolic c
  exact isReduced_of_formallySmooth (k := k)

/-- **Reducedness of `U_G(c)`** for any reduced finite-type Hopf algebra `A` over `k = k̄`. -/
theorem isReduced_dynamicUnipotent [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    _root_.IsReduced (A ⧸ dynamicUnipotentIdeal k A c) := by
  have : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  have : Algebra.FormallySmooth k (A ⧸ dynamicUnipotentIdeal k A c) :=
    formallySmooth_dynamicUnipotent c
  exact isReduced_of_formallySmooth (k := k)


end DynamicSubgroupsSmooth

end SquareZeroLifting

end GroupScheme

end AlgebraicGeometry
