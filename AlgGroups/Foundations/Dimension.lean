import AlgGroups.Foundations.IdentityComponent
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Topology.Constructible

/-!
# Dimension theory, Chevalley's theorem, generation by irreducibles, and fiber dimension

This file combines Krull dimension theory (`algDim`), Chevalley's constructibility and Closed Image
Theorem, generation by irreducible varieties (Borel Prop. 2.2), generic freeness, the Fiber
Dimension Theorem, and the group homomorphism dimension formula.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section DimensionModule
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped MonoidalCategory MonObj TensorProduct
/-! ### 1. Krull dimension of finitely generated `k`-algebras -/

section KrullDimension

/-- If `S` is integral over `R`, then `ringKrullDim S ≤ ringKrullDim R` (by incomparability). -/
theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under hPQ
  exact Order.krullDim_le_of_strictMono _ hstrict

/-- If `S` is integral over `R` and `algebraMap R S` is injective (`FaithfulSMul R S`), then
`ringKrullDim S = ringKrullDim R` (by Going-Up and Incomparability). -/
theorem ringKrullDim_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton S :=
      subsingleton_of_zero_eq_one (by rw [← map_zero (algebraMap R S), ← map_one (algebraMap R S),
        Subsingleton.elim (0 : R) 1])
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · have : Nontrivial S :=
      nontrivial_of_ne (algebraMap R S 0) (algebraMap R S 1)
        (fun h => zero_ne_one (FaithfulSMul.algebraMap_injective R S h))
    apply le_antisymm ringKrullDim_le_of_isIntegral
    rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have : (l.head.asIdeal).IsPrime := l.head.isPrime
    obtain ⟨⟨P, hP, hlo⟩⟩ := Ideal.nonempty_primesOver (R := R) (S := S) l.head.asIdeal
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hlen]
    exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : ℕ∞)) L

/-- Ring-homomorphism form of `ringKrullDim_eq_of_isIntegral`. -/
theorem ringKrullDim_eq_of_ringHom_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  exact ringKrullDim_eq_of_isIntegral (R := R) (S := S)

/-- Ring-homomorphism form of `ringKrullDim_le_of_isIntegral`. -/
theorem ringKrullDim_le_of_ringHom_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hint : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hint⟩
  exact ringKrullDim_le_of_isIntegral (R := R) (S := S)

/-- Every nontrivial finitely generated `k`-algebra over a field `k` has finite natural-number
Krull dimension (via Noether normalization). -/
theorem exists_nat_ringKrullDim_of_finiteType {k A : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ s : ℕ, ringKrullDim A = (s : WithBot ℕ∞) := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  refine ⟨s, ?_⟩
  rw [ringKrullDim_eq_of_ringHom_isIntegral g.toRingHom hinj hint]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- The natural-number Krull dimension of a commutative ring `A` (exact for every nontrivial
finitely generated algebra over a field). -/
noncomputable def algDim (A : Type*) [CommRing A] : ℕ :=
  ENat.toNat (WithBot.unbotD 0 (ringKrullDim A))

/-- For a nontrivial finitely generated `k`-algebra `A`, `ringKrullDim A = algDim A`. -/
theorem ringKrullDim_eq_algDim {k A : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = (algDim A : WithBot ℕ∞) := by
  obtain ⟨s, hs⟩ := exists_nat_ringKrullDim_of_finiteType (k := k) (A := A)
  have hdim : algDim A = s := by
    simp [algDim, hs]
  rw [hdim, hs]

/-- For a nontrivial finitely generated `k`-algebra `A`, `algDim A = s ↔ ringKrullDim A = s`. -/
lemma algDim_eq_iff {k A : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] (s : ℕ) :
    algDim A = s ↔ ringKrullDim A = (s : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_algDim (k := k) (A := A)]
  exact_mod_cast Iff.rfl

lemma algDim_le_iff {k A B : Type*} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] :
    algDim A ≤ algDim B ↔ ringKrullDim A ≤ ringKrullDim B := by
  rw [ringKrullDim_eq_algDim (k := k) (A := A), ringKrullDim_eq_algDim (k := k) (A := B)]
  exact_mod_cast Iff.rfl

lemma algDim_lt_iff {k A B : Type*} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] :
    algDim A < algDim B ↔ ringKrullDim A < ringKrullDim B := by
  rw [ringKrullDim_eq_algDim (k := k) (A := A), ringKrullDim_eq_algDim (k := k) (A := B)]
  exact_mod_cast Iff.rfl

lemma algDim_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    algDim A = algDim B := by
  simp [algDim, ringKrullDim_eq_of_ringEquiv e]

lemma algDim_mvPolynomial (k : Type*) [Field k] (n : ℕ) :
    algDim (MvPolynomial (Fin n) k) = n := by
  rw [algDim_eq_iff (k := k)]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

lemma algDim_quotient_le {k A : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) (hI : I ≠ ⊤) :
    algDim (A ⧸ I) ≤ algDim A := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  rw [algDim_le_iff (k := k)]
  exact ringKrullDim_quotient_le I

/-- Modulo the radical of an ideal `I`, the Krull dimension is unchanged. -/
lemma ringKrullDim_quotient_radical {A : Type*} [CommRing A] (I : Ideal A) :
    ringKrullDim (A ⧸ I.radical) = ringKrullDim (A ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  have heq : PrimeSpectrum.zeroLocus (I.radical : Set A) = PrimeSpectrum.zeroLocus (I : Set A) := by
    ext p
    exact ⟨le_trans Ideal.le_radical, fun h => p.isPrime.radical_le_iff.mpr h⟩
  rw [heq]

lemma algDim_quotient_radical {A : Type*} [CommRing A] (I : Ideal A) :
    algDim (A ⧸ I.radical) = algDim (A ⧸ I) := by
  simp [algDim, ringKrullDim_quotient_radical]

/-- In a finitely generated integral domain `A` over `k`, quotienting by any proper nonzero ideal
strictly drops the Krull dimension. -/
theorem algDim_quotient_lt_of_ne_bot {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {I : Ideal A} (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    algDim (A ⧸ I) < algDim A := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hmem : x ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hx0
  have h1 : ringKrullDim (A ⧸ I) ≤ ringKrullDim (A ⧸ Ideal.span {x}) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient]
    refine Order.krullDim_le_of_strictMono
      (fun p => ⟨p.1, le_trans ((Ideal.span_singleton_le_iff_mem I).mpr hxI) p.2⟩) ?_
    intro p q hpq; exact hpq
  have h2 : ringKrullDim (A ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim A :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor hmem
  have h3 : ringKrullDim (A ⧸ I) + 1 ≤ ringKrullDim A := le_trans (add_le_add h1 le_rfl) h2
  rw [ringKrullDim_eq_algDim (k := k) (A := A ⧸ I),
    ringKrullDim_eq_algDim (k := k) (A := A)] at h3
  have h3' : ((algDim (A ⧸ I) + 1 : ℕ) : WithBot ℕ∞) ≤ (algDim A : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using h3
  have h4 : algDim (A ⧸ I) + 1 ≤ algDim A := by exact_mod_cast h3'
  omega

/-- If `A` is a finitely generated integral domain over `k`, `I ≠ ⊤`, and `algDim (A ⧸ I) = algDim A`,
then `I = ⊥`. -/
theorem eq_bot_of_algDim_quotient_eq {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {I : Ideal A} (htop : I ≠ ⊤)
    (heq : algDim (A ⧸ I) = algDim A) : I = ⊥ := by
  by_contra hne
  exact (ne_of_lt (algDim_quotient_lt_of_ne_bot (k := k) hne htop)) heq

/-- The tensor product of two finitely generated `k`-algebras is finitely generated over `k`. -/
lemma algebraFiniteType_tensorProduct {k A B : Type*} [CommRing k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] :
    Algebra.FiniteType k (A ⊗[k] B) := by
  classical
  obtain ⟨SA, hSA⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨SB, hSB⟩ := Algebra.FiniteType.out (R := k) (A := B)
  refine ⟨⟨SA.image (fun a => a ⊗ₜ[k] (1 : B)) ∪ SB.image (fun b => (1 : A) ⊗ₜ[k] b), ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  set T : Subalgebra k (A ⊗[k] B) := Algebra.adjoin k
    (↑(SA.image (fun a => a ⊗ₜ[k] (1 : B)) ∪ SB.image (fun b => (1 : A) ⊗ₜ[k] b)))
  have hA : ∀ a : A, a ⊗ₜ[k] (1 : B) ∈ T := by
    intro a
    have ha : a ∈ Algebra.adjoin k (SA : Set A) := by rw [hSA]; trivial
    have hsub : Algebra.adjoin k (SA : Set A) ≤
        T.comap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) := by
      rw [Algebra.adjoin_le_iff]
      intro s hs
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hs)))
    exact hsub ha
  have hB : ∀ b : B, (1 : A) ⊗ₜ[k] b ∈ T := by
    intro b
    have hb : b ∈ Algebra.adjoin k (SB : Set B) := by rw [hSB]; trivial
    have hsub : Algebra.adjoin k (SB : Set B) ≤
        T.comap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) := by
      rw [Algebra.adjoin_le_iff]
      intro s hs
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hs)))
    exact hsub hb
  have hmem : ∀ z : A ⊗[k] B, z ∈ T := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hprod : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by simp
      rw [hprod]
      exact T.mul_mem (hA a) (hB b)
    | add x y hx hy => exact T.add_mem hx hy
  exact hmem z

/-- Tensor product of two integral algebra homomorphisms over a field is integral and injective. -/
private lemma tensorProduct_map_injective_and_isIntegral {k R₁ R₂ A₁ A₂ : Type*} [Field k]
    [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂]
    [Algebra k R₁] [Algebra k R₂] [Algebra k A₁] [Algebra k A₂]
    (g₁ : R₁ →ₐ[k] A₁) (g₂ : R₂ →ₐ[k] A₂)
    (hinj₁ : Function.Injective g₁) (hinj₂ : Function.Injective g₂)
    (hint₁ : g₁.IsIntegral) (hint₂ : g₂.IsIntegral) :
    Function.Injective (Algebra.TensorProduct.map g₁ g₂) ∧
      (Algebra.TensorProduct.map g₁ g₂).IsIntegral := by
  have hinj : Function.Injective (Algebra.TensorProduct.map g₁ g₂) := by
    have hcomp : (Algebra.TensorProduct.map g₁ g₂).toLinearMap =
        g₁.toLinearMap.rTensor A₂ ∘ₗ g₂.toLinearMap.lTensor R₁ := by
      apply TensorProduct.ext'; intro a b; rfl
    change Function.Injective (Algebra.TensorProduct.map g₁ g₂).toLinearMap
    rw [hcomp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ hinj₁).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ hinj₂)
  refine ⟨hinj, ?_⟩
  let _ : Algebra (R₁ ⊗[k] R₂) (A₁ ⊗[k] A₂) := (Algebra.TensorProduct.map g₁ g₂).toRingHom.toAlgebra
  change ∀ z : A₁ ⊗[k] A₂, _root_.IsIntegral (R₁ ⊗[k] R₂) z
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    have ha₁ : _root_.IsIntegral (R₁ ⊗[k] R₂) (a₁ ⊗ₜ[k] (1 : A₂)) := by
      obtain ⟨p, hmon, hp⟩ := hint₁ a₁
      refine ⟨p.map (Algebra.TensorProduct.includeLeft : R₁ →ₐ[k] R₁ ⊗[k] R₂).toRingHom,
        hmon.map _, ?_⟩
      have hcomm : (Algebra.TensorProduct.map g₁ g₂).toRingHom.comp
            (Algebra.TensorProduct.includeLeft : R₁ →ₐ[k] R₁ ⊗[k] R₂).toRingHom =
          (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂).toRingHom.comp g₁.toRingHom := by
        ext r; simp
      change Polynomial.eval₂ (Algebra.TensorProduct.map g₁ g₂).toRingHom
          ((Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂) a₁)
          (p.map (Algebra.TensorProduct.includeLeft : R₁ →ₐ[k] R₁ ⊗[k] R₂).toRingHom) = 0
      have hhom := Polynomial.hom_eval₂ p g₁.toRingHom
        (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂).toRingHom a₁
      rw [Polynomial.eval₂_map, hcomm]
      exact hhom.symm.trans (by rw [hp, map_zero])
    have ha₂ : _root_.IsIntegral (R₁ ⊗[k] R₂) ((1 : A₁) ⊗ₜ[k] a₂) := by
      obtain ⟨p, hmon, hp⟩ := hint₂ a₂
      refine ⟨p.map (Algebra.TensorProduct.includeRight : R₂ →ₐ[k] R₁ ⊗[k] R₂).toRingHom,
        hmon.map _, ?_⟩
      have hcomm : (Algebra.TensorProduct.map g₁ g₂).toRingHom.comp
            (Algebra.TensorProduct.includeRight : R₂ →ₐ[k] R₁ ⊗[k] R₂).toRingHom =
          (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂).toRingHom.comp g₂.toRingHom := by
        ext r; simp
      change Polynomial.eval₂ (Algebra.TensorProduct.map g₁ g₂).toRingHom
          ((Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂) a₂)
          (p.map (Algebra.TensorProduct.includeRight : R₂ →ₐ[k] R₁ ⊗[k] R₂).toRingHom) = 0
      have hhom := Polynomial.hom_eval₂ p g₂.toRingHom
        (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂).toRingHom a₂
      rw [Polynomial.eval₂_map, hcomm]
      exact hhom.symm.trans (by rw [hp, map_zero])
    have hprod : a₁ ⊗ₜ[k] a₂ = (a₁ ⊗ₜ[k] (1 : A₂)) * ((1 : A₁) ⊗ₜ[k] a₂) := by simp
    rw [hprod]
    exact ha₁.mul ha₂
  | add x y hx hy => exact hx.add hy

/-- **Dimension of tensor products**: for nontrivial finitely generated `k`-algebras `A` and `B`,
`algDim (A ⊗[k] B) = algDim A + algDim B`. -/
theorem algDim_tensorProduct {k A B : Type*} [Field k]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] :
    algDim (A ⊗[k] B) = algDim A + algDim B := by
  have : Nontrivial (A ⊗[k] B) := nontrivial_tensorProduct_of_field (k := k) (A := A) (B := B)
  have : Algebra.FiniteType k (A ⊗[k] B) := algebraFiniteType_tensorProduct (k := k) (A := A) (B := B)
  obtain ⟨r, gA, hinjA, hintA⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨s, gB, hinjB, hintB⟩ := exists_integral_inj_algHom_of_fg k B
  have hdimA : algDim A = r := by
    rw [algDim_eq_iff (k := k), ringKrullDim_eq_of_ringHom_isIntegral gA.toRingHom hinjA hintA,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have hdimB : algDim B = s := by
    rw [algDim_eq_iff (k := k), ringKrullDim_eq_of_ringHom_isIntegral gB.toRingHom hinjB hintB,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  obtain ⟨hinjAB, hintAB⟩ :=
    tensorProduct_map_injective_and_isIntegral gA gB hinjA hinjB hintA hintB
  rw [hdimA, hdimB, algDim_eq_iff (k := k),
    ringKrullDim_eq_of_ringHom_isIntegral (Algebra.TensorProduct.map gA gB).toRingHom hinjAB hintAB]
  let e : (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) ≃ₐ[k]
      MvPolynomial (Fin r ⊕ Fin s) k :=
    AlgEquiv.ofAlgHom
      (Algebra.TensorProduct.lift
        (MvPolynomial.rename Sum.inl) (MvPolynomial.rename Sum.inr) (fun _ _ => Commute.all _ _))
      (MvPolynomial.aeval (Sum.elim
        (fun i => MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin s) k))
        (fun j => (1 : MvPolynomial (Fin r) k) ⊗ₜ[k] MvPolynomial.X j)))
      (by
        apply MvPolynomial.algHom_ext
        rintro (i | j) <;> simp)
      (by
        apply Algebra.TensorProduct.ext <;> apply MvPolynomial.algHom_ext <;> intro i <;> simp)
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- Localization of an integral domain away from a nonzero element is nontrivial. -/
lemma nontrivial_localization_away {A : Type*} [CommRing A] [IsDomain A] {f : A} (hf : f ≠ 0) :
    Nontrivial (Localization.Away f) := by
  refine nontrivial_of_ne (1 : Localization.Away f) 0 fun h10 => ?_
  have h10' : algebraMap A (Localization.Away f) 1 = algebraMap A (Localization.Away f) 0 := by
    simpa using h10
  obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f)
    (Localization.Away f)).mp h10'
  simp only [mul_one, mul_zero] at hn
  exact hf (eq_zero_of_pow_eq_zero hn)

/-- In a polynomial ring `k[X_0,...,X_{d-1}]` over an algebraically closed field `k`, localizing
away from any nonzero polynomial `f` preserves Krull dimension `d`. -/
lemma ringKrullDim_localization_away_mvPolynomial {k : Type u} [Field k] [IsAlgClosed k]
    (d : ℕ) {f : MvPolynomial (Fin d) k} (hf : f ≠ 0) :
    ringKrullDim (Localization.Away f) = (d : WithBot ℕ∞) := by
  have : Nontrivial (Localization.Away f) := nontrivial_localization_away hf
  have hle : ringKrullDim (Localization.Away f) ≤ (d : WithBot ℕ∞) := by
    have hmono : StrictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin d) k)
        (Localization.Away f))) := by
      intro P Q hPQ
      have hinj : Function.Injective (Ideal.comap (algebraMap (MvPolynomial (Fin d) k)
          (Localization.Away f))) := by
        intro I J h
        rw [← IsLocalization.map_under (Submonoid.powers f) (Localization.Away f) I,
          ← IsLocalization.map_under (Submonoid.powers f) (Localization.Away f) J]
        exact congrArg (Ideal.map _) h
      exact lt_of_le_of_ne (Ideal.comap_mono hPQ.le)
        (fun h => hPQ.ne (PrimeSpectrum.ext (hinj (congrArg PrimeSpectrum.asIdeal h))))
    calc ringKrullDim (Localization.Away f)
        ≤ ringKrullDim (MvPolynomial (Fin d) k) := Order.krullDim_le_of_strictMono _ hmono
      _ = (d : WithBot ℕ∞) := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
            ringKrullDim_eq_zero_of_field]; simp
  apply le_antisymm hle
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := MvPolynomial (Fin d) k) hf
  let c : Fin d → k := fun i => φ (MvPolynomial.X i)
  have hφ_eq : φ = MvPolynomial.aeval c := by
    apply MvPolynomial.algHom_ext; intro i; simp [c]
  let ev (i : Fin (d + 1)) : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial {j : Fin d // i.1 ≤ j.1} k :=
    MvPolynomial.aeval fun j =>
      if h : i.1 ≤ j.1 then MvPolynomial.X ⟨j, h⟩ else MvPolynomial.C (c j)
  let P (i : Fin (d + 1)) : Ideal (MvPolynomial (Fin d) k) := RingHom.ker (ev i).toRingHom
  have hPprime : ∀ i, (P i).IsPrime := fun i => RingHom.ker_isPrime (ev i).toRingHom
  have hf_not_Pd : f ∉ P ⟨d, Nat.lt_succ_self d⟩ := by
    intro hfd
    have hcomp : (MvPolynomial.aeval (fun j : {j : Fin d // d ≤ j.1} => c j.1)).comp
        (ev ⟨d, Nat.lt_succ_self d⟩) = φ := by
      rw [hφ_eq]
      apply MvPolynomial.algHom_ext; intro j
      have hlt : ¬ d ≤ j.1 := not_le.mpr j.2
      simp [ev, hlt]
    have h0 : φ f = 0 := by
      rw [← hcomp, AlgHom.comp_apply, show ev ⟨d, Nat.lt_succ_self d⟩ f = 0 from hfd, map_zero]
    exact hφ h0
  have hPmono : StrictMono P := by
    intro i₁ i₂ hlt
    have hle : P i₁ ≤ P i₂ := by
      intro p hp
      let proj : MvPolynomial {j : Fin d // i₁.1 ≤ j.1} k →ₐ[k]
          MvPolynomial {j : Fin d // i₂.1 ≤ j.1} k :=
        MvPolynomial.aeval fun j =>
          if h : i₂.1 ≤ j.1.1 then MvPolynomial.X ⟨j.1, h⟩ else MvPolynomial.C (c j.1)
      have hcomp : proj.comp (ev i₁) = ev i₂ := by
        apply MvPolynomial.algHom_ext; intro j
        by_cases h₂ : i₂.1 ≤ j.1
        · have h₁ : i₁.1 ≤ j.1 := le_trans hlt.le h₂
          simp [proj, ev, h₁, h₂]
        · by_cases h₁ : i₁.1 ≤ j.1
          · simp [proj, ev, h₁, h₂]
          · simp [proj, ev, h₁, h₂]
      change ev i₂ p = 0
      rw [← hcomp, AlgHom.comp_apply, show ev i₁ p = 0 from hp, map_zero]
    refine lt_of_le_of_ne hle fun heq => ?_
    let j₀ : Fin d := ⟨i₁.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.2)⟩
    let q : MvPolynomial (Fin d) k := MvPolynomial.X j₀ - MvPolynomial.C (c j₀)
    have hq2 : q ∈ P i₂ := by
      change ev i₂ (MvPolynomial.X j₀ - MvPolynomial.C (c j₀)) = 0
      have hnot : ¬ i₂.1 ≤ j₀.1 := not_le.mpr hlt
      simp [ev, hnot]
    have hq1 : q ∉ P i₁ := by
      intro h1
      change ev i₁ (MvPolynomial.X j₀ - MvPolynomial.C (c j₀)) = 0 at h1
      have hge : i₁.1 ≤ j₀.1 := le_refl _
      have hev := congrArg (MvPolynomial.eval (fun _ : {j : Fin d // i₁.1 ≤ j.1} => c j₀ + 1)) h1
      simp only [ev, map_sub, MvPolynomial.aeval_X, hge, ↓reduceDIte, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero,
        add_sub_cancel_left] at hev
      exact one_ne_zero hev
    exact hq1 (heq ▸ hq2)
  have hdisj : ∀ i, Disjoint (Submonoid.powers f : Set (MvPolynomial (Fin d) k)) (P i : Set _) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hmem
    have hmemd : f ^ m ∈ P ⟨d, Nat.lt_succ_self d⟩ := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with h | h
      · have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext h
        rwa [← hi]
      · exact (hPmono h).le hmem
    exact hf_not_Pd ((hPprime ⟨d, Nat.lt_succ_self d⟩).mem_of_pow_mem m hmemd)
  let Q (i : Fin (d + 1)) : PrimeSpectrum (Localization.Away f) :=
    ⟨Ideal.map (algebraMap _ (Localization.Away f)) (P i),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f)
        (P i) (hPprime i) (hdisj i)⟩
  have hQstrict : StrictMono Q := by
    intro i₁ i₂ hlt
    have hcomap : ∀ i, (Q i).asIdeal.under (MvPolynomial (Fin d) k) = P i :=
      fun i => IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f)
        (Localization.Away f) (hPprime i) (hdisj i)
    refine lt_of_le_of_ne (Ideal.map_mono (hPmono hlt).le) fun hEq => ?_
    have hPeq : P i₁ = P i₂ := by
      rw [← hcomap i₁, ← hcomap i₂, congrArg PrimeSpectrum.asIdeal hEq]
    exact (hPmono hlt).ne hPeq
  let L : LTSeries (PrimeSpectrum (Localization.Away f)) :=
    { length := d
      toFun := Q
      step := fun i => hQstrict Fin.castSucc_lt_succ }
  rw [ringKrullDim, Order.krullDim_eq_iSup_length]
  exact WithBot.coe_le_coe.mpr
    (le_iSup (fun s : LTSeries (PrimeSpectrum (Localization.Away f)) => (s.length : ℕ∞)) L)

/-- Over an algebraically closed field `k`, localizing a finitely generated integral domain `A`
away from any nonzero element `f ≠ 0` preserves Krull dimension. -/
theorem algDim_localization_away {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {f : A} (hf : f ≠ 0) :
    algDim (Localization.Away f) = algDim A := by
  have hftLoc : Algebra.FiniteType A (Localization.Away f) := by
    refine ⟨⟨{IsLocalization.Away.invSelf f}, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) z
    obtain ⟨n, hn⟩ := s.2
    have hsplit : z = algebraMap A (Localization.Away f) a * (IsLocalization.Away.invSelf f) ^ n := by
      rw [← hzs]
      symm
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      change algebraMap A (Localization.Away f) a * (IsLocalization.Away.invSelf f) ^ n *
          algebraMap A (Localization.Away f) s.1 = algebraMap A (Localization.Away f) a
      rw [← hn, mul_assoc, map_pow, ← mul_pow]
      have hinv : IsLocalization.Away.invSelf f * algebraMap A (Localization.Away f) f = 1 := by
        rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f
      rw [hinv, one_pow, mul_one]
    rw [hsplit]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) n)
  have : Algebra.FiniteType k (Localization.Away f) :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := Localization.Away f) inferInstance hftLoc
  have : Nontrivial (Localization.Away f) := nontrivial_localization_away hf
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  have hdimA : algDim A = d := by
    rw [algDim_eq_iff (k := k), ringKrullDim_eq_of_ringHom_isIntegral g.toRingHom hinj hint,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have hle : algDim (Localization.Away f) ≤ algDim A := by
    rw [algDim_le_iff (k := k)]
    have hmono : StrictMono (PrimeSpectrum.comap (algebraMap A (Localization.Away f))) := by
      intro P Q hPQ
      have hinjC : Function.Injective (Ideal.comap (algebraMap A (Localization.Away f))) := by
        intro I J h
        rw [← IsLocalization.map_under (Submonoid.powers f) (Localization.Away f) I,
          ← IsLocalization.map_under (Submonoid.powers f) (Localization.Away f) J]
        exact congrArg (Ideal.map _) h
      exact lt_of_le_of_ne (Ideal.comap_mono hPQ.le)
        (fun h => hPQ.ne (PrimeSpectrum.ext (hinjC (congrArg PrimeSpectrum.asIdeal h))))
    exact Order.krullDim_le_of_strictMono _ hmono
  apply le_antisymm hle
  have hunder : Ideal.comap g.toRingHom (Ideal.span ({f} : Set A)) ≠ ⊥ := by
    let _ : Algebra R A := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral R A := ⟨hint⟩
    exact Ideal.IsIntegral.under_ne_bot R (Ideal.span_singleton_eq_bot.not.mpr hf)
  obtain ⟨r₀, hr₀mem, hr₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hunder
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr₀mem
  have hgr₀_ne : g r₀ ≠ 0 := fun h0 => hr₀ne (hinj (h0.trans (map_zero g).symm))
  have : Nontrivial (Localization.Away (g r₀)) := nontrivial_localization_away hgr₀_ne
  have hf_unit : IsUnit (algebraMap A (Localization.Away (g r₀)) f) := by
    have hu : IsUnit (algebraMap A (Localization.Away (g r₀)) (g r₀)) :=
      IsLocalization.Away.algebraMap_isUnit (g r₀)
    have hmul : algebraMap A (Localization.Away (g r₀)) (g r₀) =
        algebraMap A (Localization.Away (g r₀)) f * algebraMap A (Localization.Away (g r₀)) c := by
      rw [← map_mul]; exact congrArg (algebraMap A _) hc
    rw [hmul] at hu
    exact isUnit_of_mul_isUnit_left hu
  let j : Localization.Away f →+* Localization.Away (g r₀) :=
    IsLocalization.Away.lift f (g := algebraMap A (Localization.Away (g r₀))) hf_unit
  have hj_eq : ∀ a : A, j (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away (g r₀)) a :=
    fun a => IsLocalization.Away.lift_eq f (g := algebraMap A (Localization.Away (g r₀))) hf_unit a
  have hj_inj : ∀ P Q : PrimeSpectrum (Localization.Away (g r₀)),
      Ideal.comap j P.asIdeal = Ideal.comap j Q.asIdeal → P = Q := by
    intro P Q hEq
    have hA : P.asIdeal.under A = Q.asIdeal.under A := by
      ext a
      change algebraMap A (Localization.Away (g r₀)) a ∈ P.asIdeal ↔
        algebraMap A (Localization.Away (g r₀)) a ∈ Q.asIdeal
      rw [← hj_eq a]
      exact SetLike.ext_iff.mp hEq (algebraMap A (Localization.Away f) a)
    apply PrimeSpectrum.ext
    have hP := IsLocalization.map_under (Submonoid.powers (g r₀)) (Localization.Away (g r₀)) P.asIdeal
    have hQ := IsLocalization.map_under (Submonoid.powers (g r₀)) (Localization.Away (g r₀)) Q.asIdeal
    rw [← hP, ← hQ, hA]
  have hle_loc : ringKrullDim (Localization.Away (g r₀)) ≤ ringKrullDim (Localization.Away f) := by
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap j) fun P Q hPQ => ?_
    exact lt_of_le_of_ne (Ideal.comap_mono hPQ.le) fun h =>
      hPQ.ne (hj_inj P Q (congrArg PrimeSpectrum.asIdeal h))
  let φ : Localization.Away r₀ →+* Localization.Away (g r₀) :=
    IsLocalization.Away.lift r₀ (g := (algebraMap A (Localization.Away (g r₀))).comp g.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (g r₀))
  have hφ_eq : ∀ z : R, φ (algebraMap R (Localization.Away r₀) z) =
      algebraMap A (Localization.Away (g r₀)) (g z) :=
    fun z => IsLocalization.Away.lift_eq r₀
      (g := (algebraMap A (Localization.Away (g r₀))).comp g.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (g r₀)) z
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨a₁, s₁, hx⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers r₀) x
    obtain ⟨a₂, s₂, hy⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers r₀) y
    obtain ⟨n₁, hn₁⟩ := s₁.2
    obtain ⟨n₂, hn₂⟩ := s₂.2
    have hmk : ∀ (a : R) (s : Submonoid.powers r₀) (n : ℕ), r₀ ^ n = s.1 →
        φ (IsLocalization.mk' (Localization.Away r₀) a s) =
        IsLocalization.mk' (Localization.Away (g r₀)) (g a)
          (⟨(g r₀) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (g r₀)) := by
      intro a s n hns
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      have h2 : ∀ z : R, φ (algebraMap R (Localization.Away r₀) z) =
          algebraMap A (Localization.Away (g r₀)) (g z) :=
        fun z => IsLocalization.Away.lift_eq r₀ _ z
      have h1 : φ (IsLocalization.mk' (Localization.Away r₀) a s) *
          φ (algebraMap R (Localization.Away r₀) s.1) =
          φ (algebraMap R (Localization.Away r₀) a) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      rw [h2, h2, ← hns, map_pow] at h1
      exact h1
    rw [← hx, ← hy] at hxy ⊢
    rw [hmk a₁ s₁ n₁ hn₁, hmk a₂ s₂ n₂ hn₂, IsLocalization.mk'_eq_iff_eq] at hxy
    have hmul : (g r₀) ^ n₂ * g a₁ = (g r₀) ^ n₁ * g a₂ := by
      have hinjLoc : Function.Injective (algebraMap A (Localization.Away (g r₀))) :=
        IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hgr₀_ne))
      exact hinjLoc (by simpa [map_mul, map_pow] using hxy)
    have hmulR : s₂.1 * a₁ = s₁.1 * a₂ := by
      rw [← hn₁, ← hn₂]
      exact hinj (by simpa [map_mul, map_pow] using hmul)
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap R (Localization.Away r₀)) hmulR
  have hφ_int : φ.IsIntegral := by
    let _ : Algebra (Localization.Away r₀) (Localization.Away (g r₀)) := φ.toAlgebra
    change ∀ z : Localization.Away (g r₀), _root_.IsIntegral (Localization.Away r₀) z
    intro z
    obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (g r₀)) z
    obtain ⟨n, hn⟩ := s.2
    change (g r₀) ^ n = s.1 at hn
    have ha_int : _root_.IsIntegral (Localization.Away r₀) (algebraMap A (Localization.Away (g r₀)) a) := by
      obtain ⟨p, hmon, hp⟩ := hint a
      refine ⟨p.map (algebraMap R (Localization.Away r₀)), hmon.map _, ?_⟩
      have hcomp : φ.comp (algebraMap R (Localization.Away r₀)) =
          (algebraMap A (Localization.Away (g r₀))).comp g.toRingHom := by
        apply RingHom.ext; intro r; exact hφ_eq r
      change Polynomial.eval₂ φ (algebraMap A (Localization.Away (g r₀)) a)
          (p.map (algebraMap R (Localization.Away r₀))) = 0
      have hhom := Polynomial.hom_eval₂ p g.toRingHom (algebraMap A (Localization.Away (g r₀))) a
      rw [Polynomial.eval₂_map, hcomp]
      exact hhom.symm.trans (by rw [hp, map_zero])
    have hinv_int : _root_.IsIntegral (Localization.Away r₀)
        (IsLocalization.mk' (Localization.Away (g r₀)) 1 s) := by
      have hval : IsLocalization.mk' (Localization.Away (g r₀)) 1 s =
          φ (IsLocalization.mk' (Localization.Away r₀) 1
            (⟨r₀ ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers r₀)) := by
        symm
        apply IsLocalization.eq_mk'_iff_mul_eq.mpr
        have h1 : φ (IsLocalization.mk' (Localization.Away r₀) 1
              (⟨r₀ ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers r₀)) *
            φ (algebraMap R (Localization.Away r₀) (r₀ ^ n)) =
            φ (algebraMap R (Localization.Away r₀) 1) := by
          rw [← map_mul, IsLocalization.mk'_spec]
        rw [hφ_eq, hφ_eq, map_pow, hn, map_one] at h1
        exact h1
      rw [hval]
      exact isIntegral_algebraMap
    have hsplit : z = algebraMap A (Localization.Away (g r₀)) a *
        IsLocalization.mk' (Localization.Away (g r₀)) 1 s := by
      rw [← hzs, IsLocalization.mk'_eq_mul_mk'_one]
    rw [hsplit]
    exact ha_int.mul hinv_int
  have hdim_gr0 : ringKrullDim (Localization.Away (g r₀)) = (d : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringHom_isIntegral φ hφ_inj hφ_int]
    exact ringKrullDim_localization_away_mvPolynomial d hr₀ne
  rw [hdimA]
  have hge : (d : WithBot ℕ∞) ≤ (algDim (Localization.Away f) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_algDim (k := k), ← hdim_gr0]
    exact hle_loc
  exact_mod_cast hge

/-- For a nontrivial finitely generated `k`-algebra `A`, `algDim A = 0` iff `A` is finite-dimensional
over `k`. -/
theorem algDim_eq_zero_iff_moduleFinite {k A : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    algDim A = 0 ↔ Module.Finite k A := by
  constructor
  · intro h0
    obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
    let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) k) A := hfin
    have hint : g.toRingHom.IsIntegral :=
      (Algebra.IsIntegral.of_finite (MvPolynomial (Fin s) k) A).isIntegral
    have hs : s = 0 := by
      have hdim : algDim A = s := by
        rw [algDim_eq_iff (k := k),
          ringKrullDim_eq_of_ringHom_isIntegral g.toRingHom hinj hint,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field]
        simp
      omega
    subst hs
    have : IsScalarTower k (MvPolynomial (Fin 0) k) A :=
      IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
    have : Module.Finite k (MvPolynomial (Fin 0) k) :=
      Module.Finite.of_surjective (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearMap
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective
    exact Module.Finite.trans (MvPolynomial (Fin 0) k) A
  · intro hfin
    rw [algDim_eq_iff (k := k)]
    have hint : (algebraMap k A).IsIntegral := Algebra.IsIntegral.isIntegral
    have hinj : Function.Injective (algebraMap k A) := FaithfulSMul.algebraMap_injective k A
    rw [ringKrullDim_eq_of_ringHom_isIntegral (algebraMap k A) hinj hint,
      ringKrullDim_eq_zero_of_field]
    rfl

/-- Over an algebraically closed field `k`, a reduced nontrivial finitely generated `k`-algebra `A`
has `algDim A = 0` if and only if it has finitely many `k`-points `A →ₐ[k] k`. -/
theorem algDim_eq_zero_iff_finite_algHom {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    algDim A = 0 ↔ Finite (A →ₐ[k] k) := by
  constructor
  · intro h0
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
    have : Finite (minimalPrimes A) := hfin.to_subtype
    have hdim0 : ringKrullDim A = 0 := by
      rw [ringKrullDim_eq_algDim (k := k), h0]; rfl
    have hker_min : ∀ φ : A →ₐ[k] k, RingHom.ker φ.toRingHom ∈ minimalPrimes A := by
      intro φ
      have hmax : (RingHom.ker φ.toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k A c, φ.commutes c⟩)
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun q hq hqle => ?_⟩
      by_contra hnot
      have hlt : q < RingHom.ker φ.toRingHom := lt_of_le_of_ne hqle (fun h => hnot (h ▸ le_rfl))
      let L : LTSeries (PrimeSpectrum A) :=
        RelSeries.cons (RelSeries.singleton _ ⟨RingHom.ker φ.toRingHom, hmax.isPrime⟩)
          ⟨q, hq.1⟩ hlt
      have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : ℕ∞)) L)
      rw [hdim0] at h1
      exact absurd h1 (by decide)
    let F : (A →ₐ[k] k) → minimalPrimes A := fun φ => ⟨RingHom.ker φ.toRingHom, hker_min φ⟩
    have hF_inj : Function.Injective F := by
      intro φ₁ φ₂ hEq
      have hker : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom := congrArg Subtype.val hEq
      ext a
      have hsub : a - algebraMap k A (φ₁ a) ∈ RingHom.ker φ₁.toRingHom := by
        simp [RingHom.mem_ker]
      rw [hker] at hsub
      have h0' : φ₂ (a - algebraMap k A (φ₁ a)) = 0 := hsub
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0'
      exact h0'.symm
    exact Finite.of_injective F hF_inj
  · intro hfin
    by_contra hne0
    obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
    have hs : algDim A = s := by
      rw [algDim_eq_iff (k := k), ringKrullDim_eq_of_ringHom_isIntegral g.toRingHom hinj hint,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hs_pos : 0 < s := by omega
    let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
    have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    let evc (c : k) : MvPolynomial (Fin s) k →ₐ[k] k :=
      MvPolynomial.aeval fun i : Fin s => if i.1 = 0 then c else 0
    have hex : ∀ c : k, ∃ φ : A →ₐ[k] k, φ (g (MvPolynomial.X ⟨0, hs_pos⟩)) = c := by
      intro c
      let m : Ideal (MvPolynomial (Fin s) k) := RingHom.ker (evc c).toRingHom
      have : m.IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ (fun r => ⟨MvPolynomial.C r, by simp [evc]⟩)
      obtain ⟨M, hMmax, hMlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) m
      obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
      refine ⟨φ, ?_⟩
      have hsub : MvPolynomial.X ⟨0, hs_pos⟩ - MvPolynomial.C c ∈ m := by
        simp [m, evc, RingHom.mem_ker]
      have hmemM : g (MvPolynomial.X ⟨0, hs_pos⟩ - MvPolynomial.C c) ∈ M := by
        have := (Ideal.liesOver_iff M m).mp hMlo
        rw [this] at hsub
        exact hsub
      rw [← hφ] at hmemM
      have h0 : φ (g (MvPolynomial.X ⟨0, hs_pos⟩ - MvPolynomial.C c)) = 0 := hmemM
      have hC : φ (g (MvPolynomial.C c)) = c := by
        change φ (g (algebraMap k _ c)) = c
        rw [AlgHom.commutes, AlgHom.commutes]
        simp
      rw [map_sub, map_sub, hC, sub_eq_zero] at h0
      exact h0
    choose lift hlift using hex
    have hinj_lift : Function.Injective lift := fun c₁ c₂ h => by
      have := congrArg (fun f : A →ₐ[k] k => f (g (MvPolynomial.X ⟨0, hs_pos⟩))) h
      rwa [hlift c₁, hlift c₂] at this
    have : Infinite (A →ₐ[k] k) := Infinite.of_injective lift hinj_lift
    exact not_finite (A →ₐ[k] k)

/-- For a reduced finite-type Hopf algebra `A` over `k = k̄`, the identity component `G°` has the
same dimension as `G`: `algDim (A ⧸ identityComponentIdeal k A) = algDim A`. -/
theorem algDim_quotient_identityComponentIdeal {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A] :
    algDim (A ⧸ identityComponentIdeal k A) = algDim A := by
  have hnt : Nontrivial A :=
    nontrivial_of_ne (1 : A) 0 fun h10 =>
      one_ne_zero (α := k) (by
        have := congrArg (Bialgebra.counitAlgHom k A) h10
        simp at this)
  have hnt0 : Nontrivial (A ⧸ identityComponentIdeal k A) :=
    Ideal.Quotient.nontrivial_iff.mpr (identityComponentIdeal_isPrime k A).ne_top
  apply le_antisymm
  · exact algDim_quotient_le (k := k) (identityComponentIdeal k A)
      (identityComponentIdeal_isPrime k A).ne_top
  · rw [algDim_le_iff (k := k), ringKrullDim, ringKrullDim,
      Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have : l.head.asIdeal.IsPrime := l.head.isPrime
    obtain ⟨p, hpmin, hple⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
      (J := l.head.asIdeal) bot_le
    obtain ⟨h₀', hp₀, _⟩ := exists_algHom_unique_minimalPrime (k := k) (A := A) p hpmin
    let h₀ : WithConv (A →ₐ[k] k) := WithConv.toConv h₀'
    let e : A ≃+* A := (rightTransAlgEquiv h₀⁻¹).toRingEquiv
    have hp_eq : Ideal.comap e.toRingHom p = identityComponentIdeal k A := by
      apply eq_identityComponentIdeal_of_mem_minimalPrimes k A
      · exact (comap_mem_minimalPrimes_iff e p).mpr hpmin
      · intro a ha
        change (Bialgebra.counitAlgHom k A) a = 0
        have hcomp := AlgHom.congr_fun (comp_rightTransAlgHom h₀ h₀⁻¹) a
        rw [mul_inv_cancel] at hcomp
        change h₀.ofConv (rightTransAlgHom h₀⁻¹ a) = Bialgebra.counitAlgHom k A a at hcomp
        rw [← hcomp]
        exact hp₀ ha
    have hdim_p : ringKrullDim (A ⧸ identityComponentIdeal k A) = ringKrullDim (A ⧸ p) := by
      have hmap : Ideal.map e.toRingHom (identityComponentIdeal k A) = p := by
        rw [← hp_eq]
        exact Ideal.map_comap_of_surjective e.toRingHom e.surjective p
      exact ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv (identityComponentIdeal k A) p e hmap.symm)
    have hstep : ((l.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ identityComponentIdeal k A) := by
      rw [hdim_p, ringKrullDim_quotient]
      have : Nonempty (PrimeSpectrum.zeroLocus (p : Set A)) := ⟨⟨l.head, hple⟩⟩
      rw [Order.krullDim_eq_iSup_length]
      let L : LTSeries (PrimeSpectrum.zeroLocus (p : Set A)) :=
        { length := l.length
          toFun := fun i => ⟨l i, le_trans hple (l.monotone (Fin.zero_le i))⟩
          step := fun i => l.step i }
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (p : Set A)) => (s.length : ℕ∞)) L)
    rw [ringKrullDim, Order.krullDim_eq_iSup_length] at hstep
    exact WithBot.coe_le_coe.mp hstep

end KrullDimension

/-! ### 2. Chevalley constructibility and Closed Image Theorem -/

section ChevalleyAndClosedImage

/-- In an irreducible topological space, every constructible subset either contains a nonempty
open set or its complement contains a nonempty open set. -/
lemma isConstructible_open_or_compl_open {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {s : Set X} (hs : IsConstructible s) :
    (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ s) ∨
      (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ sᶜ) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    rcases Set.eq_empty_or_nonempty U with rfl | hne
    · exact Or.inr ⟨Set.univ, isOpen_univ, Set.univ_nonempty, by simp⟩
    · exact Or.inl ⟨U, hUopen, hne, subset_rfl⟩
  | compl s _ ih =>
    rcases ih with ⟨U, hUo, hUne, hUs⟩ | ⟨U, hUo, hUne, hUs⟩
    · exact Or.inr ⟨U, hUo, hUne, by simpa using hUs⟩
    · exact Or.inl ⟨U, hUo, hUne, hUs⟩
  | union s t _ _ ihs iht =>
    rcases ihs with ⟨U, hUo, hUne, hUs⟩ | ⟨U, hUo, hUne, hUs⟩
    · exact Or.inl ⟨U, hUo, hUne, hUs.trans Set.subset_union_left⟩
    · rcases iht with ⟨V, hVo, hVne, hVt⟩ | ⟨V, hVo, hVne, hVt⟩
      · exact Or.inl ⟨V, hVo, hVne, hVt.trans Set.subset_union_right⟩
      · refine Or.inr ⟨U ∩ V, hUo.inter hVo,
          (PreirreducibleSpace.isPreirreducible_univ U V hUo hVo (by simpa) (by simpa)).imp
            (fun x hx => hx.2), ?_⟩
        rw [Set.compl_union]
        exact Set.inter_subset_inter hUs hVt

/-- A dense constructible subset of an irreducible topological space contains a nonempty open
subset. -/
theorem exists_isOpen_nonempty_subset_of_isConstructible_dense
    {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {s : Set X} (hs : IsConstructible s) (hdense : Dense s) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ s := by
  rcases isConstructible_open_or_compl_open hs with h | ⟨U, hUo, hUne, hUsub⟩
  · exact h
  · obtain ⟨x, hxU, hxs⟩ := hdense.inter_open_nonempty U hUo hUne
    exact absurd hxs (hUsub hxU)

/-- Over an algebraically closed field `k`, for an injective `k`-algebra homomorphism `f : B →ₐ[k] A`
between finitely generated integral domains, the image of `Spec A ⟶ Spec B` contains a nonempty
basic open `D(b)` (`b ≠ 0`), so every `k`-point of `B` with `y b ≠ 0` lifts to a `k`-point of `A`. -/
theorem exists_basicOpen_subset_range_algHom {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (f : B →ₐ[k] A) (hinj : Function.Injective f) :
    ∃ b : B, b ≠ 0 ∧ ∀ y : B →ₐ[k] k, y b ≠ 0 → ∃ x : A →ₐ[k] k, x.comp f = y := by
  let φ : Spec ↧A ⟶ Spec ↧B := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hBnoeth : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hft : RingHom.FiniteType f.toRingHom := by
    let _ : Algebra B A := f.toRingHom.toAlgebra
    have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
    exact (RingHom.finiteType_algebraMap (A := B) (B := A)).mpr this
  have hfp : RingHom.FinitePresentation f.toRingHom :=
    RingHom.FinitePresentation.of_finiteType.mp hft
  have : LocallyOfFinitePresentation φ :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hfp
  have hcons : IsConstructible (φ '' Set.univ) :=
    Scheme.Hom.isConstructible_image φ IsConstructible.univ
  have hdense : Dense (φ '' Set.univ) := by
    rw [Set.image_univ, dense_iff_closure_eq]
    have hcl : closure (Set.range φ) = PrimeSpectrum.zeroLocus (RingHom.ker f.toRingHom : Set B) :=
      PrimeSpectrum.closure_range_comap f.toRingHom
    rw [hcl, (RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hinj]
    exact PrimeSpectrum.zeroLocus_bot
  obtain ⟨U, hUo, ⟨p, hpU⟩, hUsub⟩ :=
    exists_isOpen_nonempty_subset_of_isConstructible_dense hcons hdense
  obtain ⟨_, ⟨b, rfl⟩, hbp, hbU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := B)).isOpen_iff.mp hUo p hpU
  have hbne : b ≠ 0 := by
    intro h0
    subst h0
    simp [PrimeSpectrum.basicOpen] at hbp
    exact hbp
  refine ⟨b, hbne, fun y hy => ?_⟩
  have hker_max : (RingHom.ker y.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k B c, y.commutes c⟩)
  let q : PrimeSpectrum B := ⟨RingHom.ker y.toRingHom, hker_max.isPrime⟩
  have hqD : q ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) := hy
  have hqim : q ∈ φ '' Set.univ := hUsub (hbU hqD)
  obtain ⟨P, _, hPeq⟩ := hqim
  obtain ⟨M, hMmax, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  obtain ⟨x, hxker⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) M
  refine ⟨x, ?_⟩
  have hcomap_le : RingHom.ker y.toRingHom ≤ RingHom.ker (x.comp f).toRingHom := by
    intro r hr
    have hrP : r ∈ Ideal.comap f.toRingHom P.asIdeal := by
      have : Ideal.comap f.toRingHom P.asIdeal = q.asIdeal := congrArg PrimeSpectrum.asIdeal hPeq
      rwa [this]
    have hrM : f r ∈ M := hPM hrP
    rw [← hxker] at hrM
    exact hrM
  ext r
  have hsub : r - algebraMap k B (y r) ∈ RingHom.ker y.toRingHom := by simp [RingHom.mem_ker]
  have h0 : (x.comp f) (r - algebraMap k B (y r)) = 0 := hcomap_le hsub
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
  exact h0

/-- In a connected smooth affine group `G = Spec A` (`[IsDomain A]`) over `k = k̄`, the product of
any two nonempty basic open subsets of `G(k)` is all of `G(k)`. -/
theorem mul_basicOpen_eq_univ {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (x : WithConv (A →ₐ[k] k)) :
    ∃ y z : WithConv (A →ₐ[k] k), y.ofConv f ≠ 0 ∧ z.ofConv g ≠ 0 ∧ y * z = x := by
  let a : A := HopfAlgebra.antipodeAlgHom k A (rightTransAlgHom x g)
  have ha_ne : a ≠ 0 := by
    have h1 : rightTransAlgHom x g ≠ 0 := by
      intro h0
      exact hg ((rightTransAlgEquiv x).injective (h0.trans (map_zero _).symm))
    intro h0
    exact h1 ((antipodeAlgEquiv (k := k) (A := A)).injective (h0.trans (map_zero _).symm))
  have hprod_ne : f * a ≠ 0 := mul_ne_zero hf ha_ne
  obtain ⟨y₀, hy₀⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hprod_ne
  rw [map_mul] at hy₀
  let y : WithConv (A →ₐ[k] k) := WithConv.toConv y₀
  refine ⟨y, y⁻¹ * x, left_ne_zero_of_mul hy₀, ?_, mul_inv_cancel_left y x⟩
  have hval : (y⁻¹ * x).ofConv g = y.ofConv a := by
    have h1 := AlgHom.congr_fun (comp_rightTransAlgHom y⁻¹ x) g
    change y⁻¹.ofConv (rightTransAlgHom x g) = (y⁻¹ * x).ofConv g at h1
    rw [← h1]
    rfl
  rw [hval]
  exact right_ne_zero_of_mul hy₀

/-- **Closed Image Theorem (connected source)**: for a homomorphism `φ : Spec A ⟶ Spec B` of
affine group schemes over `k = k̄` with `A` a finitely generated integral domain and `B` finitely
generated, the image `φ(G(k))` equals `(imageClosure φ)(k)`. -/
theorem image_pointsSubgroup_eq_imageClosure_of_isDomain {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : (Spec ↧A).asOver (Spec ↧k) ⟶ (Spec ↧B).asOver (Spec ↧k)) [IsMonHom φ] :
    (homPoints φ (baseSpec k)).range =
      (ClosedSubgroupScheme.imageClosure φ).pointsSubgroup (baseSpec k) := by
  let f : B →ₐc[k] A := comorph φ
  let I : Ideal B := RingHom.ker f.toAlgHom.toRingHom
  have hIprime : I.IsPrime := RingHom.ker_isPrime f.toAlgHom.toRingHom
  have : IsDomain (B ⧸ I) := Ideal.Quotient.isDomain I
  let fBar : (B ⧸ I) →ₐ[k] A := Ideal.Quotient.liftₐ I f.toAlgHom (fun _ h => h)
  have hfBar_inj : Function.Injective fBar := by
    intro z₁ z₂ h
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    apply Ideal.Quotient.eq.mpr
    change f (b₁ - b₂) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  obtain ⟨u, hune, hu⟩ := exists_basicOpen_subset_range_algHom fBar hfBar_inj
  have hhom_eq : ∀ g : WithConv (A →ₐ[k] k),
      homPoints φ (baseSpec k) (affinePointsEquiv g) =
        affinePointsEquiv (WithConv.toConv (g.ofConv.comp f.toAlgHom)) := by
    intro g
    ext1
    change (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) ≫ φ.left =
      Spec.map (CommRingCat.ofHom (g.ofConv.comp f.toAlgHom).toRingHom)
    rw [← specMap_comorph φ]
    exact (Spec.map_comp _ _).symm
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let xA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
    have hx : x = affinePointsEquiv xA := by simp [xA]
    rw [hx, hhom_eq, ClosedSubgroupScheme.imageClosure,
      ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    intro b hb
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv
      (WithConv.toConv (xA.ofConv.comp f.toAlgHom)))).ofConv) b = 0
    rw [MulEquiv.symm_apply_apply]
    change xA.ofConv (f b) = 0
    rw [show f b = 0 from hb, map_zero]
  · intro hy
    let yB := (affinePointsEquiv (R := k) (A := B) (T := k)).symm y
    have hy_eq : y = affinePointsEquiv yB := by simp [yB]
    have hy_kill : ∀ b ∈ I, yB.ofConv b = 0 := by
      intro b hb
      have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff I y).mp hy b hb
      rw [hy_eq] at h1
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv yB)).ofConv) b = 0 at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    let yBar : WithConv ((B ⧸ I) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I yB.ofConv hy_kill)
    obtain ⟨w₁, w₂, hw₁, hw₂, hmul⟩ := mul_basicOpen_eq_univ hune hune yBar
    obtain ⟨x₁, hx₁⟩ := hu w₁.ofConv hw₁
    obtain ⟨x₂, hx₂⟩ := hu w₂.ofConv hw₂
    let x : WithConv (A →ₐ[k] k) := WithConv.toConv x₁ * WithConv.toConv x₂
    refine ⟨affinePointsEquiv x, ?_⟩
    rw [hhom_eq, hy_eq]
    congr 1
    apply WithConv.ofConv_injective
    have hcomp_mul : x.ofConv.comp f.toAlgHom =
        (WithConv.toConv (x₁.comp f.toAlgHom) * WithConv.toConv (x₂.comp f.toAlgHom)).ofConv := by
      ext b
      have h1 : Coalgebra.comul (R := k) (f b) =
          TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) b) :=
        (LinearMap.congr_fun f.map_comp_comul b).symm
      change (Algebra.TensorProduct.lmul' k)
        (Algebra.TensorProduct.map x₁ x₂ (Coalgebra.comul (R := k) (f b))) =
        (Algebra.TensorProduct.lmul' k)
          (Algebra.TensorProduct.map (x₁.comp f.toAlgHom) (x₂.comp f.toAlgHom)
            (Coalgebra.comul (R := k) b))
      rw [h1]
      have hmap : (Algebra.TensorProduct.map x₁ x₂).toLinearMap ∘ₗ
            TensorProduct.map f.toLinearMap f.toLinearMap =
          (Algebra.TensorProduct.map (x₁.comp f.toAlgHom) (x₂.comp f.toAlgHom)).toLinearMap := by
        apply TensorProduct.ext'; intro b₁ b₂; rfl
      exact congrArg (Algebra.TensorProduct.lmul' k)
        (LinearMap.congr_fun hmap (Coalgebra.comul (R := k) b))
    rw [hcomp_mul]
    have hx1' : x₁.comp f.toAlgHom = w₁.ofConv.comp (Ideal.Quotient.mkₐ k I) := by
      ext b; exact AlgHom.congr_fun hx₁ (Ideal.Quotient.mk I b)
    have hx2' : x₂.comp f.toAlgHom = w₂.ofConv.comp (Ideal.Quotient.mkₐ k I) := by
      ext b; exact AlgHom.congr_fun hx₂ (Ideal.Quotient.mk I b)
    rw [hx1', hx2']
    have hmk_mul : (WithConv.toConv (w₁.ofConv.comp (Ideal.Quotient.mkₐ k I)) *
        WithConv.toConv (w₂.ofConv.comp (Ideal.Quotient.mkₐ k I))).ofConv =
        (w₁ * w₂).ofConv.comp (Ideal.Quotient.mkₐ k I) := by
      ext b
      let mkB : B →ₐc[k] (B ⧸ I) := Bialgebra.Quotient.mkBialgHom I
      have h1 : Coalgebra.comul (R := k) (mkB b) =
          TensorProduct.map mkB.toLinearMap mkB.toLinearMap (Coalgebra.comul (R := k) b) :=
        (LinearMap.congr_fun mkB.map_comp_comul b).symm
      change (Algebra.TensorProduct.lmul' k)
        (Algebra.TensorProduct.map (w₁.ofConv.comp (Ideal.Quotient.mkₐ k I))
          (w₂.ofConv.comp (Ideal.Quotient.mkₐ k I)) (Coalgebra.comul (R := k) b)) =
        (Algebra.TensorProduct.lmul' k)
          (Algebra.TensorProduct.map w₁.ofConv w₂.ofConv (Coalgebra.comul (R := k) (mkB b)))
      rw [h1]
      have hmap : (Algebra.TensorProduct.map w₁.ofConv w₂.ofConv).toLinearMap ∘ₗ
            TensorProduct.map mkB.toLinearMap mkB.toLinearMap =
          (Algebra.TensorProduct.map (w₁.ofConv.comp (Ideal.Quotient.mkₐ k I))
            (w₂.ofConv.comp (Ideal.Quotient.mkₐ k I))).toLinearMap := by
        apply TensorProduct.ext'; intro b₁ b₂; rfl
      exact congrArg (Algebra.TensorProduct.lmul' k)
        (LinearMap.congr_fun hmap (Coalgebra.comul (R := k) b)).symm
    rw [hmk_mul, hmul]
    ext b; rfl

/-- **Closed Image Theorem (general reduced source)**: for any homomorphism `φ : Spec A ⟶ Spec B`
of reduced finitely generated affine group schemes over `k = k̄`, the image `φ(G(k))` is closed
and coincides with `(imageClosure φ)(k)`. -/
theorem image_pointsSubgroup_eq_imageClosure {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : (Spec ↧A).asOver (Spec ↧k) ⟶ (Spec ↧B).asOver (Spec ↧k)) [IsMonHom φ] :
    (homPoints φ (baseSpec k)).range =
      (ClosedSubgroupScheme.imageClosure φ).pointsSubgroup (baseSpec k) := by
  let G := (Spec ↧A).asOver (Spec ↧k)
  let H := (Spec ↧B).asOver (Spec ↧k)
  let G0 := identityComponent k A
  let φ0 : (Spec ↧(A ⧸ identityComponentIdeal k A)).asOver (Spec ↧k) ⟶
      (Spec ↧B).asOver (Spec ↧k) := G0.incl ≫ φ
  have : IsMonHom φ0 := by
    change IsMonHom (G0.incl ≫ φ)
    infer_instance
  have him0 : (homPoints φ0 (baseSpec k)).range =
      (ClosedSubgroupScheme.imageClosure φ0).pointsSubgroup (baseSpec k) :=
    image_pointsSubgroup_eq_imageClosure_of_isDomain φ0
  let I0 : Ideal B := RingHom.ker (comorph φ0).toAlgHom.toRingHom
  have hG0fin : Finite (Points G (baseSpec k) ⧸ G0.pointsSubgroup (baseSpec k)) :=
    finite_quotient_identityComponent k A
  have hcosets : ∃ S : Finset (Points G (baseSpec k)),
      ∀ g : Points G (baseSpec k), ∃ s ∈ S, s⁻¹ * g ∈ G0.pointsSubgroup (baseSpec k) := by
    classical
    let _ := Fintype.ofFinite (Points G (baseSpec k) ⧸ G0.pointsSubgroup (baseSpec k))
    choose rep hrep using fun c : Points G (baseSpec k) ⧸ G0.pointsSubgroup (baseSpec k) =>
      Quotient.exists_rep c
    refine ⟨Finset.univ.image rep, fun g => ?_⟩
    let c : Points G (baseSpec k) ⧸ G0.pointsSubgroup (baseSpec k) := ⟦g⟧
    refine ⟨rep c, Finset.mem_image_of_mem rep (Finset.mem_univ c), ?_⟩
    have hq : (⟦rep c⟧ : Points G (baseSpec k) ⧸ G0.pointsSubgroup (baseSpec k)) = ⟦g⟧ := hrep c
    exact QuotientGroup.eq.mp hq
  obtain ⟨S, hS⟩ := hcosets
  let yS (s : Points G (baseSpec k)) : WithConv (B →ₐ[k] k) :=
    (affinePointsEquiv (R := k) (A := B) (T := k)).symm (homPoints φ (baseSpec k) s)
  let Is (s : Points G (baseSpec k)) : Ideal B :=
    Ideal.comap (leftTransAlgEquiv (yS s)).toRingHom I0
  have hIs_kill : ∀ s (y : WithConv (B →ₐ[k] k)),
      (∀ b ∈ Is s, y.ofConv b = 0) ↔
        affinePointsEquiv y ∈ Set.image (homPoints φ (baseSpec k) s * ·)
          ((ClosedSubgroupScheme.imageClosure φ0).pointsSubgroup (baseSpec k)) := by
    intro s y
    constructor
    · intro hy
      refine ⟨(homPoints φ (baseSpec k) s)⁻¹ * affinePointsEquiv y, ?_, mul_inv_cancel_left _ _⟩
      rw [SetLike.mem_coe, ClosedSubgroupScheme.imageClosure,
        ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro b hb
      have h1 : (homPoints φ (baseSpec k) s)⁻¹ * affinePointsEquiv y =
          affinePointsEquiv ((yS s)⁻¹ * y) := by simp [yS]
      rw [h1]
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv ((yS s)⁻¹ * y))).ofConv) b = 0
      rw [MulEquiv.symm_apply_apply]
      have hcomp := AlgHom.congr_fun (comp_leftTransAlgHom y (yS s)⁻¹) b
      change y.ofConv (leftTransAlgHom (yS s)⁻¹ b) = ((yS s)⁻¹ * y).ofConv b at hcomp
      rw [← hcomp]
      apply hy
      change leftTransAlgHom (yS s) (leftTransAlgHom (yS s)⁻¹ b) ∈ I0
      rw [← AlgHom.comp_apply, ← leftTransAlgHom_mul, inv_mul_cancel, leftTransAlgHom_one]
      exact hb
    · rintro ⟨z, hz, hzeq⟩ b hb
      have hzeq' : (yS s)⁻¹ * y = (affinePointsEquiv (R := k) (A := B) (T := k)).symm z := by
        apply affinePointsEquiv.injective
        simp [yS, ← hzeq]
      have hz_kill : ∀ c ∈ I0, ((yS s)⁻¹ * y).ofConv c = 0 := by
        intro c hc
        rw [hzeq']
        have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff I0 z).mp hz c hc
        have hz' : z = affinePointsEquiv ((affinePointsEquiv (R := k) (A := B) (T := k)).symm z) := by
          simp
        rw [hz'] at h1
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv _)).ofConv) c = 0 at h1
        rwa [MulEquiv.symm_apply_apply] at h1
      have hcomp := AlgHom.congr_fun (comp_leftTransAlgHom y (yS s)⁻¹) (leftTransAlgHom (yS s) b)
      change y.ofConv (leftTransAlgHom (yS s)⁻¹ (leftTransAlgHom (yS s) b)) =
        ((yS s)⁻¹ * y).ofConv (leftTransAlgHom (yS s) b) at hcomp
      have hcancel : leftTransAlgHom (yS s)⁻¹ (leftTransAlgHom (yS s) b) = b := by
        rw [← AlgHom.comp_apply, ← leftTransAlgHom_mul, mul_inv_cancel, leftTransAlgHom_one]; rfl
      rw [hcancel] at hcomp
      rw [hcomp]
      exact hz_kill _ hb
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let xA := (affinePointsEquiv (R := k) (A := A) (T := k)).symm x
    have hx : x = affinePointsEquiv xA := by simp [xA]
    rw [hx, ClosedSubgroupScheme.imageClosure,
      ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    intro b hb
    have hmap : ClosedSubgroupScheme.affineLeft (homPoints φ (baseSpec k) (affinePointsEquiv xA)) =
        Spec.map (CommRingCat.ofHom (xA.ofConv.comp (comorph φ).toAlgHom).toRingHom) := by
      change (Spec.map (CommRingCat.ofHom xA.ofConv.toRingHom)) ≫ φ.left = _
      rw [← specMap_comorph φ]
      exact (Spec.map_comp _ _).symm
    rw [hmap, Spec.preimage_map]
    change xA.ofConv ((comorph φ) b) = 0
    rw [show (comorph φ) b = 0 from hb, map_zero]
  · intro hy
    let yB := (affinePointsEquiv (R := k) (A := B) (T := k)).symm y
    have hy_eq : y = affinePointsEquiv yB := by simp [yB]
    have hy_ker : RingHom.ker (comorph φ).toAlgHom.toRingHom ≤ RingHom.ker yB.ofConv.toRingHom := by
      intro b hb
      have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff _ y).mp hy b hb
      rw [hy_eq] at h1
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv yB)).ofConv) b = 0 at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    have hex_s : ∃ s ∈ S, Is s ≤ RingHom.ker yB.ofConv.toRingHom := by
      by_contra hall
      push Not at hall
      have hchoose : ∀ s ∈ S, ∃ b ∈ Is s, b ∉ RingHom.ker yB.ofConv.toRingHom := by
        intro s hs
        by_contra h; push Not at h
        exact hall s hs h
      choose bf hbf using hchoose
      let prod : B := ∏ s ∈ S.attach, bf s.1 s.2
      have hprod_inf : prod ∈ ⨅ s ∈ S, Is s := by
        rw [Ideal.mem_iInf]
        intro s
        rw [Ideal.mem_iInf]
        intro hs
        have hdvd : bf s hs ∣ prod :=
          Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} => bf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact Ideal.mul_mem_right c _ (hbf s hs).1
      have hprod_ker : prod ∈ RingHom.ker (comorph φ).toAlgHom.toRingHom := by
        change (comorph φ) prod = 0
        by_contra hne
        obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A) hne
        let g : Points G (baseSpec k) := affinePointsEquiv (WithConv.toConv x)
        obtain ⟨s, hsS, hsg⟩ := hS g
        have hmem_coset : homPoints φ (baseSpec k) g ∈
            Set.image (homPoints φ (baseSpec k) s * ·)
              ((ClosedSubgroupScheme.imageClosure φ0).pointsSubgroup (baseSpec k)) := by
          obtain ⟨g0, hg0⟩ := hsg
          refine ⟨homPoints φ0 (baseSpec k) g0, ?_, ?_⟩
          · rw [← him0]; exact ⟨g0, rfl⟩
          · have h1 : homPoints φ0 (baseSpec k) g0 = homPoints φ (baseSpec k) (g0 ≫ G0.incl) := by
              change g0 ≫ (G0.incl ≫ φ) = (g0 ≫ G0.incl) ≫ φ; rw [Category.assoc]
            change g0 ≫ G0.incl = s⁻¹ * g at hg0
            dsimp only
            rw [h1, ← map_mul, hg0, mul_inv_cancel_left]
        have hkill_s : ∀ b ∈ Is s, (WithConv.toConv (x.comp (comorph φ).toAlgHom)).ofConv b = 0 := by
          refine (hIs_kill s _).mpr ?_
          have h1 : affinePointsEquiv (WithConv.toConv (x.comp (comorph φ).toAlgHom)) =
              homPoints φ (baseSpec k) g := by
            ext1
            change Spec.map (CommRingCat.ofHom (x.comp (comorph φ).toAlgHom).toRingHom) =
              (Spec.map (CommRingCat.ofHom x.toRingHom)) ≫ φ.left
            rw [← specMap_comorph φ]
            exact Spec.map_comp (CommRingCat.ofHom (comorph φ).toAlgHom.toRingHom)
              (CommRingCat.ofHom x.toRingHom)
          rwa [h1]
        have hprod_s : prod ∈ Is s := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hprod_inf s) hsS)
        exact hx (hkill_s prod hprod_s)
      have hprod_y : prod ∈ RingHom.ker yB.ofConv.toRingHom := hy_ker hprod_ker
      have : (RingHom.ker yB.ofConv.toRingHom).IsPrime :=
        (RingHom.ker_isMaximal_of_surjective _
          (fun c => ⟨algebraMap k B c, yB.ofConv.commutes c⟩)).isPrime
      obtain ⟨⟨s, hs⟩, _, hmem⟩ :=
        (Ideal.IsPrime.prod_mem_iff (p := RingHom.ker yB.ofConv.toRingHom)).mp hprod_y
      exact (hbf s hs).2 hmem
    obtain ⟨s, _, hsle⟩ := hex_s
    obtain ⟨z, hz, hzeq⟩ := (hIs_kill s yB).mp hsle
    rw [← him0] at hz
    obtain ⟨g0, rfl⟩ := hz
    refine ⟨s * (g0 ≫ G0.incl), ?_⟩
    rw [map_mul, hy_eq, ← hzeq]
    rfl

end ChevalleyAndClosedImage


end DimensionModule

section FiberDimensionModule
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct
/-! ### 1. Generation by irreducible varieties (Borel Prop. 2.2) -/

section GenerationByIrreducibles

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- Given a family of finitely generated integral domains `B i` over `k` and algebra homs
`f i : A →ₐ[k] B i`, form the symmetrized family indexed by `Idx ⊕ Idx` where `inr i` composes `f i`
with the antipode `S`. -/
private abbrev symmAlg {Idx : Type*} (B : Idx → Type u) : Idx ⊕ Idx → Type u
  | Sum.inl i => B i
  | Sum.inr i => B i

private instance symmAlgCommRing {Idx : Type*} (B : Idx → Type u) [∀ i, CommRing (B i)] :
    ∀ j, CommRing (symmAlg B j)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance symmAlgIsDomain {Idx : Type*} (B : Idx → Type u) [∀ i, CommRing (B i)]
    [∀ i, IsDomain (B i)] : ∀ j, IsDomain (symmAlg B j)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance symmAlgAlgebra {Idx : Type*} (B : Idx → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra k (B i)] : ∀ j, Algebra k (symmAlg B j)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance symmAlgFiniteType {Idx : Type*} (B : Idx → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra k (B i)] [∀ i, Algebra.FiniteType k (B i)] :
    ∀ j, Algebra.FiniteType k (symmAlg B j)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private noncomputable def symmHom {Idx : Type*} (B : Idx → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra k (B i)] (f : ∀ i, A →ₐ[k] B i) : ∀ j, A →ₐ[k] symmAlg B j
  | Sum.inl i => f i
  | Sum.inr i => (f i).comp (HopfAlgebra.antipodeAlgHom k A)

private structure KCommAlg (k : Type u) [Field k] where
  carrier : Type u
  commRing : CommRing carrier
  algebra : Algebra k carrier

/-- Tensor product of `C j` along a finite list `L : List J`, bundled with its ring/algebra structure. -/
private noncomputable def listTensorAlg {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] : List J → KCommAlg k
  | [] => ⟨k, inferInstance, inferInstance⟩
  | j :: L =>
    let tail := listTensorAlg C L
    letI := tail.commRing
    letI := tail.algebra
    ⟨C j ⊗[k] tail.carrier, inferInstance, inferInstance⟩

/-- Tensor product of `C j` along a finite list `L : List J`. -/
private abbrev listTensor {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (L : List J) : Type u :=
  (listTensorAlg (k := k) C L).carrier

private noncomputable instance listTensorCommRing {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (L : List J) : CommRing (listTensor (k := k) C L) :=
  (listTensorAlg (k := k) C L).commRing

private noncomputable instance listTensorAlgebra {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (L : List J) : Algebra k (listTensor (k := k) C L) :=
  (listTensorAlg (k := k) C L).algebra

omit [IsAlgClosed k] in
private lemma listTensor_finiteType {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] [∀ j, Algebra.FiniteType k (C j)] :
    ∀ L : List J, Algebra.FiniteType k (listTensor (k := k) C L)
  | [] => inferInstanceAs (Algebra.FiniteType k k)
  | j :: L =>
    letI := listTensor_finiteType C L
    algebraFiniteType_tensorProduct (k := k) (A := C j) (B := listTensor (k := k) C L)

private lemma listTensor_isDomain {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, IsDomain (C j)] [∀ j, Algebra k (C j)] [∀ j, Algebra.FiniteType k (C j)] :
    ∀ L : List J, IsDomain (listTensor (k := k) C L)
  | [] => inferInstanceAs (IsDomain k)
  | j :: L =>
    letI := listTensor_finiteType (k := k) C L
    letI := listTensor_isDomain C L
    isDomain_tensorProduct_of_isAlgClosed (k := k) (A := C j) (B := listTensor (k := k) C L)

/-- Convolution product map `A →ₐ[k] listTensor C L` corresponding to `(x₁, ..., xᵣ) ↦ g₁(x₁) * ... * gᵣ(xᵣ)`. -/
private noncomputable def listProdHom {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (g : ∀ j, A →ₐ[k] C j) :
    ∀ L : List J, A →ₐ[k] listTensor (k := k) C L
  | [] => Bialgebra.counitAlgHom k A
  | j :: L =>
    (Algebra.TensorProduct.map (g j) (listProdHom C g L)).comp (Bialgebra.comulAlgHom k A)

/-- Associativity equivalence `listTensor C (L₁ ++ L₂) ≃ₐ[k] listTensor C L₁ ⊗[k] listTensor C L₂`. -/
private noncomputable def listTensorAppendEquiv {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] :
    ∀ (L₁ L₂ : List J),
      listTensor (k := k) C (L₁ ++ L₂) ≃ₐ[k] listTensor (k := k) C L₁ ⊗[k] listTensor (k := k) C L₂
  | [], L₂ => (Algebra.TensorProduct.lid k (listTensor (k := k) C L₂)).symm
  | j :: L₁, L₂ =>
    (Algebra.TensorProduct.congr (AlgEquiv.refl : C j ≃ₐ[k] C j)
      (listTensorAppendEquiv C L₁ L₂)).trans
      (Algebra.TensorProduct.assoc k k k (C j) (listTensor (k := k) C L₁)
        (listTensor (k := k) C L₂)).symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Compatibility of `listProdHom` with list append: `listProdHom (L₁ ++ L₂)` corresponds to
`(listProdHom L₁ ⊗ listProdHom L₂) ∘ Δ`. -/
private lemma listProdHom_append {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (g : ∀ j, A →ₐ[k] C j) (L₁ L₂ : List J) :
    (listTensorAppendEquiv (k := k) C L₁ L₂).toAlgHom.comp (listProdHom (k := k) C g (L₁ ++ L₂)) =
      (Algebra.TensorProduct.map (listProdHom (k := k) C g L₁) (listProdHom (k := k) C g L₂)).comp
        (Bialgebra.comulAlgHom k A) := by
  induction L₁ with
  | nil =>
    apply AlgHom.toLinearMap_injective
    ext a
    change (1 : k) ⊗ₜ[k] listProdHom (k := k) C g L₂ a =
      (TensorProduct.map (Coalgebra.counit (R := k) (A := A)) (listProdHom (k := k) C g L₂).toLinearMap)
        (Coalgebra.comul (R := k) a)
    have h1 : TensorProduct.map (Coalgebra.counit (R := k) (A := A))
          (listProdHom (k := k) C g L₂).toLinearMap =
        (listProdHom (k := k) C g L₂).toLinearMap.lTensor k ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).rTensor A := by
      apply TensorProduct.ext'; intro x y; rfl
    rw [h1, LinearMap.comp_apply, ← LinearMap.comp_apply _ (Coalgebra.comul (R := k) (A := A)),
      Coalgebra.rTensor_counit_comp_comul]
    rfl
  | cons j L₁ ih =>
    apply AlgHom.toLinearMap_injective
    ext a
    -- Use coassociativity `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`
    have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a
    -- Apply `assoc⁻¹ ∘ (g j ⊗ listProdHom L₁ ⊗ listProdHom L₂)` to both sides of `hco`
    let M₁ := C j
    let M₂ := listTensor (k := k) C L₁
    let M₃ := listTensor (k := k) C L₂
    let eAssoc := (Algebra.TensorProduct.assoc k k k M₁ M₂ M₃).symm.toLinearMap
    let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] (M₁ ⊗[k] M₂) ⊗[k] M₃ :=
      eAssoc ∘ₗ TensorProduct.map (g j).toLinearMap
        (TensorProduct.map (listProdHom (k := k) C g L₁).toLinearMap
          (listProdHom (k := k) C g L₂).toLinearMap)
    have hL : ((listTensorAppendEquiv (k := k) C (j :: L₁) L₂).toAlgHom.comp
        (listProdHom (k := k) C g ((j :: L₁) ++ L₂))) a =
        F ((Coalgebra.comul (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a)) := by
      have hcomp0 : (Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := C j))
            (listTensorAppendEquiv (k := k) C L₁ L₂)).toAlgHom.comp
            (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g (L₁ ++ L₂))) =
          Algebra.TensorProduct.map (g j)
            ((listTensorAppendEquiv (k := k) C L₁ L₂).toAlgHom.comp
              (listProdHom (k := k) C g (L₁ ++ L₂))) := by
        apply Algebra.TensorProduct.ext <;> ext x <;> simp
      have hstep0 : ((listTensorAppendEquiv (k := k) C (j :: L₁) L₂).toAlgHom.comp
            (listProdHom (k := k) C g ((j :: L₁) ++ L₂))) a =
          eAssoc ((TensorProduct.map (g j).toLinearMap
            ((listTensorAppendEquiv (k := k) C L₁ L₂).toAlgHom.comp
              (listProdHom (k := k) C g (L₁ ++ L₂))).toLinearMap) (Coalgebra.comul (R := k) a)) := by
        change eAssoc ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := C j))
            (listTensorAppendEquiv (k := k) C L₁ L₂)).toAlgHom.comp
            (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g (L₁ ++ L₂)))
            (Coalgebra.comul (R := k) a)) = _
        rw [hcomp0]; rfl
      rw [hstep0, ih]
      have hmap : TensorProduct.map (g j).toLinearMap
            ((Algebra.TensorProduct.map (listProdHom (k := k) C g L₁)
              (listProdHom (k := k) C g L₂)).comp (Bialgebra.comulAlgHom k A)).toLinearMap =
          TensorProduct.map (g j).toLinearMap
            (TensorProduct.map (listProdHom (k := k) C g L₁).toLinearMap
              (listProdHom (k := k) C g L₂).toLinearMap) ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).lTensor A := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hmap]
      rfl
    have hR : ((Algebra.TensorProduct.map (listProdHom (k := k) C g (j :: L₁))
        (listProdHom (k := k) C g L₂)).comp (Bialgebra.comulAlgHom k A)) a =
        F ((TensorProduct.assoc k A A A)
          (((Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a))) := by
      have hmap : F ∘ₗ (TensorProduct.assoc k A A A).toLinearMap =
          TensorProduct.map
            (TensorProduct.map (g j).toLinearMap (listProdHom (k := k) C g L₁).toLinearMap)
            (listProdHom (k := k) C g L₂).toLinearMap := by
        apply TensorProduct.ext'; intro x z
        induction x using TensorProduct.inductionOn with
        | tmul x₁ x₂ => rfl
        | add u v hu hv =>
          rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
      have hstep : F ((TensorProduct.assoc k A A A)
          (((Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a))) =
          (TensorProduct.map
            (TensorProduct.map (g j).toLinearMap (listProdHom (k := k) C g L₁).toLinearMap)
            (listProdHom (k := k) C g L₂).toLinearMap)
            (((Coalgebra.comul (R := k) (A := A)).rTensor A) (Coalgebra.comul (R := k) a)) :=
        LinearMap.congr_fun hmap _
      rw [hstep]
      have hmap2 : TensorProduct.map
            (TensorProduct.map (g j).toLinearMap (listProdHom (k := k) C g L₁).toLinearMap)
            (listProdHom (k := k) C g L₂).toLinearMap ∘ₗ
            (Coalgebra.comul (R := k) (A := A)).rTensor A =
          TensorProduct.map (listProdHom (k := k) C g (j :: L₁)).toLinearMap
            (listProdHom (k := k) C g L₂).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      exact (LinearMap.congr_fun hmap2 (Coalgebra.comul (R := k) a)).symm
    change ((listTensorAppendEquiv (k := k) C (j :: L₁) L₂).toAlgHom.comp
        (listProdHom (k := k) C g ((j :: L₁) ++ L₂))) a =
      ((Algebra.TensorProduct.map (listProdHom (k := k) C g (j :: L₁))
        (listProdHom (k := k) C g L₂)).comp (Bialgebra.comulAlgHom k A)) a
    rw [hL, hR]
    exact (congrArg F hco).symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Every `k`-point of `listTensor C L` composed with `listProdHom C g L` is a product of `k`-points
coming from the individual `g j` (in order). -/
private lemma listProdHom_eval_mem_closure {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (g : ∀ j, A →ₐ[k] C j)
    (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    (hΓ : ∀ j (x : C j →ₐ[k] k), WithConv.toConv (x.comp (g j)) ∈ Γ) :
    ∀ (L : List J) (x : listTensor (k := k) C L →ₐ[k] k),
      WithConv.toConv (x.comp (listProdHom (k := k) C g L)) ∈ Γ
  | [], x => by
    have h1 : x.comp (listProdHom (k := k) C g []) = Bialgebra.counitAlgHom k A := by
      ext a
      change x (algebraMap k (listTensor (k := k) C []) (Coalgebra.counit (R := k) a)) = _
      rw [x.commutes]; rfl
    rw [h1]
    exact Γ.one_mem
  | j :: L, x => by
    let x₁ : C j →ₐ[k] k := x.comp Algebra.TensorProduct.includeLeft
    let x₂ : listTensor (k := k) C L →ₐ[k] k := x.comp Algebra.TensorProduct.includeRight
    have hx_eq : x = (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x₁ x₂) := by
      apply Algebra.TensorProduct.ext <;> ext a <;> simp [x₁, x₂] <;> rfl
    have hprod : WithConv.toConv (x.comp (listProdHom (k := k) C g (j :: L))) =
        WithConv.toConv (x₁.comp (g j)) *
          WithConv.toConv (x₂.comp (listProdHom (k := k) C g L)) := by
      apply WithConv.ofConv_injective
      ext a
      change x (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g L)
        (Coalgebra.comul (R := k) a)) = _
      rw [hx_eq]
      have hcomp : ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x₁ x₂)).comp
            (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g L)) =
          (Algebra.TensorProduct.lmul' k).comp
            (Algebra.TensorProduct.map (x₁.comp (g j)) (x₂.comp (listProdHom (k := k) C g L))) := by
        apply Algebra.TensorProduct.ext <;> ext b <;> simp
      exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
    rw [hprod]
    exact Γ.mul_mem (hΓ j x₁) (listProdHom_eval_mem_closure C g Γ hΓ L x₂)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- If every `g j` hits the identity `1`, then `listProdHom C g L` hits `1` for every list `L`. -/
private lemma listProdHom_exists_one {J : Type*} (C : J → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra k (C j)] (g : ∀ j, A →ₐ[k] C j)
    (h1 : ∀ j, ∃ x : C j →ₐ[k] k, x.comp (g j) = Bialgebra.counitAlgHom k A) :
    ∀ L : List J, ∃ x : listTensor (k := k) C L →ₐ[k] k,
      x.comp (listProdHom (k := k) C g L) = Bialgebra.counitAlgHom k A
  | [] => ⟨AlgHom.id k k, by ext a; rfl⟩
  | j :: L => by
    obtain ⟨x₁, hx₁⟩ := h1 j
    obtain ⟨x₂, hx₂⟩ := listProdHom_exists_one C g h1 L
    let x : C j ⊗[k] listTensor (k := k) C L →ₐ[k] k :=
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x₁ x₂)
    refine ⟨x, ?_⟩
    have hmul : WithConv.toConv (x.comp (listProdHom (k := k) C g (j :: L))) =
        WithConv.toConv (x₁.comp (g j)) *
          WithConv.toConv (x₂.comp (listProdHom (k := k) C g L)) := by
      apply WithConv.ofConv_injective
      ext a
      have hcomp : x.comp (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g L)) =
          (Algebra.TensorProduct.lmul' k).comp
            (Algebra.TensorProduct.map (x₁.comp (g j)) (x₂.comp (listProdHom (k := k) C g L))) := by
        apply Algebra.TensorProduct.ext <;> ext b <;> simp [x]
      exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
    have hmul1 : WithConv.toConv (x.comp (listProdHom (k := k) C g (j :: L))) = 1 := by
      rw [hmul, hx₁, hx₂]
      exact mul_one (1 : WithConv (A →ₐ[k] k))
    exact congrArg WithConv.ofConv hmul1

/-- Reverse a list and swap `inl ↔ inr` on `Idx ⊕ Idx`. -/
private def revFlip {Idx : Type*} : List (Idx ⊕ Idx) → List (Idx ⊕ Idx)
  | [] => []
  | j :: L => revFlip L ++ [Sum.swap j]

/-- **Borel's Generation Theorem (Prop. 2.2)**: Given a family of morphisms `Spec (B i) ⟶ Spec A`
(via `f i : A →ₐ[k] B i`) from finitely generated integral domains `B i` over `k = k̄`, each
hitting `1`, let `Γ ≤ G(k)` be the abstract subgroup generated by `⋃ i, im(f i)`.  Then:
1. `zariskiClosure k A Γ` is **connected** (`IsDomain (A ⧸ vanishingIdeal k A Γ)`), hence smooth
   and geometrically integral;
2. `Γ` is **already closed**: every `k`-point of `zariskiClosure k A Γ` lies in `Γ`! -/
theorem subgroup_generated_by_irreducibles {Idx : Type*} (B : Idx → Type u)
    [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, Algebra k (B i)]
    [∀ i, Algebra.FiniteType k (B i)]
    (f : ∀ i, A →ₐ[k] B i)
    (hone : ∀ i, ∃ x : B i →ₐ[k] k, x.comp (f i) = Bialgebra.counitAlgHom k A) :
    let Γ : Subgroup (WithConv (A →ₐ[k] k)) :=
      Subgroup.closure {g | ∃ (i : Idx) (x : B i →ₐ[k] k), g = WithConv.toConv (x.comp (f i))}
    IsDomain (A ⧸ vanishingIdeal k A Γ) ∧
      ∀ g : WithConv (A →ₐ[k] k),
        affinePointsEquiv g ∈ (zariskiClosure k A Γ).pointsSubgroup (baseSpec k) → g ∈ Γ := by
  intro Γ
  let C := symmAlg B
  let g := symmHom (k := k) (A := A) B f
  have h1 : ∀ j, ∃ x : C j →ₐ[k] k, x.comp (g j) = Bialgebra.counitAlgHom k A := by
    rintro (i | i)
    · exact hone i
    · obtain ⟨x, hx⟩ := hone i
      refine ⟨x, ?_⟩
      change (x.comp (f i)).comp (HopfAlgebra.antipodeAlgHom k A) = Bialgebra.counitAlgHom k A
      rw [hx]
      apply AlgHom.toLinearMap_injective
      exact HopfAlgebra.counit_comp_antipode (R := k) (A := A)
  have hΓ : ∀ j (x : C j →ₐ[k] k), WithConv.toConv (x.comp (g j)) ∈ Γ := by
    rintro (i | i) x
    · exact Subgroup.subset_closure ⟨i, x, rfl⟩
    · have hmem : WithConv.toConv (x.comp (f i)) ∈ Γ := Subgroup.subset_closure ⟨i, x, rfl⟩
      exact Γ.inv_mem hmem
  -- For any `L : List (Idx ⊕ Idx)`, `I L := ker (listProdHom C g L)` is prime and `algDim (A ⧸ I L) ≤ algDim A`.
  let I (L : List (Idx ⊕ Idx)) : Ideal A := RingHom.ker (listProdHom (k := k) C g L).toRingHom
  have hIprime : ∀ L, (I L).IsPrime := fun L => by
    have : IsDomain (listTensor (k := k) C L) := listTensor_isDomain (k := k) C L
    exact RingHom.ker_isPrime (listProdHom (k := k) C g L).toRingHom
  have hntA : Nontrivial A :=
    nontrivial_of_ne (1 : A) 0 fun h10 =>
      one_ne_zero (α := k) (by have := congrArg (Bialgebra.counitAlgHom k A) h10; simp at this)
  have hdim_le : ∀ L, algDim (A ⧸ I L) ≤ algDim A := fun L =>
    algDim_quotient_le (k := k) (I L) (hIprime L).ne_top
  -- Pick `L₀` maximizing `algDim (A ⧸ I L)`
  have hex_max : ∃ L₀ : List (Idx ⊕ Idx), ∀ L : List (Idx ⊕ Idx), algDim (A ⧸ I L) ≤ algDim (A ⧸ I L₀) := by
    let S : Set ℕ := Set.range fun L => algDim (A ⧸ I L)
    have hSne : S.Nonempty := ⟨algDim (A ⧸ I []), [], rfl⟩
    have hSbdd : BddAbove S := ⟨algDim A, by rintro _ ⟨L, rfl⟩; exact hdim_le L⟩
    obtain ⟨L₀, hL₀⟩ := Nat.sSup_mem hSne hSbdd
    exact ⟨L₀, fun L => by rw [show algDim (A ⧸ I L₀) = sSup S from hL₀]; exact le_csSup hSbdd ⟨L, rfl⟩⟩
  obtain ⟨L₀, hL₀max⟩ := hex_max
  -- Key inclusion: `I (L₁ ++ L₂) ≤ I L₁` and `I (L₁ ++ L₂) ≤ I L₂` (evaluating the other factor at `1`!)
  have hI_append_left : ∀ L₁ L₂, I (L₁ ++ L₂) ≤ I L₁ := by
    intro L₁ L₂ a ha
    obtain ⟨x₂, hx₂⟩ := listProdHom_exists_one (k := k) C g h1 L₂
    let ev : listTensor (k := k) C L₁ ⊗[k] listTensor (k := k) C L₂ →ₐ[k] listTensor (k := k) C L₁ :=
      Algebra.TensorProduct.lift (AlgHom.id k _) ((Algebra.ofId k _).comp x₂)
        (fun _ _ => Commute.all _ _)
    have hcomp : ev.comp ((listTensorAppendEquiv (k := k) C L₁ L₂).toAlgHom.comp
        (listProdHom (k := k) C g (L₁ ++ L₂))) = listProdHom (k := k) C g L₁ := by
      rw [listProdHom_append]
      apply AlgHom.toLinearMap_injective
      ext b
      have hmap : ev.toLinearMap ∘ₗ
            TensorProduct.map (listProdHom (k := k) C g L₁).toLinearMap
              (listProdHom (k := k) C g L₂).toLinearMap =
          (listProdHom (k := k) C g L₁).toLinearMap ∘ₗ
            (TensorProduct.rid k A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).lTensor A := by
        apply TensorProduct.ext'; intro a₁ a₂
        have hx2a : x₂ (listProdHom (k := k) C g L₂ a₂) = Coalgebra.counit (R := k) a₂ :=
          AlgHom.congr_fun hx₂ a₂
        simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          Algebra.ofId_apply, hx2a, Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
      have hstep := LinearMap.congr_fun hmap (Coalgebra.comul (R := k) b)
      have hcounit := LinearMap.congr_fun (regularComodule k A).counit b
      change ((TensorProduct.rid k A)
        ((Coalgebra.counit (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) b))) = b at hcounit
      exact hstep.trans (by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]; exact congrArg _ hcounit)
    change listProdHom (k := k) C g L₁ a = 0
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, show listProdHom (k := k) C g (L₁ ++ L₂) a = 0 from ha,
      map_zero, map_zero]
  have hI_append_right : ∀ L₁ L₂, I (L₁ ++ L₂) ≤ I L₂ := by
    intro L₁ L₂ a ha
    obtain ⟨x₁, hx₁⟩ := listProdHom_exists_one (k := k) C g h1 L₁
    let ev : listTensor (k := k) C L₁ ⊗[k] listTensor (k := k) C L₂ →ₐ[k] listTensor (k := k) C L₂ :=
      Algebra.TensorProduct.lift ((Algebra.ofId k _).comp x₁) (AlgHom.id k _)
        (fun _ _ => Commute.all _ _)
    have hcomp : ev.comp ((listTensorAppendEquiv (k := k) C L₁ L₂).toAlgHom.comp
        (listProdHom (k := k) C g (L₁ ++ L₂))) = listProdHom (k := k) C g L₂ := by
      rw [listProdHom_append]
      apply AlgHom.toLinearMap_injective
      ext b
      have hmap : ev.toLinearMap ∘ₗ
            TensorProduct.map (listProdHom (k := k) C g L₁).toLinearMap
              (listProdHom (k := k) C g L₂).toLinearMap =
          (listProdHom (k := k) C g L₂).toLinearMap ∘ₗ
            (TensorProduct.lid k A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).rTensor A := by
        apply TensorProduct.ext'; intro a₁ a₂
        have hx1a : x₁ (listProdHom (k := k) C g L₁ a₁) = Coalgebra.counit (R := k) a₁ :=
          AlgHom.congr_fun hx₁ a₁
        simp only [ev, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          Algebra.ofId_apply, hx1a, Algebra.smul_def, map_mul, AlgHom.commutes]
      have hstep := LinearMap.congr_fun hmap (Coalgebra.comul (R := k) b)
      have hcounit : (TensorProduct.lid k A)
          ((Coalgebra.counit (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) b)) = b := by
        rw [← LinearMap.comp_apply, Coalgebra.rTensor_counit_comp_comul]
        simp [TensorProduct.lid_tmul]
      exact hstep.trans (by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]; exact congrArg _ hcounit)
    change listProdHom (k := k) C g L₂ a = 0
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply, show listProdHom (k := k) C g (L₁ ++ L₂) a = 0 from ha,
      map_zero, map_zero]
  -- By maximality of `L₀`, `I (L₀ ++ L) = I L₀` for EVERY `L`!
  have hI_eq_append : ∀ L, I (L₀ ++ L) = I L₀ := by
    intro L
    have hle : I (L₀ ++ L) ≤ I L₀ := hI_append_left L₀ L
    have : (I (L₀ ++ L)).IsPrime := hIprime (L₀ ++ L)
    have : IsDomain (A ⧸ I (L₀ ++ L)) := Ideal.Quotient.isDomain (I (L₀ ++ L))
    let Jbar : Ideal (A ⧸ I (L₀ ++ L)) := Ideal.map (Ideal.Quotient.mk (I (L₀ ++ L))) (I L₀)
    have heq_quot : ((A ⧸ I (L₀ ++ L)) ⧸ Jbar) ≃+* (A ⧸ I L₀) :=
      DoubleQuot.quotQuotEquivQuotOfLE hle
    have hJbar_ntop : Jbar ≠ ⊤ := by
      intro htop
      have : Subsingleton ((A ⧸ I (L₀ ++ L)) ⧸ Jbar) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      have hnt : Nontrivial (A ⧸ I L₀) := Ideal.Quotient.nontrivial_iff.mpr (hIprime L₀).ne_top
      exact @false_of_nontrivial_of_subsingleton (A ⧸ I L₀) hnt heq_quot.surjective.subsingleton
    have hdim_eq : algDim ((A ⧸ I (L₀ ++ L)) ⧸ Jbar) = algDim (A ⧸ I (L₀ ++ L)) := by
      rw [algDim_eq_of_ringEquiv heq_quot]
      apply le_antisymm
      · rw [← algDim_eq_of_ringEquiv heq_quot]
        exact algDim_quotient_le (k := k) Jbar hJbar_ntop
      · exact hL₀max (L₀ ++ L)
    have hJbar_bot : Jbar = ⊥ := eq_bot_of_algDim_quotient_eq (k := k) hJbar_ntop hdim_eq
    apply le_antisymm hle
    intro a ha
    have h0 : Ideal.Quotient.mk (I (L₀ ++ L)) a ∈ Jbar := Ideal.mem_map_of_mem _ ha
    rw [hJbar_bot, Ideal.mem_bot] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  -- Let `P := I L₀`. Show `P` is a prime Hopf ideal!
  let P : Ideal A := I L₀
  have : P.IsPrime := hIprime L₀
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType k (listTensor (k := k) C L₀) := listTensor_finiteType (k := k) C L₀
  have : IsDomain (listTensor (k := k) C L₀) := listTensor_isDomain (k := k) C L₀
  -- (a) `P` is a Hopf ideal
  have hP_hopf : P.IsHopfIdeal k := by
    have hcounit : ∀ ⦃x : A⦄, x ∈ P → Coalgebra.counit (R := k) x = 0 := by
      intro x hx
      obtain ⟨x₀, hx₀⟩ := listProdHom_exists_one (k := k) C g h1 L₀
      have := AlgHom.congr_fun hx₀ x
      change x₀ (listProdHom (k := k) C g L₀ x) = Coalgebra.counit (R := k) x at this
      rw [show listProdHom (k := k) C g L₀ x = 0 from hx, map_zero] at this
      exact this.symm
    have hcomul : ∀ ⦃x : A⦄, x ∈ P →
        TensorProduct.map (P.restrictScalars k).mkQ (P.restrictScalars k).mkQ
          (Coalgebra.comul (R := k) x) = 0 := by
      intro x hx
      let mkP : A →ₗ[k] (A ⧸ P) := (Ideal.Quotient.mkₐ k P).toLinearMap
      change TensorProduct.map mkP mkP (Coalgebra.comul (R := k) x) = 0
      let liftL : (A ⧸ P) →ₗ[k] listTensor (k := k) C L₀ :=
        (Ideal.Quotient.liftₐ P (listProdHom (k := k) C g L₀) (fun _ h => h)).toLinearMap
      have hlift_inj : Function.Injective liftL := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
      have hmap_inj : Function.Injective (TensorProduct.map liftL liftL) := by
        have h1 : TensorProduct.map liftL liftL =
            liftL.rTensor (listTensor (k := k) C L₀) ∘ₗ liftL.lTensor (A ⧸ P) := by
          apply TensorProduct.ext'; intro a b; rfl
        rw [h1]
        exact (Module.Flat.rTensor_preserves_injective_linearMap _ hlift_inj).comp
          (Module.Flat.lTensor_preserves_injective_linearMap _ hlift_inj)
      apply hmap_inj
      rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have hcomp : liftL ∘ₗ mkP = (listProdHom (k := k) C g L₀).toLinearMap := by ext a; rfl
      rw [hcomp]
      have hx2 : x ∈ I (L₀ ++ L₀) := by rw [hI_eq_append L₀]; exact hx
      have h2 := AlgHom.congr_fun (listProdHom_append (k := k) C g L₀ L₀) x
      change (listTensorAppendEquiv (k := k) C L₀ L₀) (listProdHom (k := k) C g (L₀ ++ L₀) x) =
        TensorProduct.map (listProdHom (k := k) C g L₀).toLinearMap
          (listProdHom (k := k) C g L₀).toLinearMap (Coalgebra.comul (R := k) x) at h2
      rw [show listProdHom (k := k) C g (L₀ ++ L₀) x = 0 from hx2, map_zero] at h2
      exact h2.symm
    have hanti : ∀ ⦃x : A⦄, x ∈ P → HopfAlgebra.antipode k x ∈ P := by
      -- For every `k`-point `y : listTensor C L₀ →ₐ[k] k`, `y ∘ listProdHom L₀ ∈ Γ` AND its inverse
      -- `(y ∘ listProdHom L₀)⁻¹` lies in `im(listProdHom (revFlip L₀))`, which kills `I (revFlip L₀)`!
      -- Since `P = I (L₀ ++ revFlip L₀) ≤ I (revFlip L₀)`, `(y ∘ listProdHom L₀)⁻¹` kills `P`!
      -- Therefore `y (listProdHom L₀ (S x)) = (y ∘ listProdHom L₀)⁻¹ x = 0` for ALL `y`!
      -- Since `listTensor C L₀` is a domain (hence reduced), `listProdHom L₀ (S x) = 0`, i.e., `S x ∈ P`!
      have hinv_mem : ∀ (L : List (Idx ⊕ Idx)) (y : listTensor (k := k) C L →ₐ[k] k),
          ∃ z : listTensor (k := k) C (revFlip L) →ₐ[k] k,
            WithConv.toConv (z.comp (listProdHom (k := k) C g (revFlip L))) =
              (WithConv.toConv (y.comp (listProdHom (k := k) C g L)))⁻¹ := by
        intro L
        induction L with
        | nil =>
          intro y
          refine ⟨AlgHom.id k k, ?_⟩
          have hy : WithConv.toConv (y.comp (listProdHom (k := k) C g [])) = 1 := by
            apply WithConv.ofConv_injective; ext a
            change y (algebraMap k (listTensor (k := k) C []) (Coalgebra.counit (R := k) a)) = _
            rw [y.commutes]; rfl
          rw [hy, inv_one]
          apply WithConv.ofConv_injective; ext a; rfl
        | cons j L ih =>
          intro y
          let y₁ : C j →ₐ[k] k := y.comp Algebra.TensorProduct.includeLeft
          let y₂ : listTensor (k := k) C L →ₐ[k] k := y.comp Algebra.TensorProduct.includeRight
          obtain ⟨z₂, hz₂⟩ := ih y₂
          -- For `[Sum.swap j]`, `y₁` gives `(y₁ ∘ g j)⁻¹`!
          let y₁_swap : C (Sum.swap j) →ₐ[k] k := by
            cases j with
            | inl i => exact y₁
            | inr i => exact y₁
          have hy₁_inv : WithConv.toConv (y₁_swap.comp (g (Sum.swap j))) =
              (WithConv.toConv (y₁.comp (g j)))⁻¹ := by
            cases j with
            | inl i => rfl
            | inr i =>
              apply WithConv.ofConv_injective
              change y₁.comp (f i) = (y₁.comp ((f i).comp (HopfAlgebra.antipodeAlgHom k A))).comp
                (HopfAlgebra.antipodeAlgHom k A)
              rw [AlgHom.comp_assoc, AlgHom.comp_assoc, antipodeAlgHom_comp_antipodeAlgHom,
                AlgHom.comp_id]
          let z₁ : listTensor (k := k) C [Sum.swap j] →ₐ[k] k :=
            (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map y₁_swap (AlgHom.id k k))
          have hz₁ : WithConv.toConv (z₁.comp (listProdHom (k := k) C g [Sum.swap j])) =
              (WithConv.toConv (y₁.comp (g j)))⁻¹ := by
            rw [← hy₁_inv]
            apply WithConv.ofConv_injective; ext a
            have h1 : z₁.comp (listProdHom (k := k) C g [Sum.swap j]) =
                (WithConv.toConv (y₁_swap.comp (g (Sum.swap j))) * 1).ofConv := by
              ext b
              have hcomp : z₁.comp (Algebra.TensorProduct.map (g (Sum.swap j))
                    (Bialgebra.counitAlgHom k A)) =
                  (Algebra.TensorProduct.lmul' k).comp
                    (Algebra.TensorProduct.map (y₁_swap.comp (g (Sum.swap j)))
                      (Bialgebra.counitAlgHom k A)) := by
                apply AlgHom.toLinearMap_injective; apply TensorProduct.ext'; intro a₁ a₂
                change (Algebra.TensorProduct.lmul' k)
                      ((Algebra.TensorProduct.map y₁_swap (AlgHom.id k k))
                        ((g (Sum.swap j) a₁) ⊗ₜ[k] (Bialgebra.counitAlgHom k A a₂))) =
                    y₁_swap (g (Sum.swap j) a₁) * Bialgebra.counitAlgHom k A a₂
                simp
              exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) b)
            rw [h1, mul_one]
          let z : listTensor (k := k) C (revFlip L ++ [Sum.swap j]) →ₐ[k] k :=
            ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map z₂ z₁)).comp
              (listTensorAppendEquiv (k := k) C (revFlip L) [Sum.swap j]).toAlgHom
          refine ⟨z, ?_⟩
          have hy_eq : WithConv.toConv (y.comp (listProdHom (k := k) C g (j :: L))) =
              WithConv.toConv (y₁.comp (g j)) * WithConv.toConv (y₂.comp (listProdHom (k := k) C g L)) := by
            have hy_lift : y = (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map y₁ y₂) := by
              apply Algebra.TensorProduct.ext <;> ext b <;> simp [y₁, y₂] <;> rfl
            apply WithConv.ofConv_injective; ext a
            change y (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g L)
              (Coalgebra.comul (R := k) a)) = _
            rw [hy_lift]
            have hcomp : ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map y₁ y₂)).comp
                  (Algebra.TensorProduct.map (g j) (listProdHom (k := k) C g L)) =
                (Algebra.TensorProduct.lmul' k).comp
                  (Algebra.TensorProduct.map (y₁.comp (g j)) (y₂.comp (listProdHom (k := k) C g L))) := by
              apply Algebra.TensorProduct.ext <;> ext b <;> simp
            exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
          have hz_eq : WithConv.toConv (z.comp (listProdHom (k := k) C g (revFlip L ++ [Sum.swap j]))) =
              WithConv.toConv (z₂.comp (listProdHom (k := k) C g (revFlip L))) *
                WithConv.toConv (z₁.comp (listProdHom (k := k) C g [Sum.swap j])) := by
            apply WithConv.ofConv_injective
            rw [show z.comp (listProdHom (k := k) C g (revFlip L ++ [Sum.swap j])) =
              ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map z₂ z₁)).comp
                ((listTensorAppendEquiv (k := k) C (revFlip L) [Sum.swap j]).toAlgHom.comp
                  (listProdHom (k := k) C g (revFlip L ++ [Sum.swap j]))) from rfl,
              listProdHom_append]
            ext a
            have hcomp : ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map z₂ z₁)).comp
                  (Algebra.TensorProduct.map (listProdHom (k := k) C g (revFlip L))
                    (listProdHom (k := k) C g [Sum.swap j])) =
                (Algebra.TensorProduct.lmul' k).comp
                  (Algebra.TensorProduct.map (z₂.comp (listProdHom (k := k) C g (revFlip L)))
                    (z₁.comp (listProdHom (k := k) C g [Sum.swap j]))) := by
              apply Algebra.TensorProduct.ext <;> ext b <;> simp
            exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
          change WithConv.toConv (z.comp (listProdHom (k := k) C g (revFlip L ++ [Sum.swap j]))) = _
          rw [hz_eq, hz₂, hz₁, hy_eq, mul_inv_rev]
      intro x hx
      change listProdHom (k := k) C g L₀ (HopfAlgebra.antipode k x) = 0
      by_contra hne
      obtain ⟨y, hy⟩ := exists_algHom_ne_zero_of_isReduced (k := k)
        (A := listTensor (k := k) C L₀) hne
      obtain ⟨z, hz⟩ := hinv_mem L₀ y
      have hP_le : P ≤ I (revFlip L₀) := by
        rw [show P = I (L₀ ++ revFlip L₀) from (hI_eq_append (revFlip L₀)).symm]
        exact hI_append_right L₀ (revFlip L₀)
      have hzx : z (listProdHom (k := k) C g (revFlip L₀) x) = 0 := by
        rw [show listProdHom (k := k) C g (revFlip L₀) x = 0 from hP_le hx, map_zero]
      have hval : (WithConv.toConv (y.comp (listProdHom (k := k) C g L₀)))⁻¹.ofConv x =
          y (listProdHom (k := k) C g L₀ (HopfAlgebra.antipode k x)) := rfl
      rw [← hval, ← hz] at hy
      exact hy hzx
    exact { counit_eq_zero := hcounit, map_mkQ_comul_eq_zero := hcomul, antipode_mem := hanti }
  -- (b) Show `P = vanishingIdeal k A Γ` and every `k`-point of `Spec (A ⧸ P)` lies in `Γ`!
  let liftL₀ : (A ⧸ P) →ₐ[k] listTensor (k := k) C L₀ :=
    Ideal.Quotient.liftₐ P (listProdHom (k := k) C g L₀) (fun _ h => h)
  have hliftL₀_inj : Function.Injective liftL₀ := by
    intro z₁ z₂ h
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    apply Ideal.Quotient.eq.mpr
    change listProdHom (k := k) C g L₀ (a₁ - a₂) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  obtain ⟨u, hune, hu⟩ := exists_basicOpen_subset_range_algHom liftL₀ hliftL₀_inj
  have hmem_of_killP : ∀ h : WithConv (A →ₐ[k] k), (∀ a ∈ P, h.ofConv a = 0) → h ∈ Γ := by
    intro h hh
    let hBar : WithConv ((A ⧸ P) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ P h.ofConv hh)
    obtain ⟨w₁, w₂, hw₁, hw₂, hmul⟩ := mul_basicOpen_eq_univ hune hune hBar
    obtain ⟨x₁, hx₁⟩ := hu w₁.ofConv hw₁
    obtain ⟨x₂, hx₂⟩ := hu w₂.ofConv hw₂
    have h1 : WithConv.toConv (x₁.comp (listProdHom (k := k) C g L₀)) ∈ Γ :=
      listProdHom_eval_mem_closure C g Γ hΓ L₀ x₁
    have h2 : WithConv.toConv (x₂.comp (listProdHom (k := k) C g L₀)) ∈ Γ :=
      listProdHom_eval_mem_closure C g Γ hΓ L₀ x₂
    have heq : WithConv.toConv (x₁.comp (listProdHom (k := k) C g L₀)) *
        WithConv.toConv (x₂.comp (listProdHom (k := k) C g L₀)) = h := by
      apply WithConv.ofConv_injective
      have hx1' : x₁.comp (listProdHom (k := k) C g L₀) = w₁.ofConv.comp (Ideal.Quotient.mkₐ k P) := by
        ext a; exact AlgHom.congr_fun hx₁ (Ideal.Quotient.mk P a)
      have hx2' : x₂.comp (listProdHom (k := k) C g L₀) = w₂.ofConv.comp (Ideal.Quotient.mkₐ k P) := by
        ext a; exact AlgHom.congr_fun hx₂ (Ideal.Quotient.mk P a)
      have hmk : (WithConv.toConv (w₁.ofConv.comp (Ideal.Quotient.mkₐ k P)) *
          WithConv.toConv (w₂.ofConv.comp (Ideal.Quotient.mkₐ k P))).ofConv =
          (w₁ * w₂).ofConv.comp (Ideal.Quotient.mkₐ k P) := by
        ext a
        let mkP : A →ₐc[k] (A ⧸ P) := Bialgebra.Quotient.mkBialgHom P
        have hcom : Coalgebra.comul (R := k) (mkP a) =
            TensorProduct.map mkP.toLinearMap mkP.toLinearMap (Coalgebra.comul (R := k) a) :=
          (LinearMap.congr_fun mkP.map_comp_comul a).symm
        change (Algebra.TensorProduct.lmul' k)
          (Algebra.TensorProduct.map (w₁.ofConv.comp (Ideal.Quotient.mkₐ k P))
            (w₂.ofConv.comp (Ideal.Quotient.mkₐ k P)) (Coalgebra.comul (R := k) a)) =
          (Algebra.TensorProduct.lmul' k)
            (Algebra.TensorProduct.map w₁.ofConv w₂.ofConv (Coalgebra.comul (R := k) (mkP a)))
        rw [hcom]
        have hmap : (Algebra.TensorProduct.map w₁.ofConv w₂.ofConv).toLinearMap ∘ₗ
              TensorProduct.map mkP.toLinearMap mkP.toLinearMap =
            (Algebra.TensorProduct.map (w₁.ofConv.comp (Ideal.Quotient.mkₐ k P))
              (w₂.ofConv.comp (Ideal.Quotient.mkₐ k P))).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        exact congrArg (Algebra.TensorProduct.lmul' k)
          (LinearMap.congr_fun hmap (Coalgebra.comul (R := k) a)).symm
      rw [show (WithConv.toConv (x₁.comp (listProdHom (k := k) C g L₀)) *
          WithConv.toConv (x₂.comp (listProdHom (k := k) C g L₀))).ofConv =
          (WithConv.toConv (w₁.ofConv.comp (Ideal.Quotient.mkₐ k P)) *
            WithConv.toConv (w₂.ofConv.comp (Ideal.Quotient.mkₐ k P))).ofConv by
        rw [hx1', hx2'], hmk, hmul]
      ext a; rfl
    rw [← heq]
    exact Γ.mul_mem h1 h2
  have hP_eq : vanishingIdeal k A Γ = P := by
    apply le_antisymm
    · intro a ha
      change listProdHom (k := k) C g L₀ a = 0
      by_contra hne
      obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_isReduced (k := k)
        (A := listTensor (k := k) C L₀) hne
      exact hx (ha _ (listProdHom_eval_mem_closure C g Γ hΓ L₀ x))
    · intro a ha h hh
      -- Every element of `Γ` kills `P` because `Spec (A ⧸ P)` is a subgroup scheme containing all generators!
      have hgen : ∀ x ∈ {q : WithConv (A →ₐ[k] k) | ∃ (i : Idx) (y : B i →ₐ[k] k),
          q = WithConv.toConv (y.comp (f i))},
          affinePointsEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A P).pointsSubgroup (baseSpec k) := by
        rintro _ ⟨i, y, rfl⟩
        rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
        intro b hb
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv _)).ofConv) b = 0
        rw [MulEquiv.symm_apply_apply]
        have hPle : P ≤ I [Sum.inl i] := by
          rw [show P = I (L₀ ++ [Sum.inl i]) from (hI_eq_append [Sum.inl i]).symm]
          exact hI_append_right L₀ [Sum.inl i]
        have hfb : f i b = 0 := by
          have h1 : listProdHom (k := k) C g [Sum.inl i] b = 0 := hPle hb
          have h2 : (TensorProduct.rid k (B i)).toLinearMap ∘ₗ
              (listProdHom (k := k) C g [Sum.inl i]).toLinearMap = (f i).toLinearMap := by
            ext c
            have hc := LinearMap.congr_fun (regularComodule k A).counit c
            change (TensorProduct.rid k A)
              ((Coalgebra.counit (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) c)) = c at hc
            have hmap : (TensorProduct.rid k (B i)).toLinearMap ∘ₗ
                  TensorProduct.map (f i).toLinearMap (Coalgebra.counit (R := k) (A := A)) =
                (f i).toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
                  (Coalgebra.counit (R := k) (A := A)).lTensor A := by
              apply TensorProduct.ext'; intro a₁ a₂
              simp [TensorProduct.rid_tmul]
            have hstep := LinearMap.congr_fun hmap (Coalgebra.comul (R := k) c)
            exact hstep.trans (by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]; exact congrArg _ hc)
          have h2b : (TensorProduct.rid k (B i)) (listProdHom (k := k) C g [Sum.inl i] b) = f i b :=
            LinearMap.congr_fun h2 b
          rw [← h2b]
          exact (congrArg (TensorProduct.rid k (B i)) h1).trans (map_zero _)
        change y (f i b) = 0
        rw [hfb, map_zero]
      have hΓle : Γ ≤ ((ClosedSubgroupScheme.ofHopfIdeal k A P).pointsSubgroup (baseSpec k)).comap
          (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom := by
        change Subgroup.closure _ ≤ _
        exact (Subgroup.closure_le _).mpr hgen
      have hmem := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff P _).mp (hΓle hh) a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv h)).ofConv) a = 0 at hmem
      rwa [MulEquiv.symm_apply_apply] at hmem
  refine ⟨?_, ?_⟩
  · rw [hP_eq]; infer_instance
  · intro h hh
    apply hmem_of_killP h
    intro a ha
    have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff
      (vanishingIdeal k A Γ) _).mp hh a (hP_eq ▸ ha)
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv h)).ofConv) a = 0 at h1
    rwa [MulEquiv.symm_apply_apply] at h1

end GenerationByIrreducibles

/-! ### 2. Generic Freeness, Fiber Dimension Theorem, and Group Homomorphism Dimension Formula -/

section FiberDimension

/-- **Generic Freeness Lemma (for integral domains)**: if `R ↪ A` is a finite injective extension
of integral domains (`[Module.Finite R A]`), then there exists `t : R`, `t ≠ 0`, such that
`Localization.Away (algebraMap R A t)` is a free `Localization.Away t`-module with a finite
nonempty basis. -/
private lemma exists_free_basis_localization {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Module.Finite R A] :
    ∃ (t : R) (_ : t ≠ 0) (n : ℕ) (_ : 0 < n),
      letI : Algebra (Localization.Away t) (Localization.Away (algebraMap R A t)) :=
        (IsLocalization.Away.lift t
          (g := (algebraMap A (Localization.Away (algebraMap R A t))).comp (algebraMap R A))
          (IsLocalization.Away.algebraMap_isUnit (algebraMap R A t))).toAlgebra
      Nonempty (Module.Basis (Fin n) (Localization.Away t)
        (Localization.Away (algebraMap R A t))) := by
  classical
  obtain ⟨W₀, hW₀⟩ := Module.Finite.fg_top (R := R) (M := A)
  let W : Finset A := insert 1 W₀
  have hWspan : Submodule.span R (W : Set A) = ⊤ := by
    rw [eq_top_iff, ← hW₀]
    exact Submodule.span_mono (Finset.subset_insert 1 W₀)
  -- Pick a subset `S₀ ⊆ W` of maximum cardinality among `R`-linearly independent subsets of `W`
  let indepSet : Finset (Finset A) :=
    W.powerset.filter fun S => LinearIndependent R (fun x : S => (x : A))
  have h1_mem : ({1} : Finset A) ∈ indepSet := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 1 W₀), ?_⟩
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h1eq : (i : A) = 1 := Finset.mem_singleton.mp i.2
    have hseq : s = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun _ => Subtype.ext ((Finset.mem_singleton.mp j.2).trans h1eq.symm),
        fun h => h ▸ hi⟩
    rw [hseq, Finset.sum_singleton, h1eq, Algebra.smul_def, mul_one] at hsum
    exact FaithfulSMul.algebraMap_injective R A (hsum.trans (map_zero _).symm)
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := indepSet.exists_max_image Finset.card ⟨{1}, h1_mem⟩
  have hS₀sub : S₀ ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀mem).1
  have hS₀indep : LinearIndependent R (fun x : S₀ => (x : A)) := (Finset.mem_filter.mp hS₀mem).2
  have hS₀pos : 0 < S₀.card := by
    have h := hS₀max {1} h1_mem
    rw [Finset.card_singleton] at h
    omega
  -- For every `w ∈ W \ S₀`, `insert w S₀` is linearly dependent, giving `c_w ≠ 0` with `c_w • w ∈ span R S₀`
  have hdep : ∀ w ∈ W \ S₀, ∃ c : R, c ≠ 0 ∧ c • w ∈ Submodule.span R (S₀ : Set A) := by
    intro w hw
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
    have hwNot : w ∉ S₀ := (Finset.mem_sdiff.mp hw).2
    have hnot_indep : ¬ LinearIndependent R (fun x : (insert w S₀ : Finset A) => (x : A)) := by
      intro hind
      have hmem : insert w S₀ ∈ indepSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hwW hS₀sub), hind⟩
      have hle := hS₀max (insert w S₀) hmem
      rw [Finset.card_insert_of_notMem hwNot] at hle
      omega
    rw [linearIndependent_iff'] at hnot_indep
    push Not at hnot_indep
    obtain ⟨s, g, hsum, j₀, hj₀s, hgj₀⟩ := hnot_indep
    let w' : {x // x ∈ insert w S₀} := ⟨w, Finset.mem_insert_self w S₀⟩
    have hw'_in_s : w' ∈ s ∧ g w' ≠ 0 := by
      by_contra hnot
      -- If `w' ∉ s` or `g w' = 0`, then restricting `s.erase w'` gives a nontrivial relation on `S₀`!
      let s' : Finset S₀ := (s.erase w').attach.image fun x =>
        ⟨x.1.1, by
          rcases Finset.mem_insert.mp x.1.2 with heq | hmem
          · exact absurd (Subtype.ext heq) (Finset.ne_of_mem_erase x.2)
          · exact hmem⟩
      let g' : S₀ → R := fun u => g ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      have hsum' : ∑ u ∈ s', g' u • (u : A) = 0 := by
        rw [Finset.sum_image (by
          rintro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ hEq
          dsimp only at hEq
          have hval : x₁.1 = x₂.1 := congrArg (fun u : ↥S₀ => (u : A)) hEq
          exact Subtype.ext (Subtype.ext hval))]
        have h1 : ∑ x ∈ (s.erase w').attach,
            g' ⟨x.1.1, by
              rcases Finset.mem_insert.mp x.1.2 with heq | hmem
              · exact absurd (Subtype.ext heq) (Finset.ne_of_mem_erase x.2)
              · exact hmem⟩ • x.1.1 =
            ∑ x ∈ s.erase w', g x • (x : A) := by
          rw [← Finset.sum_attach (s.erase w') (fun x => g x • (x : A))]
        rw [h1]
        by_cases hw's : w' ∈ s
        · have hgw0 : g w' = 0 := by
            by_contra hne; exact hnot ⟨hw's, hne⟩
          have := Finset.add_sum_erase s (fun x => g x • (x : A)) hw's
          rw [hgw0, zero_smul, zero_add] at this
          exact this.trans hsum
        · rw [Finset.erase_eq_of_notMem hw's]; exact hsum
      have hj₀ne : j₀ ≠ w' := by
        intro hEq; subst hEq
        exact hnot ⟨hj₀s, hgj₀⟩
      have hj₀mem : j₀.1 ∈ S₀ := by
        rcases Finset.mem_insert.mp j₀.2 with heq | hmem
        · exact absurd (Subtype.ext heq) hj₀ne
        · exact hmem
      have hj₀in : (⟨j₀.1, hj₀mem⟩ : S₀) ∈ s' := by
        refine Finset.mem_image.mpr ⟨⟨j₀, Finset.mem_erase.mpr ⟨hj₀ne, hj₀s⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      exact hgj₀ ((linearIndependent_iff'.mp hS₀indep) s' g' hsum' ⟨j₀.1, hj₀mem⟩ hj₀in)
    refine ⟨g w', hw'_in_s.2, ?_⟩
    have hsplit := Finset.add_sum_erase s (fun x => g x • (x : A)) hw'_in_s.1
    rw [hsum] at hsplit
    have hgw : g w' • w = - ∑ x ∈ s.erase w', g x • (x : A) := eq_neg_of_add_eq_zero_left hsplit
    rw [hgw]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => ?_)
    have hxS₀ : x.1 ∈ S₀ := by
      rcases Finset.mem_insert.mp x.2 with heq | hmem
      · exact absurd (Subtype.ext heq) (Finset.ne_of_mem_erase hx)
      · exact hmem
    exact Submodule.smul_mem _ _ (Submodule.subset_span hxS₀)
  choose cw hcw using hdep
  let t : R := ∏ w ∈ (W \ S₀).attach, cw w.1 w.2
  have ht_ne : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => (hcw w.1 w.2).1
  have ht_span : ∀ w ∈ W, t • w ∈ Submodule.span R (S₀ : Set A) := by
    intro w hw
    by_cases hwS : w ∈ S₀
    · exact Submodule.smul_mem _ t (Submodule.subset_span hwS)
    · have hws : w ∈ W \ S₀ := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
      have hdvd : cw w hws ∣ t :=
        Finset.dvd_prod_of_mem (fun x : {x // x ∈ W \ S₀} => cw x.1 x.2) (Finset.mem_attach _ ⟨w, hws⟩)
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, mul_comm, mul_smul]
      exact Submodule.smul_mem _ r (hcw w hws).2
  -- Show `S₀` gives a basis of `A_t := Localization.Away (algebraMap R A t)` over `R_t := Localization.Away t`!
  let φ : Localization.Away t →+* Localization.Away (algebraMap R A t) :=
    IsLocalization.Away.lift t
      (g := (algebraMap A (Localization.Away (algebraMap R A t))).comp (algebraMap R A))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap R A t))
  let : Algebra (Localization.Away t) (Localization.Away (algebraMap R A t)) := φ.toAlgebra
  have hφ_eq : ∀ r : R, φ (algebraMap R (Localization.Away t) r) =
      algebraMap A (Localization.Away (algebraMap R A t)) (algebraMap R A r) :=
    fun r => IsLocalization.Away.lift_eq t
      (g := (algebraMap A (Localization.Away (algebraMap R A t))).comp (algebraMap R A))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap R A t)) r
  have hφ_mk' : ∀ (r : R) (s : Submonoid.powers t) (m : ℕ), t ^ m = s.1 →
      φ (IsLocalization.mk' (Localization.Away t) r s) =
      IsLocalization.mk' (Localization.Away (algebraMap R A t)) (algebraMap R A r)
        (⟨(algebraMap R A t) ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers (algebraMap R A t)) := by
    intro r s m hm
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    have h1 : φ (IsLocalization.mk' (Localization.Away t) r s) *
        φ (algebraMap R (Localization.Away t) s.1) = φ (algebraMap R (Localization.Away t) r) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [hφ_eq, hφ_eq, ← hm, map_pow] at h1
    exact h1
  let eS : Fin S₀.card ≃ S₀ := S₀.equivFin.symm
  let v : Fin S₀.card → Localization.Away (algebraMap R A t) :=
    fun i => algebraMap A (Localization.Away (algebraMap R A t)) (eS i).1
  have hv_indep : LinearIndependent (Localization.Away t) v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    -- Clear denominators of `g j` (`j ∈ s`) in `Localization.Away t`
    have hex : ∀ j : Fin S₀.card, ∃ (r : R) (m : ℕ),
        g j = IsLocalization.mk' (Localization.Away t) r (⟨t ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers t) := by
      intro j
      obtain ⟨r, u, hru⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) (g j)
      obtain ⟨m, hm⟩ := u.2
      refine ⟨r, m, ?_⟩
      rw [← hru]
      congr 1; exact Subtype.ext hm.symm
    choose r m hgm using hex
    let M : ℕ := s.sup m
    have hmul_sum : ∑ j ∈ s, algebraMap A (Localization.Away (algebraMap R A t))
        ((t ^ (M - m j) * r j) • (eS j).1) = 0 := by
      have h1 := congrArg (algebraMap A (Localization.Away (algebraMap R A t))
        (algebraMap R A (t ^ M)) * ·) hsum
      rw [mul_zero, Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : m j ≤ M := Finset.le_sup hj
      have hgj : φ (g j) * algebraMap A (Localization.Away (algebraMap R A t))
          (algebraMap R A (t ^ M)) =
          algebraMap A (Localization.Away (algebraMap R A t))
            (algebraMap R A (t ^ (M - m j) * r j)) := by
        rw [hgm j, hφ_mk' (r j) _ (m j) rfl]
        have hsplit : t ^ M = t ^ (M - m j) * t ^ (m j) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hspec : IsLocalization.mk' (Localization.Away (algebraMap R A t)) (algebraMap R A (r j))
              (⟨(algebraMap R A t) ^ m j, ⟨m j, rfl⟩⟩ : Submonoid.powers (algebraMap R A t)) *
            algebraMap A (Localization.Away (algebraMap R A t)) ((algebraMap R A t) ^ m j) =
            algebraMap A (Localization.Away (algebraMap R A t)) (algebraMap R A (r j)) :=
          IsLocalization.mk'_spec _ _ _
        have hpow : algebraMap A (Localization.Away (algebraMap R A t)) (algebraMap R A (t ^ M)) =
            algebraMap A (Localization.Away (algebraMap R A t)) ((algebraMap R A t) ^ m j) *
            algebraMap A (Localization.Away (algebraMap R A t)) (algebraMap R A (t ^ (M - m j))) := by
          rw [hsplit, mul_comm (t ^ (M - m j)), map_mul, map_mul, map_pow]
        rw [hpow, ← mul_assoc, hspec, ← map_mul, ← map_mul, mul_comm]
      change algebraMap A _ ((t ^ (M - m j) * r j) • (eS j).1) =
        algebraMap A _ (algebraMap R A (t ^ M)) * (φ (g j) * v j)
      rw [Algebra.smul_def, map_mul, ← hgj, mul_comm (φ (g j)), mul_assoc]
    rw [← map_sum] at hmul_sum
    have hAt_ne : algebraMap R A t ≠ 0 := fun h0 =>
      ht_ne (FaithfulSMul.algebraMap_injective R A (h0.trans (map_zero _).symm))
    have hinjLoc : Function.Injective (algebraMap A (Localization.Away (algebraMap R A t))) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hAt_ne))
    have hsumA : ∑ j ∈ s, (t ^ (M - m j) * r j) • (eS j).1 = 0 :=
      hinjLoc (hmul_sum.trans (map_zero _).symm)
    have hcoeff0 : t ^ (M - m i) * r i = 0 := by
      have hind := linearIndependent_iff'.mp (hS₀indep.comp eS eS.injective) s
        (fun j => t ^ (M - m j) * r j) hsumA i hi
      exact hind
    have hri0 : r i = 0 := (mul_eq_zero.mp hcoeff0).resolve_left (pow_ne_zero _ ht_ne)
    rw [hgm i, hri0, IsLocalization.mk'_zero]
  have hv_span : Submodule.span (Localization.Away t) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    -- First show `algebraMap A A_t (t • a) ∈ span R_t (range v)` for every `a : A`
    have ht_all : ∀ a : A, algebraMap A (Localization.Away (algebraMap R A t)) (t • a) ∈
        Submodule.span (Localization.Away t) (Set.range v) := by
      intro a
      have haW : a ∈ Submodule.span R (W : Set A) := by rw [hWspan]; trivial
      have hta : t • a ∈ Submodule.span R (S₀ : Set A) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ haW
        · intro w hw; exact ht_span w hw
        · simp
        · intro x y _ _ hx hy; rw [smul_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [smul_comm]; exact Submodule.smul_mem _ c hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hta
      · intro u hu
        exact Submodule.subset_span ⟨eS.symm ⟨u, hu⟩, by simp [v]⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [Algebra.smul_def, map_mul, ← hφ_eq c]
        exact Submodule.smul_mem _ (algebraMap R (Localization.Away t) c) hx
    obtain ⟨a, u, hzu⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap R A t)) z
    obtain ⟨m, hm⟩ := u.2
    change (algebraMap R A t) ^ m = u.1 at hm
    have hz_eq : z = (IsLocalization.mk' (Localization.Away t) 1
        (⟨t ^ (m + 1), ⟨m + 1, rfl⟩⟩ : Submonoid.powers t)) •
        algebraMap A (Localization.Away (algebraMap R A t)) (t • a) := by
      rw [← hzu]
      change IsLocalization.mk' _ a u =
        φ (IsLocalization.mk' (Localization.Away t) 1
          (⟨t ^ (m + 1), ⟨m + 1, rfl⟩⟩ : Submonoid.powers t)) *
        algebraMap A _ (t • a)
      rw [hφ_mk' 1 _ (m + 1) rfl]
      symm
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      have hspec : IsLocalization.mk' (Localization.Away (algebraMap R A t)) (algebraMap R A 1)
            (⟨(algebraMap R A t) ^ (m + 1), ⟨m + 1, rfl⟩⟩ : Submonoid.powers (algebraMap R A t)) *
          algebraMap A (Localization.Away (algebraMap R A t)) ((algebraMap R A t) ^ (m + 1)) =
          algebraMap A (Localization.Away (algebraMap R A t)) (algebraMap R A 1) :=
        IsLocalization.mk'_spec _ _ _
      have hrearr : algebraMap A (Localization.Away (algebraMap R A t)) (t • a) *
          algebraMap A (Localization.Away (algebraMap R A t)) u.1 =
          algebraMap A (Localization.Away (algebraMap R A t)) ((algebraMap R A t) ^ (m + 1)) *
          algebraMap A (Localization.Away (algebraMap R A t)) a := by
        rw [Algebra.smul_def, map_mul, ← hm, pow_succ', map_mul]; ring
      rw [mul_assoc, hrearr, ← mul_assoc, hspec, map_one, map_one, one_mul]
    rw [hz_eq]
    exact Submodule.smul_mem _ _ (ht_all a)
  exact ⟨t, ht_ne, S₀.card, hS₀pos, ⟨Module.Basis.mk hv_indep hv_span.ge⟩⟩

/-- **Fiber Dimension Theorem (generic fiber)**: for an injective `k`-algebra homomorphism
`f : B →ₐ[k] A` between finitely generated integral domains over an algebraically closed field
`k`, there exists a nonzero `s : B` such that for every `k`-point `y : B →ₐ[k] k` with `y s ≠ 0`,
the fiber coordinate ring `A ⧸ (ker y).map f` is nontrivial and satisfies
`algDim A = algDim B + algDim (A ⧸ (ker y).map f)`. -/
theorem fiber_dimension_generic {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (f : B →ₐ[k] A) (hinj : Function.Injective f) :
    ∃ s : B, s ≠ 0 ∧ ∀ y : B →ₐ[k] k, y s ≠ 0 →
      let Iy : Ideal A := Ideal.map f.toRingHom (RingHom.ker y.toRingHom)
      Iy ≠ ⊤ ∧ algDim A = algDim B + algDim (A ⧸ Iy) := by
  classical
  -- Step 1: Pass to `K = FractionRing B` and `A_K = Localization (f(B \ {0}))`
  let M : Submonoid A := Submonoid.map f.toRingHom (nonZeroDivisors B)
  have hM_nzd : M ≤ nonZeroDivisors A := by
    rintro _ ⟨b, hb, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    exact nonZeroDivisors.ne_zero hb (hinj (h0.trans (map_zero f).symm))
  let K := FractionRing B
  let AK := Localization M
  have : IsDomain AK := IsLocalization.isDomain_localization hM_nzd
  let ιK : K →+* AK :=
    IsLocalization.lift (M := nonZeroDivisors B)
      (g := (algebraMap A AK).comp f.toRingHom) (fun ⟨b, hb⟩ => by
        exact IsLocalization.map_units AK (⟨f b, Submonoid.mem_map.mpr ⟨b, hb, rfl⟩⟩ : M))
  let : Algebra K AK := ιK.toAlgebra
  have hιK_eq : ∀ b : B, ιK (algebraMap B K b) = algebraMap A AK (f b) :=
    fun b => IsLocalization.lift_eq _ b
  have : IsScalarTower k K AK := IsScalarTower.of_algebraMap_eq' (by
    ext c
    change algebraMap A AK (algebraMap k A c) = ιK (algebraMap B K (algebraMap k B c))
    rw [hιK_eq, AlgHom.commutes])
  -- `AK` is finitely generated over `K`
  have hAK_ft : Algebra.FiniteType K AK := by
    obtain ⟨SA, hSA⟩ := Algebra.FiniteType.out (R := k) (A := A)
    refine ⟨⟨SA.image (algebraMap A AK), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, ⟨_, ⟨b, hb, rfl⟩⟩, hza⟩ := IsLocalization.exists_mk'_eq M z
    have ha_mem : algebraMap A AK a ∈ Algebra.adjoin K (↑(SA.image (algebraMap A AK)) : Set AK) := by
      have haA : a ∈ Algebra.adjoin k (SA : Set A) := by rw [hSA]; trivial
      have hle : Algebra.adjoin k (SA : Set A) ≤
          ((Algebra.adjoin K (↑(SA.image (algebraMap A AK)) : Set AK)).restrictScalars k).comap
            { toRingHom := algebraMap A AK
              commutes' := fun c => by
                rw [IsScalarTower.algebraMap_apply k K AK, IsScalarTower.algebraMap_apply k B K]
                change algebraMap A AK (algebraMap k A c) = ιK (algebraMap B K (algebraMap k B c))
                rw [hιK_eq, AlgHom.commutes] } := by
        rw [Algebra.adjoin_le_iff]
        intro s hs
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      exact hle haA
    have hsplit : z = ιK (IsLocalization.mk' K 1 ⟨b, hb⟩) * algebraMap A AK a := by
      rw [← hza]
      symm
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      rw [mul_assoc, mul_comm (algebraMap A AK a), ← mul_assoc]
      have h1 : ιK (IsLocalization.mk' K 1 ⟨b, hb⟩) * algebraMap A AK (f b) = 1 := by
        rw [← hιK_eq b, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
      have h2 : ιK (IsLocalization.mk' K 1 ⟨b, hb⟩) *
          algebraMap A AK (⟨f.toRingHom b, Submonoid.mem_map.mpr ⟨b, hb, rfl⟩⟩ : M).1 = 1 := h1
      rw [h2, one_mul]
    rw [hsplit]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ha_mem
  -- Step 2: Apply Noether normalization to `K → AK`
  obtain ⟨r, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg K AK
  let : Algebra (MvPolynomial (Fin r) K) AK := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin r) K) AK := hg_fin
  have hg_int : g.toRingHom.IsIntegral :=
    (Algebra.IsIntegral.of_finite (MvPolynomial (Fin r) K) AK).isIntegral
  -- Step 3: Clear denominators into a single `s₀ : B`, `s₀ ≠ 0`
  obtain ⟨SA, hSA⟩ := Algebra.FiniteType.out (R := k) (A := A)
  -- For each `i : Fin r`, write `g (X i) = a_i / f d_i`
  have hgi : ∀ i : Fin r, ∃ (a : A) (d : B) (hd : d ≠ 0),
      g (MvPolynomial.X i) =
        IsLocalization.mk' AK a (⟨f d, Submonoid.mem_map.mpr ⟨d, mem_nonZeroDivisors_of_ne_zero hd, rfl⟩⟩ : M) := by
    intro i
    obtain ⟨a, ⟨_, ⟨d, hd, rfl⟩⟩, hda⟩ := IsLocalization.exists_mk'_eq M (g (MvPolynomial.X i))
    exact ⟨a, d, nonZeroDivisors.ne_zero hd, hda.symm⟩
  choose ai di hdi_ne hgi_eq using hgi
  -- For each `a ∈ SA`, pick a monic polynomial `P a ∈ (MvPolynomial (Fin r) K)[X]` killing `a / 1`,
  -- and find a common denominator `da ∈ B \ {0}` for all coefficients of `P a`.
  have hPa : ∀ a : A, ∃ (P : Polynomial (MvPolynomial (Fin r) K)) (d : B) (hd : d ≠ 0),
      P.Monic ∧ Polynomial.eval₂ g.toRingHom (algebraMap A AK a) P = 0 ∧
      ∀ n m, ∃ c : B, ((P.coeff n).coeff m) = IsLocalization.mk' K c ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩ := by
    intro a
    obtain ⟨P, hPmon, hPeval⟩ := hg_int (algebraMap A AK a)
    -- Every `K`-coefficient `(P.coeff n).coeff m` can be written `c / d`; take finite product of denominators
    let pairs : Finset (ℕ × (Fin r →₀ ℕ)) :=
      P.support.biUnion fun n => (P.coeff n).support.image fun m => (n, m)
    have hcoeff : ∀ p : ℕ × (Fin r →₀ ℕ), ∃ (c d : B) (hd : d ≠ 0),
        (P.coeff p.1).coeff p.2 = IsLocalization.mk' K c ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩ := by
      intro p
      obtain ⟨c, ⟨d, hd⟩, hcd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) ((P.coeff p.1).coeff p.2)
      exact ⟨c, d, nonZeroDivisors.ne_zero hd, hcd.symm⟩
    choose cf df hdf_ne hcf_eq using hcoeff
    let d : B := ∏ p ∈ pairs, df p
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hdf_ne p
    refine ⟨P, d, hd_ne, hPmon, hPeval, fun n m => ?_⟩
    by_cases hmem : (n, m) ∈ pairs
    · have hdvd : df (n, m) ∣ d := Finset.dvd_prod_of_mem df hmem
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q * cf (n, m), ?_⟩
      rw [hcf_eq (n, m)]
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      have hspec : IsLocalization.mk' K (cf (n, m))
            ⟨df (n, m), mem_nonZeroDivisors_of_ne_zero (hdf_ne (n, m))⟩ *
          algebraMap B K (df (n, m)) = algebraMap B K (cf (n, m)) :=
        IsLocalization.mk'_spec _ _ _
      have hmul : algebraMap B K d = algebraMap B K (df (n, m)) * algebraMap B K q :=
        (congrArg (algebraMap B K) hq).trans (map_mul (algebraMap B K) _ _)
      change IsLocalization.mk' K (cf (n, m))
          ⟨df (n, m), mem_nonZeroDivisors_of_ne_zero (hdf_ne (n, m))⟩ *
          algebraMap B K d = algebraMap B K (q * cf (n, m))
      rw [hmul, ← mul_assoc, hspec, ← map_mul, mul_comm]
    · have h0 : (P.coeff n).coeff m = 0 := by
        by_contra hne
        have hn : n ∈ P.support := Polynomial.mem_support_iff.mpr fun hPn => by
          rw [hPn, AddMonoidAlgebra.coeff_zero] at hne; exact hne rfl
        have hm : m ∈ (P.coeff n).support := MvPolynomial.mem_support_iff.mpr hne
        exact hmem (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩)
      exact ⟨0, by rw [h0, IsLocalization.mk'_zero]⟩
  choose Pa da hda_ne hPa_mon hPa_eval hPa_coeff using hPa
  let s₀ : B := (∏ i : Fin r, di i) * (∏ a ∈ SA, da a)
  have hs₀_ne : s₀ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hdi_ne i)
      (Finset.prod_ne_zero_iff.mpr fun a _ => hda_ne a)
  have hfs₀_ne : f s₀ ≠ 0 := fun h0 => hs₀_ne (hinj (h0.trans (map_zero f).symm))
  -- Define `Bs = Localization.Away s₀` and `As = Localization.Away (f s₀)`, with `R = MvPolynomial (Fin r) Bs`
  let Bs := Localization.Away s₀
  let As := Localization.Away (f s₀)
  have : IsDomain Bs :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs₀_ne))
  have : IsDomain As :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfs₀_ne))
  let fs : Bs →+* As :=
    IsLocalization.Away.lift s₀ (g := (algebraMap A As).comp f.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (f s₀))
  let : Algebra Bs As := fs.toAlgebra
  have hfs_eq : ∀ b : B, fs (algebraMap B Bs b) = algebraMap A As (f b) :=
    fun b => IsLocalization.Away.lift_eq s₀ (g := (algebraMap A As).comp f.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (f s₀)) b
  -- Natural embeddings `Bs ↪ K` and `As ↪ AK`
  let ιBsK : Bs →+* K :=
    IsLocalization.Away.lift s₀ (g := algebraMap B K)
      (IsLocalization.map_units K ⟨s₀, mem_nonZeroDivisors_of_ne_zero hs₀_ne⟩)
  have hιBsK_eq : ∀ b : B, ιBsK (algebraMap B Bs b) = algebraMap B K b :=
    fun b => IsLocalization.Away.lift_eq s₀ (g := algebraMap B K) _ b
  let ιAsAK : As →+* AK :=
    IsLocalization.Away.lift (f s₀) (g := algebraMap A AK)
      (IsLocalization.map_units AK (⟨f s₀, Submonoid.mem_map.mpr ⟨s₀, mem_nonZeroDivisors_of_ne_zero hs₀_ne, rfl⟩⟩ : M))
  have hιAsAK_eq : ∀ a : A, ιAsAK (algebraMap A As a) = algebraMap A AK a :=
    fun a => IsLocalization.Away.lift_eq (f s₀) (g := algebraMap A AK) _ a
  have hιAsAK_inj : Function.Injective ιAsAK := by
    intro x y hxy
    obtain ⟨a₁, u₁, hx⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) x
    obtain ⟨a₂, u₂, hy⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) y
    rw [← hx, ← hy] at hxy ⊢
    have hmul : algebraMap A AK (u₂.1 * a₁) = algebraMap A AK (u₁.1 * a₂) := by
      have h1 : ιAsAK (IsLocalization.mk' As a₁ u₁) * algebraMap A AK u₁.1 = algebraMap A AK a₁ := by
        rw [← hιAsAK_eq u₁.1, ← map_mul, IsLocalization.mk'_spec, hιAsAK_eq]
      have h2 : ιAsAK (IsLocalization.mk' As a₂ u₂) * algebraMap A AK u₂.1 = algebraMap A AK a₂ := by
        rw [← hιAsAK_eq u₂.1, ← map_mul, IsLocalization.mk'_spec, hιAsAK_eq]
      rw [map_mul (algebraMap A AK), map_mul (algebraMap A AK)]
      calc algebraMap A AK u₂.1 * algebraMap A AK a₁
          = algebraMap A AK u₂.1 * (ιAsAK (IsLocalization.mk' As a₁ u₁) * algebraMap A AK u₁.1) := by
              rw [h1]
        _ = algebraMap A AK u₁.1 * (ιAsAK (IsLocalization.mk' As a₂ u₂) * algebraMap A AK u₂.1) := by
              rw [hxy]; ring
        _ = algebraMap A AK u₁.1 * algebraMap A AK a₂ := by rw [h2]
    have hinjAK : Function.Injective (algebraMap A AK) := IsLocalization.injective AK hM_nzd
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap A As) (hinjAK hmul)
  have hsq : ιAsAK.comp fs = ιK.comp ιBsK := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₀)
    apply RingHom.ext; intro b
    simp [RingHom.comp_apply, hfs_eq, hιAsAK_eq, hιBsK_eq, hιK_eq]
  -- Construct `gs : MvPolynomial (Fin r) Bs →ₐ[Bs] As` restricting `g`
  have hdi_unit : ∀ i : Fin r, IsUnit (algebraMap A As (f (di i))) := fun i => by
    have hdvd : di i ∣ s₀ := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem di (Finset.mem_univ i)) _
    obtain ⟨q, hq⟩ := hdvd
    have hu : IsUnit (algebraMap A As (f s₀)) := IsLocalization.Away.algebraMap_isUnit (f s₀)
    have hmul : algebraMap A As (f s₀) = algebraMap A As (f (di i)) * algebraMap A As (f q) :=
      (congrArg (algebraMap A As) ((congrArg f hq).trans (map_mul f _ _))).trans
        (map_mul (algebraMap A As) _ _)
    rw [hmul] at hu
    exact isUnit_of_mul_isUnit_left hu
  let gs : MvPolynomial (Fin r) Bs →ₐ[Bs] As :=
    MvPolynomial.aeval fun i => algebraMap A As (ai i) * Units.val ((hdi_unit i).unit⁻¹)
  have hgs_comm : ιAsAK.comp gs.toRingHom = g.toRingHom.comp (MvPolynomial.map ιBsK) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      dsimp only [gs]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.map_C]
      have h1 : ιAsAK (fs b) = ιK (ιBsK b) := RingHom.congr_fun hsq b
      change ιAsAK (fs b) = g (MvPolynomial.C (ιBsK b))
      rw [h1]
      exact (g.commutes (ιBsK b)).symm
    · intro i
      dsimp only [gs]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.map_X]
      rw [hgi_eq i, map_mul ιAsAK, hιAsAK_eq]
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      rw [mul_assoc, ← hιAsAK_eq (f (di i)), ← map_mul]
      have hinv : Units.val ((hdi_unit i).unit⁻¹) * algebraMap A As (f (di i)) = 1 :=
        Units.inv_mul_of_eq (hdi_unit i).unit_spec
      rw [hinv, map_one, mul_one]
  -- `gs` is injective (since `g` and `ιBsK` are injective!)
  have hιBsK_inj : Function.Injective ιBsK := by
    intro x y hxy
    obtain ⟨b₁, u₁, hx⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) x
    obtain ⟨b₂, u₂, hy⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) y
    rw [← hx, ← hy] at hxy ⊢
    have hmul : algebraMap B K (u₂.1 * b₁) = algebraMap B K (u₁.1 * b₂) := by
      have h1 : ιBsK (IsLocalization.mk' Bs b₁ u₁) * algebraMap B K u₁.1 = algebraMap B K b₁ := by
        rw [← hιBsK_eq u₁.1, ← map_mul, IsLocalization.mk'_spec, hιBsK_eq]
      have h2 : ιBsK (IsLocalization.mk' Bs b₂ u₂) * algebraMap B K u₂.1 = algebraMap B K b₂ := by
        rw [← hιBsK_eq u₂.1, ← map_mul, IsLocalization.mk'_spec, hιBsK_eq]
      rw [map_mul (algebraMap B K), map_mul (algebraMap B K)]
      calc algebraMap B K u₂.1 * algebraMap B K b₁
          = algebraMap B K u₂.1 * (ιBsK (IsLocalization.mk' Bs b₁ u₁) * algebraMap B K u₁.1) := by
              rw [h1]
        _ = algebraMap B K u₁.1 * (ιBsK (IsLocalization.mk' Bs b₂ u₂) * algebraMap B K u₂.1) := by
              rw [hxy]; ring
        _ = algebraMap B K u₁.1 * algebraMap B K b₂ := by rw [h2]
    have hinjK : Function.Injective (algebraMap B K) := IsLocalization.injective K le_rfl
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap B Bs) (hinjK hmul)
  have hgs_inj : Function.Injective gs := fun x y hxy => by
    have h1 := congrArg ιAsAK hxy
    change (ιAsAK.comp gs.toRingHom) x = (ιAsAK.comp gs.toRingHom) y at h1
    rw [hgs_comm] at h1
    exact MvPolynomial.map_injective ιBsK hιBsK_inj (hg_inj h1)
  -- `gs` is integral! (Every generator `a ∈ SA` satisfies `Pa a` which lifts to `MvPolynomial (Fin r) Bs`,
  -- and `(f s₀)⁻¹ = gs (C s₀⁻¹)` is already in the image of `gs`!)
  let : Algebra (MvPolynomial (Fin r) Bs) As := gs.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin r) Bs) As :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hgs_inj
  have hgs_int : Algebra.IsIntegral (MvPolynomial (Fin r) Bs) As := by
    have hda_unit : ∀ a ∈ SA, IsUnit (algebraMap B Bs (da a)) := fun a ha => by
      have hdvd : da a ∣ s₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem da ha) _
      obtain ⟨q, hq⟩ := hdvd
      have hu : IsUnit (algebraMap B Bs s₀) := IsLocalization.Away.algebraMap_isUnit s₀
      have hmul : algebraMap B Bs s₀ = algebraMap B Bs (da a) * algebraMap B Bs q :=
        (congrArg (algebraMap B Bs) hq).trans (map_mul (algebraMap B Bs) _ _)
      rw [hmul] at hu
      exact isUnit_of_mul_isUnit_left hu
    have hSA_int : ∀ a ∈ SA, _root_.IsIntegral (MvPolynomial (Fin r) Bs) (algebraMap A As a) := by
      intro a ha
      -- Lift `Pa a` to `Qa : Polynomial (MvPolynomial (Fin r) Bs)`
      let cLift (n : ℕ) (m : Fin r →₀ ℕ) : Bs :=
        algebraMap B Bs (Classical.choose (hPa_coeff a n m)) * Units.val ((hda_unit a ha).unit⁻¹)
      have hcLift_eq : ∀ n m, ιBsK (cLift n m) = ((Pa a).coeff n).coeff m := fun n m => by
        rw [Classical.choose_spec (hPa_coeff a n m)]
        dsimp [cLift]
        rw [map_mul, hιBsK_eq]
        apply IsLocalization.eq_mk'_iff_mul_eq.mpr
        rw [mul_assoc, ← hιBsK_eq (da a), ← map_mul]
        have hinv : Units.val ((hda_unit a ha).unit⁻¹) * algebraMap B Bs (da a) = 1 :=
          Units.inv_mul_of_eq (hda_unit a ha).unit_spec
        rw [hinv, map_one, mul_one]
      let pLift (n : ℕ) : MvPolynomial (Fin r) Bs :=
        ∑ m ∈ ((Pa a).coeff n).support, MvPolynomial.monomial m (cLift n m)
      have hpLift_eq : ∀ n, MvPolynomial.map ιBsK (pLift n) = (Pa a).coeff n := fun n => by
        ext m
        rw [MvPolynomial.coeff_map]
        dsimp [pLift]
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ ((Pa a).coeff n).support
        · rw [Finset.sum_eq_single m]
          · simp [MvPolynomial.coeff_monomial, hcLift_eq]
          · intro m' _ hm'ne; simp [MvPolynomial.coeff_monomial, hm'ne, Ne.symm hm'ne]
          · intro hnot; exact absurd hm hnot
        · rw [Finset.sum_eq_zero (fun m' hm' => by
              have hne : m' ≠ m := fun h => hm (h ▸ hm')
              simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]),
            map_zero]
          exact (MvPolynomial.notMem_support_iff.mp hm).symm
      let Qa : Polynomial (MvPolynomial (Fin r) Bs) :=
        ∑ n ∈ (Pa a).support, Polynomial.monomial n (pLift n)
      have hQa_map : Qa.map (MvPolynomial.map ιBsK) = Pa a := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
        rw [Polynomial.coeff_map]
        dsimp [Qa]
        have hsumc : (∑ k ∈ (Pa a).support, Polynomial.monomial k (pLift k)).coeff n =
            ∑ k ∈ (Pa a).support, (Polynomial.monomial k (pLift k)).coeff n :=
          map_sum (Polynomial.lcoeff (MvPolynomial (Fin r) Bs) n) _ _
        rw [hsumc]
        by_cases hn : n ∈ (Pa a).support
        · rw [Finset.sum_eq_single n]
          · simp [Polynomial.coeff_monomial, hpLift_eq]
          · intro n' _ hn'ne; simp [Polynomial.coeff_monomial, hn'ne]
          · intro hnot; exact absurd hn hnot
        · rw [Finset.sum_eq_zero (fun n' hn' => by
              have hne : n' ≠ n := fun h => hn (h ▸ hn')
              simp [Polynomial.coeff_monomial, hne]),
            map_zero]
          exact (Polynomial.notMem_support_iff.mp hn).symm
      have hQa_mon : Qa.Monic := by
        have hdeg : Qa.natDegree = (Pa a).natDegree := by
          have hinjM : Function.Injective (MvPolynomial.map (σ := Fin r) ιBsK) :=
            MvPolynomial.map_injective ιBsK hιBsK_inj
          rw [← hQa_map, Polynomial.natDegree_map_eq_of_injective hinjM]
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
        apply MvPolynomial.map_injective ιBsK hιBsK_inj
        rw [map_one, ← Polynomial.coeff_map, hQa_map]
        exact hPa_mon a
      refine ⟨Qa, hQa_mon, ?_⟩
      apply hιAsAK_inj
      rw [map_zero]
      change ιAsAK (Polynomial.eval₂ gs.toRingHom (algebraMap A As a) Qa) = 0
      have hhom := Polynomial.hom_eval₂ Qa gs.toRingHom ιAsAK (algebraMap A As a)
      rw [hhom, hgs_comm, hιAsAK_eq, ← Polynomial.eval₂_map, hQa_map]
      exact hPa_eval a
    -- Every `z ∈ As` is a `Bs`-algebra combination of `algebraMap A As a` (`a ∈ SA`)!
    have : IsScalarTower k (MvPolynomial (Fin r) Bs) As := IsScalarTower.of_algebraMap_eq' (by
      ext c
      change algebraMap A As (algebraMap k A c) = gs (MvPolynomial.C (algebraMap k Bs c))
      rw [MvPolynomial.aeval_C]
      change algebraMap A As (algebraMap k A c) = fs (algebraMap B Bs (algebraMap k B c))
      rw [hfs_eq, AlgHom.commutes])
    have hA_int : ∀ a : A, _root_.IsIntegral (MvPolynomial (Fin r) Bs) (algebraMap A As a) := by
      intro a
      have haA : a ∈ Algebra.adjoin k (SA : Set A) := by rw [hSA]; trivial
      have hle : Algebra.adjoin k (SA : Set A) ≤
          ((integralClosure (MvPolynomial (Fin r) Bs) As).restrictScalars k).comap
            { toRingHom := algebraMap A As
              commutes' := fun c => by
                rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) Bs) As]
                change algebraMap A As (algebraMap k A c) = gs (MvPolynomial.C (algebraMap k Bs c))
                rw [MvPolynomial.aeval_C]
                change algebraMap A As (algebraMap k A c) = fs (algebraMap B Bs (algebraMap k B c))
                rw [hfs_eq, AlgHom.commutes] } := by
        rw [Algebra.adjoin_le_iff]
        intro s hs
        exact hSA_int s hs
      exact hle haA
    refine ⟨fun z => ?_⟩
    obtain ⟨a, u, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) z
    obtain ⟨m, hm⟩ := u.2
    change (f s₀) ^ m = u.1 at hm
    have hz_eq : z = algebraMap (MvPolynomial (Fin r) Bs) As
        (MvPolynomial.C (IsLocalization.mk' Bs 1 (⟨s₀ ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers s₀))) *
        algebraMap A As a := by
      rw [← hza]
      symm
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      have hgsC : algebraMap (MvPolynomial (Fin r) Bs) As
          (MvPolynomial.C (IsLocalization.mk' Bs 1 (⟨s₀ ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers s₀))) =
          fs (IsLocalization.mk' Bs 1 (⟨s₀ ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers s₀)) :=
        MvPolynomial.aeval_C _ _
      rw [hgsC, mul_assoc, mul_comm (algebraMap A As a), ← mul_assoc]
      have h1 : fs (IsLocalization.mk' Bs 1 (⟨s₀ ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers s₀)) *
          algebraMap A As u.1 = 1 := by
        rw [← hm, ← map_pow, ← hfs_eq, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
      rw [h1, one_mul]
    rw [hz_eq]
    exact isIntegral_algebraMap.mul (hA_int a)
  -- Compute `algDim A = algDim B + r`!
  have hdim_eq : algDim A = algDim B + r := by
    have hBs_ft : Algebra.FiniteType k Bs := by
      have h1 : Algebra.FiniteType B Bs := by
        refine ⟨⟨{IsLocalization.Away.invSelf s₀}, ?_⟩⟩
        rw [eq_top_iff]; intro z _
        obtain ⟨b, u, hzb⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) z
        obtain ⟨m, hm⟩ := u.2
        have hs : z = algebraMap B Bs b * (IsLocalization.Away.invSelf s₀) ^ m := by
          rw [← hzb]; symm; apply IsLocalization.eq_mk'_iff_mul_eq.mpr
          change algebraMap B Bs b * (IsLocalization.Away.invSelf s₀) ^ m * algebraMap B Bs u.1 = _
          rw [← hm, mul_assoc, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf s₀),
            IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        rw [hs]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) m)
      exact Algebra.FiniteType.trans (R := k) (S := B) (A := Bs) inferInstance h1
    have hBs_noeth : IsNoetherianRing Bs := Algebra.FiniteType.isNoetherianRing k Bs
    have hAs_ft : Algebra.FiniteType k As := by
      have h1 : Algebra.FiniteType A As := by
        refine ⟨⟨{IsLocalization.Away.invSelf (f s₀)}, ?_⟩⟩
        rw [eq_top_iff]; intro z _
        obtain ⟨a, u, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) z
        obtain ⟨m, hm⟩ := u.2
        have hs : z = algebraMap A As a * (IsLocalization.Away.invSelf (f s₀)) ^ m := by
          rw [← hza]; symm; apply IsLocalization.eq_mk'_iff_mul_eq.mpr
          change algebraMap A As a * (IsLocalization.Away.invSelf (f s₀)) ^ m * algebraMap A As u.1 = _
          rw [← hm, mul_assoc, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf (f s₀)),
            IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        rw [hs]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) m)
      exact Algebra.FiniteType.trans (R := k) (S := A) (A := As) inferInstance h1
    have hdimAs : algDim As = algDim A := algDim_localization_away (k := k) hfs₀_ne
    have hdimBs : algDim Bs = algDim B := algDim_localization_away (k := k) hs₀_ne
    have hkrull : ringKrullDim As = ringKrullDim (MvPolynomial (Fin r) Bs) :=
      ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin r) Bs) (S := As)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_algDim (k := k) (A := As),
      ringKrullDim_eq_algDim (k := k) (A := Bs), hdimAs, hdimBs] at hkrull
    have hkrull' : ((algDim A : ℕ) : WithBot ℕ∞) = ((algDim B + r : ℕ) : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hkrull
    exact_mod_cast hkrull'
  -- Step 4: `As` is a finite `MvPolynomial (Fin r) Bs`-module; apply Generic Freeness!
  have hAs_ft_R : Algebra.FiniteType (MvPolynomial (Fin r) Bs) As := by
    have hAs_ft_k : Algebra.FiniteType k As := by
      have h1 : Algebra.FiniteType A As := by
        refine ⟨⟨{IsLocalization.Away.invSelf (f s₀)}, ?_⟩⟩
        rw [eq_top_iff]; intro z _
        obtain ⟨a, u, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) z
        obtain ⟨m, hm⟩ := u.2
        have hs : z = algebraMap A As a * (IsLocalization.Away.invSelf (f s₀)) ^ m := by
          rw [← hza]; symm; apply IsLocalization.eq_mk'_iff_mul_eq.mpr
          change algebraMap A As a * (IsLocalization.Away.invSelf (f s₀)) ^ m * algebraMap A As u.1 = _
          rw [← hm, mul_assoc, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf (f s₀)),
            IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        rw [hs]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) m)
      exact Algebra.FiniteType.trans (R := k) (S := A) (A := As) inferInstance h1
    have : IsScalarTower k (MvPolynomial (Fin r) Bs) As :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change algebraMap A As (algebraMap k A c) = gs (MvPolynomial.C (algebraMap k Bs c))
        rw [MvPolynomial.aeval_C]
        change algebraMap A As (algebraMap k A c) = fs (algebraMap B Bs (algebraMap k B c))
        rw [hfs_eq, AlgHom.commutes]
    exact Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial (Fin r) Bs) As
  have hAs_fin : Module.Finite (MvPolynomial (Fin r) Bs) As :=
    Algebra.IsIntegral.finite
  obtain ⟨t, ht_ne, n, hn_pos, ⟨bFree⟩⟩ :=
    exists_free_basis_localization (R := MvPolynomial (Fin r) Bs) (A := As)
  -- Pick a nonzero coefficient `t.coeff m₀ ≠ 0` in `Bs`, write it as `b₁ / s₀^l`, and set `s = s₀ * b₁`!
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin r →₀ ℕ, t.coeff m₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact ht_ne (MvPolynomial.ext t 0 fun m => by rw [hall m]; simp)
  obtain ⟨b₁, u₁, hb₁⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) (t.coeff m₀)
  have hb₁_ne : b₁ ≠ 0 := by
    intro h0; rw [h0, IsLocalization.mk'_zero] at hb₁; exact hm₀ hb₁.symm
  let s : B := s₀ * b₁
  have hs_ne : s ≠ 0 := mul_ne_zero hs₀_ne hb₁_ne
  refine ⟨s, hs_ne, fun y hy => ?_⟩
  rw [map_mul] at hy
  have hys₀ : y s₀ ≠ 0 := left_ne_zero_of_mul hy
  have hyb₁ : y b₁ ≠ 0 := right_ne_zero_of_mul hy
  let Iy : Ideal A := Ideal.map f.toRingHom (RingHom.ker y.toRingHom)
  -- Extend `y : B →ₐ[k] k` to `ys : Bs →ₐ[k] k`, and show `As ⧸ (ker ys).map fs ≃+* A ⧸ Iy`
  let ys : Bs →ₐ[k] k :=
    { toRingHom := IsLocalization.Away.lift s₀ (g := y.toRingHom) (Ne.isUnit hys₀)
      commutes' := fun c => by
        change IsLocalization.Away.lift s₀ (g := y.toRingHom) (Ne.isUnit hys₀)
          (algebraMap B Bs (algebraMap k B c)) = c
        rw [IsLocalization.Away.lift_eq]
        exact y.commutes c }
  have hys_eq : ∀ b : B, ys (algebraMap B Bs b) = y b :=
    fun b => IsLocalization.Away.lift_eq s₀ (g := y.toRingHom) (Ne.isUnit hys₀) b
  -- `f s₀` is a unit modulo `Iy` (its image in `A ⧸ Iy` is `y s₀ • 1`!)
  have hfs₀_unit_quot : IsUnit (Ideal.Quotient.mk Iy (f s₀)) := by
    have hsub : f s₀ - algebraMap k A (y s₀) ∈ Iy := by
      have hb : s₀ - algebraMap k B (y s₀) ∈ RingHom.ker y.toRingHom := by
        simp [RingHom.mem_ker]
      have hmem := Ideal.mem_map_of_mem f.toRingHom hb
      change f (s₀ - algebraMap k B (y s₀)) ∈ Iy at hmem
      rwa [map_sub, f.commutes] at hmem
    have heq : Ideal.Quotient.mk Iy (f s₀) = algebraMap k (A ⧸ Iy) (y s₀) :=
      Ideal.Quotient.eq.mpr hsub
    rw [heq]
    exact (Ne.isUnit hys₀).map (algebraMap k (A ⧸ Iy))
  -- Map `As →+* A ⧸ Iy` with kernel `J_As = (ker ys).map fs`
  let qAs : As →+* (A ⧸ Iy) :=
    IsLocalization.Away.lift (f s₀) (g := Ideal.Quotient.mk Iy) hfs₀_unit_quot
  have hqAs_eq : ∀ a : A, qAs (algebraMap A As a) = Ideal.Quotient.mk Iy a :=
    fun a => IsLocalization.Away.lift_eq (f s₀) (g := Ideal.Quotient.mk Iy) hfs₀_unit_quot a
  have hqAs_surj : Function.Surjective qAs := fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨algebraMap A As a, hqAs_eq a⟩
  have hqAs_ker : RingHom.ker qAs = Ideal.map fs (RingHom.ker ys.toRingHom) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨a, u, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f s₀)) z
      have hqa : qAs (algebraMap A As a) = 0 := by
        have h1 : qAs z * qAs (algebraMap A As u.1) = qAs (algebraMap A As a) := by
          rw [← map_mul, ← hza, IsLocalization.mk'_spec]
        rw [show qAs z = 0 from hz, zero_mul] at h1
        exact h1.symm
      rw [hqAs_eq] at hqa
      have haIy : a ∈ Iy := Ideal.Quotient.eq_zero_iff_mem.mp hqa
      have ha_mem : algebraMap A As a ∈ Ideal.map fs (RingHom.ker ys.toRingHom) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ haIy
        · rintro _ ⟨b, hb, rfl⟩
          change algebraMap A As (f b) ∈ Ideal.map fs (RingHom.ker ys.toRingHom)
          rw [← hfs_eq b]
          refine Ideal.mem_map_of_mem fs ?_
          change ys (algebraMap B Bs b) = 0
          rw [hys_eq]; exact hb
        · simp
        · intro x₁ x₂ _ _ h₁ h₂; rw [map_add]; exact Ideal.add_mem _ h₁ h₂
        · intro c x _ hx
          have hmul : algebraMap A As (c • x) = algebraMap A As c * algebraMap A As x := by
            rw [smul_eq_mul, map_mul]
          rw [hmul]
          exact Ideal.mul_mem_left _ _ hx
      have hsplit : z = IsLocalization.mk' As 1 u * algebraMap A As a := by
        rw [← hza, mul_comm, IsLocalization.mk'_eq_mul_mk'_one]
      rw [hsplit]
      exact Ideal.mul_mem_left _ _ ha_mem
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      obtain ⟨b, u, hzb⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) z
      have hyb : y b = 0 := by
        have h1 : ys z * ys (algebraMap B Bs u.1) = ys (algebraMap B Bs b) := by
          rw [← map_mul, ← hzb, IsLocalization.mk'_spec]
        rw [show ys z = 0 from hz, zero_mul, hys_eq] at h1
        exact h1.symm
      change qAs (fs z) = 0
      have h1 : qAs (fs z) * qAs (fs (algebraMap B Bs u.1)) = qAs (fs (algebraMap B Bs b)) := by
        rw [← map_mul, ← map_mul, ← hzb, IsLocalization.mk'_spec]
      have hfb_Iy : f b ∈ Iy :=
        Ideal.mem_map_of_mem f.toRingHom (show b ∈ RingHom.ker y.toRingHom from hyb)
      rw [hfs_eq b, hqAs_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hfb_Iy] at h1
      have hu : IsUnit (qAs (fs (algebraMap B Bs u.1))) := by
        obtain ⟨m, hm⟩ := u.2
        change s₀ ^ m = u.1 at hm
        rw [← hm, map_pow (algebraMap B Bs), map_pow fs, hfs_eq, map_pow qAs, hqAs_eq]
        exact hfs₀_unit_quot.pow m
      exact hu.mul_left_eq_zero.mp h1
  -- Pushforward `MvPolynomial (Fin r) k →+* A ⧸ Iy` is integral!
  let π_R : MvPolynomial (Fin r) Bs →+* MvPolynomial (Fin r) k := MvPolynomial.map ys.toRingHom
  let gy : MvPolynomial (Fin r) k →+* (A ⧸ Iy) :=
    MvPolynomial.eval₂Hom (algebraMap k (A ⧸ Iy)) fun i => qAs (gs (MvPolynomial.X i))
  have hgy_comp : gy.comp π_R = qAs.comp gs.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      dsimp only [gy, π_R, gs]
      simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      change algebraMap k (A ⧸ Iy) (ys b) = qAs (fs b)
      have hsub : b - algebraMap k Bs (ys b) ∈ RingHom.ker ys.toRingHom := by
        simp [RingHom.mem_ker]
      have hmem : fs (b - algebraMap k Bs (ys b)) ∈ RingHom.ker qAs := by
        rw [hqAs_ker]; exact Ideal.mem_map_of_mem fs hsub
      have h0 : qAs (fs b) - qAs (fs (algebraMap k Bs (ys b))) = 0 := by
        simpa [map_sub] using hmem
      have hk : qAs (fs (algebraMap k Bs (ys b))) = algebraMap k (A ⧸ Iy) (ys b) := by
        change qAs (fs (algebraMap B Bs (algebraMap k B (ys b)))) = _
        rw [hfs_eq, AlgHom.commutes, hqAs_eq]; rfl
      rw [hk, sub_eq_zero] at h0
      exact h0.symm
    · intro i
      simp [gy, π_R]
  have hgy_int : gy.IsIntegral := by
    intro w
    obtain ⟨z, rfl⟩ := hqAs_surj w
    obtain ⟨p, hmon, hp⟩ := hgs_int.isIntegral z
    refine ⟨p.map π_R, hmon.map _, ?_⟩
    have hp' : Polynomial.eval₂ gs.toRingHom z p = 0 := hp
    have hhom := Polynomial.hom_eval₂ p gs.toRingHom qAs z
    rw [Polynomial.eval₂_map, hgy_comp]
    exact hhom.symm.trans (by rw [hp', map_zero])
  -- Now localize at `t_y := π_R t ≠ 0`!
  let ty : MvPolynomial (Fin r) k := π_R t
  have hty_ne : ty ≠ 0 := by
    intro h0
    have hc0 : ty.coeff m₀ = 0 := by rw [h0]; simp
    rw [MvPolynomial.coeff_map] at hc0
    have hyu : ys (t.coeff m₀) ≠ 0 := by
      have h1 : ys (t.coeff m₀) * ys (algebraMap B Bs u₁.1) = ys (algebraMap B Bs b₁) := by
        rw [← map_mul, ← hb₁, IsLocalization.mk'_spec]
      rw [hys_eq b₁] at h1
      intro hzero
      rw [hzero, zero_mul] at h1
      exact hyb₁ h1.symm
    exact hyu hc0
  -- Build the localized map `Localization.Away ty →+* Localization.Away (gy ty)` and show it is INJECTIVE
  -- using our free `Localization.Away t`-basis `bFree` of `Localization.Away (gs t)`!
  let Rt := Localization.Away t
  let At := Localization.Away (gs t)
  let φt : Rt →+* At :=
    IsLocalization.Away.lift t (g := (algebraMap As At).comp gs.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (gs t))
  let : Algebra Rt At := φt.toAlgebra
  have hφt_eq : ∀ p : MvPolynomial (Fin r) Bs, φt (algebraMap _ Rt p) = algebraMap As At (gs p) :=
    fun p => IsLocalization.Away.lift_eq t (g := (algebraMap As At).comp gs.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (gs t)) p
  let Rty := Localization.Away ty
  let Ay := A ⧸ Iy
  let Aty := Localization.Away (gy ty)
  -- Ring hom `π_Rt : Rt →+* Rty` (sending `t` to `ty`, which is a unit in `Rty`)
  let π_Rt : Rt →+* Rty :=
    IsLocalization.Away.lift t (g := (algebraMap (MvPolynomial (Fin r) k) Rty).comp π_R)
      (IsLocalization.Away.algebraMap_isUnit ty)
  have hπ_Rt_eq : ∀ p : MvPolynomial (Fin r) Bs,
      π_Rt (algebraMap _ Rt p) = algebraMap (MvPolynomial (Fin r) k) Rty (π_R p) :=
    fun p => IsLocalization.Away.lift_eq t
      (g := (algebraMap (MvPolynomial (Fin r) k) Rty).comp π_R)
      (IsLocalization.Away.algebraMap_isUnit ty) p
  -- Ring hom `q_At : At →+* Aty` (sending `gs t` to `qAs (gs t) = gy ty`, a unit in `Aty`)
  have hqAs_gst : qAs (gs t) = gy ty := (RingHom.congr_fun hgy_comp t).symm
  let q_At : At →+* Aty :=
    IsLocalization.Away.lift (gs t) (g := (algebraMap Ay Aty).comp qAs)
      (by
        change IsUnit (algebraMap Ay Aty (qAs (gs t)))
        rw [hqAs_gst]
        exact IsLocalization.Away.algebraMap_isUnit (gy ty))
  have hq_At_eq : ∀ z : As, q_At (algebraMap As At z) = algebraMap Ay Aty (qAs z) :=
    fun z => IsLocalization.Away.lift_eq (gs t) (g := (algebraMap Ay Aty).comp qAs) _ z
  -- Ring hom `gty : Rty →+* Aty`
  let gty : Rty →+* Aty :=
    IsLocalization.Away.lift ty (g := (algebraMap Ay Aty).comp gy)
      (IsLocalization.Away.algebraMap_isUnit (gy ty))
  have hgty_eq : ∀ p : MvPolynomial (Fin r) k,
      gty (algebraMap (MvPolynomial (Fin r) k) Rty p) = algebraMap Ay Aty (gy p) :=
    fun p => IsLocalization.Away.lift_eq ty (g := (algebraMap Ay Aty).comp gy)
      (IsLocalization.Away.algebraMap_isUnit (gy ty)) p
  have hcomm_t : gty.comp π_Rt = q_At.comp φt := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, hπ_Rt_eq, hgty_eq, hφt_eq, hq_At_eq]
    exact congrArg (algebraMap Ay Aty) (RingHom.congr_fun hgy_comp p)
  -- Identify `ker q_At` as `Ideal.map (algebraMap As At) (ker qAs) = Ideal.map (φt ∘ algebraMap Bs Rt) (ker ys)`!
  -- Using `bFree`, show `ker π_Rt = comap φt (ker q_At)`, hence `gty` is INJECTIVE!
  let J_Rt : Ideal Rt := Ideal.map ((algebraMap (MvPolynomial (Fin r) Bs) Rt).comp MvPolynomial.C)
    (RingHom.ker ys.toRingHom)
  have hker_πRt : RingHom.ker π_Rt = J_Rt := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, u, hxp⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) x
      have h0 : algebraMap (MvPolynomial (Fin r) k) Rty (π_R p) = 0 := by
        have h1 : π_Rt x * π_Rt (algebraMap _ Rt u.1) = π_Rt (algebraMap _ Rt p) := by
          rw [← map_mul, ← hxp, IsLocalization.mk'_spec]
        rw [show π_Rt x = 0 from hx, zero_mul, hπ_Rt_eq] at h1
        exact h1.symm
      have hp0 : π_R p = 0 := by
        have hinjRty : Function.Injective (algebraMap (MvPolynomial (Fin r) k) Rty) :=
          IsLocalization.injective Rty (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hty_ne))
        exact hinjRty (h0.trans (map_zero _).symm)
      -- Every coefficient of `p` is in `ker ys`, so `p ∈ (ker ys).map C`!
      have hp_mem : algebraMap (MvPolynomial (Fin r) Bs) Rt p ∈ J_Rt := by
        rw [p.as_sum, map_sum]
        refine Ideal.sum_mem J_Rt fun m _ => ?_
        have hcm : ys (p.coeff m) = 0 := by
          have := congrArg (fun q : MvPolynomial (Fin r) k => q.coeff m) hp0
          simpa [π_R, MvPolynomial.coeff_map] using this
        have hmon : MvPolynomial.monomial m (p.coeff m) =
            MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hmon, map_mul]
        exact Ideal.mul_mem_right _ J_Rt (Ideal.mem_map_of_mem _ hcm)
      have hsplit : x = IsLocalization.mk' Rt 1 u * algebraMap _ Rt p := by
        rw [← hxp, mul_comm, IsLocalization.mk'_eq_mul_mk'_one]
      rw [hsplit]
      exact Ideal.mul_mem_left _ _ hp_mem
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hπ_Rt_eq]
      have h0 : π_R (MvPolynomial.C b) = 0 := by
        simp [π_R, show ys b = 0 from hb]
      rw [h0, map_zero]
  have hker_qAt : RingHom.ker q_At ≤ Ideal.map φt J_Rt := by
    intro x hx
    obtain ⟨z, u, hxz⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (gs t)) x
    have h0 : algebraMap Ay Aty (qAs z) = 0 := by
      have h1 : q_At x * q_At (algebraMap As At u.1) = q_At (algebraMap As At z) := by
        rw [← map_mul, ← hxz, IsLocalization.mk'_spec]
      rw [show q_At x = 0 from hx, zero_mul, hq_At_eq] at h1
      exact h1.symm
    obtain ⟨⟨_, ⟨l, rfl⟩⟩, hl⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (gy ty)) Aty).mp
      (h0.trans (map_zero _).symm)
    simp only [mul_zero] at hl
    have hl' : qAs ((gs t) ^ l * z) = 0 := by
      rw [map_mul, map_pow, hqAs_gst]; exact hl
    have hmem_ker : (gs t) ^ l * z ∈ Ideal.map fs (RingHom.ker ys.toRingHom) := by
      rw [← hqAs_ker]; exact hl'
    have hmem_J : algebraMap As At ((gs t) ^ l * z) ∈ Ideal.map φt J_Rt := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_ker
      · rintro _ ⟨b, hb, rfl⟩
        have heq : algebraMap As At (fs b) = φt (algebraMap (MvPolynomial (Fin r) Bs) Rt (MvPolynomial.C b)) := by
          rw [hφt_eq, MvPolynomial.aeval_C]; rfl
        rw [heq]
        exact Ideal.mem_map_of_mem φt (Ideal.mem_map_of_mem _ hb)
      · simp
      · intro x₁ x₂ _ _ h₁ h₂; rw [map_add]; exact Ideal.add_mem _ h₁ h₂
      · intro c w _ hw
        have hmul : algebraMap As At (c • w) = algebraMap As At c * algebraMap As At w := by
          rw [smul_eq_mul, map_mul (algebraMap As At)]
        rw [hmul]
        exact Ideal.mul_mem_left _ _ hw
    -- `algebraMap As At (gs t)` is a unit in `At`, so `algebraMap As At z ∈ Ideal.map φt J_Rt`!
    have htz_unit : IsUnit (algebraMap As At ((gs t) ^ l)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (gs t)).pow l
    have hz_J : algebraMap As At z ∈ Ideal.map φt J_Rt := by
      have hmul : Units.val (htz_unit.unit⁻¹) * algebraMap As At ((gs t) ^ l * z) = algebraMap As At z := by
        rw [map_mul (algebraMap As At), ← mul_assoc, Units.inv_mul_of_eq htz_unit.unit_spec, one_mul]
      rw [← hmul]
      exact Ideal.mul_mem_left _ _ hmem_J
    have hsplit : x = IsLocalization.mk' At 1 u * algebraMap As At z := by
      rw [← hxz, mul_comm, IsLocalization.mk'_eq_mul_mk'_one]
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ hz_J
  -- **3-line magic using `bFree`**: if `φt r₀ ∈ Ideal.map φt J_Rt`, then `r₀ ∈ J_Rt`!
  have hcomap_J : ∀ r₀ : Rt, φt r₀ ∈ Ideal.map φt J_Rt → r₀ ∈ J_Rt := by
    intro r₀ hr₀
    let i₀ : Fin n := ⟨0, hn_pos⟩
    -- Every element of `Ideal.map φt J_Rt` has ALL `bFree`-coordinates in `J_Rt`!
    have hcoord_mem : ∀ w ∈ Ideal.map φt J_Rt, ∀ i : Fin n, bFree.repr w i ∈ J_Rt := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨q, hq, rfl⟩ i
        have hsmul : φt q = q • (1 : At) := by rw [Algebra.smul_def, mul_one]; rfl
        rw [hsmul, map_smul, smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ J_Rt hq
      · intro i; simp
      · intro w₁ w₂ _ _ h₁ h₂ i
        rw [map_add, add_apply]
        exact Ideal.add_mem _ (h₁ i) (h₂ i)
      · intro c w _ hw i
        have hdecomp : w = ∑ j : Fin n, bFree.repr w j • bFree j := (bFree.sum_repr w).symm
        have hcw : c • w = ∑ j : Fin n, bFree.repr w j • (c * bFree j) := by
          calc c • w = c * (∑ j : Fin n, bFree.repr w j • bFree j) := by
                rw [smul_eq_mul, ← hdecomp]
            _ = ∑ j : Fin n, c * (bFree.repr w j • bFree j) := Finset.mul_sum _ _ _
            _ = ∑ j : Fin n, bFree.repr w j • (c * bFree j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                change c * (φt (bFree.repr w j) * bFree j) = φt (bFree.repr w j) * (c * bFree j)
                ring
        have hsum_app : ∀ (s : Finset (Fin n)) (F : Fin n → Fin n →₀ Rt),
            (∑ j ∈ s, F j) i = ∑ j ∈ s, F j i := by
          intro s F
          induction s using Finset.induction with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
        rw [hcw, map_sum, hsum_app]
        refine Ideal.sum_mem J_Rt fun j _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ J_Rt (hw j)
    have hru : r₀ • bFree i₀ ∈ Ideal.map φt J_Rt := by
      change φt r₀ * bFree i₀ ∈ Ideal.map φt J_Rt
      exact Ideal.mul_mem_right _ _ hr₀
    have hc := hcoord_mem _ hru i₀
    simp [Module.Basis.repr_self] at hc
    exact hc
  -- Conclude `gty` is injective and integral!
  have hπ_Rt_surj : Function.Surjective π_Rt := by
    intro z
    obtain ⟨p, u, hzp⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers ty) z
    obtain ⟨m, hm⟩ := u.2
    change ty ^ m = u.1 at hm
    -- Lift `p : MvPolynomial (Fin r) k` to `p' : MvPolynomial (Fin r) Bs` via `algebraMap k Bs`
    let p' : MvPolynomial (Fin r) Bs := MvPolynomial.map (algebraMap k Bs) p
    have hp' : π_R p' = p := by
      change MvPolynomial.map ys.toRingHom (MvPolynomial.map (algebraMap k Bs) p) = p
      rw [MvPolynomial.map_map]
      have hid : ys.toRingHom.comp (algebraMap k Bs) = RingHom.id k := by
        ext c; exact ys.commutes c
      rw [hid, MvPolynomial.map_id]
    refine ⟨IsLocalization.mk' Rt p' (⟨t ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers t), ?_⟩
    rw [← hzp]
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    have h1 : π_Rt (IsLocalization.mk' Rt p' (⟨t ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers t)) *
        π_Rt (algebraMap _ Rt (t ^ m)) = π_Rt (algebraMap _ Rt p') := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [hπ_Rt_eq, hπ_Rt_eq, map_pow, hp', hm] at h1
    exact h1
  have hgty_inj : Function.Injective gty := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := hπ_Rt_surj z
    have hq0 : q_At (φt x) = 0 := by
      change (q_At.comp φt) x = 0
      rw [← hcomm_t]; exact hz
    have hxJ : x ∈ J_Rt := hcomap_J x (hker_qAt hq0)
    rw [← hker_πRt] at hxJ
    exact hxJ
  have hgty_int : gty.IsIntegral := by
    let : Algebra Rty Aty := gty.toAlgebra
    change ∀ z : Aty, _root_.IsIntegral Rty z
    intro z
    obtain ⟨a, u, hza⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (gy ty)) z
    obtain ⟨m, hm⟩ := u.2
    change (gy ty) ^ m = u.1 at hm
    have ha_int : _root_.IsIntegral Rty (algebraMap Ay Aty a) := by
      obtain ⟨p, hmon, hp⟩ := hgy_int a
      refine ⟨p.map (algebraMap (MvPolynomial (Fin r) k) Rty), hmon.map _, ?_⟩
      have hcomp : gty.comp (algebraMap (MvPolynomial (Fin r) k) Rty) =
          (algebraMap Ay Aty).comp gy := by
        apply RingHom.ext; intro q; exact hgty_eq q
      change Polynomial.eval₂ gty (algebraMap Ay Aty a) (p.map (algebraMap _ Rty)) = 0
      have hhom := Polynomial.hom_eval₂ p gy (algebraMap Ay Aty) a
      rw [Polynomial.eval₂_map, hcomp]
      exact hhom.symm.trans (by rw [hp, map_zero])
    have hinv_int : _root_.IsIntegral Rty (IsLocalization.mk' Aty 1 u) := by
      have hval : IsLocalization.mk' Aty 1 u =
          gty (IsLocalization.mk' Rty 1 (⟨ty ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers ty)) := by
        symm
        apply IsLocalization.eq_mk'_iff_mul_eq.mpr
        have h1 : gty (IsLocalization.mk' Rty 1 (⟨ty ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers ty)) *
            gty (algebraMap (MvPolynomial (Fin r) k) Rty (ty ^ m)) =
            gty (algebraMap (MvPolynomial (Fin r) k) Rty 1) := by
          rw [← map_mul, IsLocalization.mk'_spec]
        rw [hgty_eq, hgty_eq, map_pow, hm, map_one] at h1
        exact h1
      rw [hval]
      exact isIntegral_algebraMap
    have hsplit : z = algebraMap Ay Aty a * IsLocalization.mk' Aty 1 u := by
      rw [← hza, IsLocalization.mk'_eq_mul_mk'_one]
    rw [hsplit]
    exact ha_int.mul hinv_int
  -- Step 5: Finish! `Aty` is nontrivial (contains `Rty`), so `Ay = A ⧸ Iy` is nontrivial (`Iy ≠ ⊤`),
  -- and `r = dim Rty = dim Aty ≤ dim Ay ≤ r`!
  have hRty_nt : Nontrivial Rty := nontrivial_localization_away hty_ne
  have hAty_nt : Nontrivial Aty :=
    nontrivial_of_ne (gty 1) (gty 0) (fun h => one_ne_zero (hgty_inj h))
  have hAy_nt : Nontrivial Ay := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h10 : (1 : Aty) = 0 := by
      rw [← map_one (algebraMap Ay Aty), ← map_zero (algebraMap Ay Aty),
        Subsingleton.elim (1 : Ay) 0]
    exact one_ne_zero h10
  have hIy_ntop : Iy ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp hAy_nt
  have hdim_Ay_eq_r : algDim Ay = r := by
    have hkrull_Aty : ringKrullDim Aty = (r : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringHom_isIntegral gty hgty_inj hgty_int]
      exact ringKrullDim_localization_away_mvPolynomial r hty_ne
    have hle1 : (r : WithBot ℕ∞) ≤ ringKrullDim Ay := by
      rw [← hkrull_Aty]
      have hmono : StrictMono (PrimeSpectrum.comap (algebraMap Ay Aty)) := by
        intro P Q hPQ
        have hinjC : Function.Injective (Ideal.comap (algebraMap Ay Aty)) := by
          intro I₁ I₂ h
          rw [← IsLocalization.map_under (Submonoid.powers (gy ty)) Aty I₁,
            ← IsLocalization.map_under (Submonoid.powers (gy ty)) Aty I₂]
          exact congrArg (Ideal.map _) h
        exact lt_of_le_of_ne (Ideal.comap_mono hPQ.le)
          (fun h => hPQ.ne (PrimeSpectrum.ext (hinjC (congrArg PrimeSpectrum.asIdeal h))))
      exact Order.krullDim_le_of_strictMono _ hmono
    have hle2 : ringKrullDim Ay ≤ (r : WithBot ℕ∞) := by
      calc ringKrullDim Ay
          ≤ ringKrullDim (MvPolynomial (Fin r) k) :=
            ringKrullDim_le_of_ringHom_isIntegral gy hgy_int
        _ = (r : WithBot ℕ∞) := by
            rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
              ringKrullDim_eq_zero_of_field]; simp
    have hEq : ringKrullDim Ay = (r : WithBot ℕ∞) := le_antisymm hle2 hle1
    exact (algDim_eq_iff (k := k) (A := Ay) r).mpr hEq
  exact ⟨hIy_ntop, by rw [hdim_Ay_eq_r, hdim_eq]⟩

/-- Specialization of Borel's generation theorem (`subgroup_generated_by_irreducibles`) to a family
of connected reduced closed subgroup schemes `ClosedSubgroupScheme.ofHopfIdeal k A (I i)`. -/
theorem subgroup_generated_by_connected_subgroups {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    {Idx : Type*} (I : Idx → Ideal A) [∀ i, (I i).IsHopfIdeal k] [∀ i, IsDomain (A ⧸ I i)] :
    let Γ : Subgroup (WithConv (A →ₐ[k] k)) :=
      Subgroup.closure
        {g | ∃ i : Idx, affinePointsEquiv g ∈
          (ClosedSubgroupScheme.ofHopfIdeal k A (I i)).pointsSubgroup (baseSpec k)}
    IsDomain (A ⧸ vanishingIdeal k A Γ) ∧
      (∀ g : WithConv (A →ₐ[k] k),
        affinePointsEquiv g ∈ (zariskiClosure k A Γ).pointsSubgroup (baseSpec k) → g ∈ Γ) ∧
      (∀ i : Idx, ClosedSubgroupScheme.ofHopfIdeal k A (I i) ≤ zariskiClosure k A Γ) := by
  intro Γ
  let B : Idx → Type u := fun i => A ⧸ I i
  let f : ∀ i, A →ₐ[k] B i := fun i => Ideal.Quotient.mkₐ k (I i)
  have hone : ∀ i, ∃ x : B i →ₐ[k] k, x.comp (f i) = Bialgebra.counitAlgHom k A := fun i =>
    ⟨Bialgebra.counitAlgHom k (A ⧸ I i), by ext a; rfl⟩
  have hΓ_eq : Γ = Subgroup.closure {g | ∃ (i : Idx) (x : B i →ₐ[k] k),
      g = WithConv.toConv (x.comp (f i))} := by
    apply congrArg Subgroup.closure; ext g
    constructor
    · rintro ⟨i, hi⟩
      rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff] at hi
      refine ⟨i, Ideal.Quotient.liftₐ (I i) g.ofConv (fun a ha => ?_), ?_⟩
      · have h1 := hi a ha
        change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0 at h1
        rwa [MulEquiv.symm_apply_apply] at h1
      · apply WithConv.ofConv_injective; ext a; rfl
    · rintro ⟨i, x, rfl⟩
      refine ⟨i, ?_⟩
      rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
      intro a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv (WithConv.toConv (x.comp (f i))))).ofConv) a = 0
      rw [MulEquiv.symm_apply_apply]
      change x (Ideal.Quotient.mk (I i) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hmain := subgroup_generated_by_irreducibles (k := k) (A := A) B f hone
  rw [← hΓ_eq] at hmain
  refine ⟨hmain.1, hmain.2, fun i => ?_⟩
  change ClosedSubgroupScheme.ofHopfIdeal k A (I i) ≤
    ClosedSubgroupScheme.ofHopfIdeal k A (vanishingIdeal k A Γ)
  rw [ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff]
  intro a ha
  -- Every `k`-point of `A ⧸ I i` lifts to a `k`-point in `Γ`, so kills `a`; since `A ⧸ I i` is reduced,
  -- `a ∈ I i`!
  have h0 : Ideal.Quotient.mk (I i) a = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := A ⧸ I i) hne
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (x.comp (f i))
    have hgΓ : g ∈ Γ := by
      rw [hΓ_eq]
      exact Subgroup.subset_closure ⟨i, x, rfl⟩
    exact hx (ha g hgΓ)
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- Right translation commutes with any `BialgHom`: `(R_g) ∘ φ = φ ∘ (R_{g ∘ φ})`. -/
lemma rightTransAlgHom_comp_bialgHom {k A B : Type u} [Field k]
    [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    (φ : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    (rightTransAlgHom g).comp φ.toAlgHom =
      φ.toAlgHom.comp (rightTransAlgHom (WithConv.toConv (g.ofConv.comp φ.toAlgHom))) := by
  apply AlgHom.toLinearMap_injective
  rw [AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap,
    rightTransAlgHom_toLinearMap, rightTransAlgHom_toLinearMap]
  have hcomul : Coalgebra.comul (R := k) (A := A) ∘ₗ φ.toAlgHom.toLinearMap =
      TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap ∘ₗ
        Coalgebra.comul (R := k) (A := B) :=
    φ.map_comp_comul.symm
  have h1 : ((TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A) ∘ₗ
        TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap =
      φ.toAlgHom.toLinearMap ∘ₗ ((TensorProduct.rid k B).toLinearMap ∘ₗ
        (g.ofConv.comp φ.toAlgHom).toLinearMap.lTensor B) := by
    apply TensorProduct.ext'; intro b₁ b₂
    simp [TensorProduct.rid_tmul]
  calc ((TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
          Coalgebra.comul (R := k) (A := A)) ∘ₗ φ.toAlgHom.toLinearMap
      = ((TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A) ∘ₗ
          (Coalgebra.comul (R := k) (A := A) ∘ₗ φ.toAlgHom.toLinearMap) := by
        simp [LinearMap.comp_assoc]
    _ = (((TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A) ∘ₗ
          TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap) ∘ₗ
          Coalgebra.comul (R := k) (A := B) := by
        rw [hcomul, ← LinearMap.comp_assoc]
    _ = φ.toAlgHom.toLinearMap ∘ₗ ((TensorProduct.rid k B).toLinearMap ∘ₗ
          (g.ofConv.comp φ.toAlgHom).toLinearMap.lTensor B ∘ₗ Coalgebra.comul (R := k) (A := B)) := by
        rw [h1]; simp [LinearMap.comp_assoc]

/-- **Group Homomorphism Dimension Formula (connected case)**: for a `BialgHom` `φ : B →ₐc[k] A`
where `A` is a finitely generated integral domain over `k = k̄` and `B` is finitely generated over `k`,
letting `K = Ideal.map φ (ker ε_B)` (kernel ideal) and `J = ker φ` (image closure ideal),
we have `algDim (A ⧸ K) + algDim (B ⧸ J) = algDim A`. -/
theorem algDim_ker_add_algDim_image_of_isDomain {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : B →ₐc[k] A) :
    let K : Ideal A := Ideal.map φ.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
    let J : Ideal B := RingHom.ker φ.toAlgHom.toRingHom
    algDim (A ⧸ K) + algDim (B ⧸ J) = algDim A := by
  intro K J
  have hJ_prime : J.IsPrime := by
    have hinj : Function.Injective (Ideal.Quotient.liftₐ J φ.toAlgHom (fun b hb => hb)) := by
      intro x y hxy
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change φ (b₁ - b₂) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hdom : IsDomain (B ⧸ J) := Function.Injective.isDomain _ hinj
    exact (Ideal.Quotient.isDomain_iff_prime J).mp hdom
  have : IsDomain (B ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).mpr hJ_prime
  let ψ : (B ⧸ J) →ₐ[k] A := Ideal.Quotient.liftₐ J φ.toAlgHom (fun b hb => hb)
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change φ (b₁ - b₂) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  obtain ⟨s, hs_ne, hfib⟩ := fiber_dimension_generic (k := k) (B := B ⧸ J) (A := A) ψ hψ_inj
  obtain ⟨y, hys⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (A := B ⧸ J) hs_ne
  obtain ⟨hIy_ntop, hIy_dim⟩ := hfib y hys
  let Iy : Ideal A := Ideal.map ψ.toRingHom (RingHom.ker y.toRingHom)
  have hAy_nt : Nontrivial (A ⧸ Iy) := Ideal.Quotient.nontrivial_iff.mpr hIy_ntop
  obtain ⟨M, _⟩ := Ideal.exists_maximal (A ⧸ Iy)
  obtain ⟨g₀, _⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) (A := A ⧸ Iy) M
  let g : WithConv (A →ₐ[k] k) := WithConv.toConv (g₀.comp (Ideal.Quotient.mkₐ k Iy))
  let yB : WithConv (B →ₐ[k] k) := WithConv.toConv (y.comp (Ideal.Quotient.mkₐ k J))
  have hgφ : WithConv.toConv (g.ofConv.comp φ.toAlgHom) = yB := by
    apply WithConv.ofConv_injective
    ext b
    -- `b - algebraMap k B (yB b)` maps to `0` under `y ∘ mk J`, so its image under `φ` is in `Iy ≤ ker g`!
    have hsub : Ideal.Quotient.mk J (b - algebraMap k B (yB.ofConv b)) ∈ RingHom.ker y.toRingHom := by
      change y (Ideal.Quotient.mk J (b - algebraMap k B (y (Ideal.Quotient.mk J b)))) = 0
      rw [map_sub, map_sub]
      change y (Ideal.Quotient.mk J b) - y (algebraMap k (B ⧸ J) (y (Ideal.Quotient.mk J b))) = 0
      simp [AlgHom.commutes]
    have hmem : φ (b - algebraMap k B (yB.ofConv b)) ∈ Iy := by
      have h1 : ψ (Ideal.Quotient.mk J (b - algebraMap k B (yB.ofConv b))) =
          φ (b - algebraMap k B (yB.ofConv b)) := rfl
      rw [← h1]
      exact Ideal.mem_map_of_mem ψ.toRingHom hsub
    have h0 : g.ofConv (φ (b - algebraMap k B (yB.ofConv b))) = 0 := by
      change g₀ (Ideal.Quotient.mk Iy (φ (b - algebraMap k B (yB.ofConv b)))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [map_sub, map_sub, AlgHomClass.commutes φ, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
    exact h0
  -- Identify `Iy = Ideal.map φ (ker yB)`!
  have hIy_eq : Iy = Ideal.map φ.toAlgHom.toRingHom (RingHom.ker yB.ofConv.toRingHom) := by
    have hker_map : Ideal.map (Ideal.Quotient.mkₐ k J).toRingHom (RingHom.ker yB.ofConv.toRingHom) =
        RingHom.ker y.toRingHom := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]; intro b hb; exact hb
      · intro x hx
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.mem_map_of_mem _ hx
    have hcomp : ψ.toRingHom.comp (Ideal.Quotient.mkₐ k J).toRingHom = φ.toAlgHom.toRingHom := by
      ext b; rfl
    rw [← hcomp, ← Ideal.map_map, hker_map]
  -- Now translate by `rightTransAlgEquiv g`! It maps `Iy` onto `K`!
  have hR_comm : (rightTransAlgEquiv g).toAlgHom.comp φ.toAlgHom =
      φ.toAlgHom.comp (rightTransAlgEquiv yB).toAlgHom := by
    change (rightTransAlgHom g).comp φ.toAlgHom = φ.toAlgHom.comp (rightTransAlgHom yB)
    rw [rightTransAlgHom_comp_bialgHom, hgφ]
  have hmap_ker : Ideal.map (rightTransAlgEquiv yB).toRingHom (RingHom.ker yB.ofConv.toRingHom) =
      RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      change (Bialgebra.counitAlgHom k B) (rightTransAlgHom yB b) = 0
      have h1 := AlgHom.congr_fun (comp_rightTransAlgHom (1 : WithConv (B →ₐ[k] k)) yB) b
      rw [one_mul] at h1
      exact h1.trans hb
    · intro b hb
      let b' := rightTransAlgHom yB⁻¹ b
      have hb' : rightTransAlgHom yB b' = b := by
        change ((rightTransAlgHom yB).comp (rightTransAlgHom yB⁻¹)) b = b
        rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
      have hker : b' ∈ RingHom.ker yB.ofConv.toRingHom := by
        change yB.ofConv b' = 0
        have h1 := AlgHom.congr_fun (comp_rightTransAlgHom (1 : WithConv (B →ₐ[k] k)) yB) b'
        rw [one_mul] at h1
        rw [← h1]
        change (Bialgebra.counitAlgHom k B) (rightTransAlgHom yB b') = 0
        rw [hb']
        exact hb
      rw [← hb']
      exact Ideal.mem_map_of_mem _ hker
  have hmap_Iy : Ideal.map (rightTransAlgEquiv g).toRingHom Iy = K := by
    rw [hIy_eq, Ideal.map_map]
    have hcomp1 : (rightTransAlgEquiv g).toRingHom.comp φ.toAlgHom.toRingHom =
        φ.toAlgHom.toRingHom.comp (rightTransAlgEquiv yB).toRingHom :=
      congrArg AlgHom.toRingHom hR_comm
    rw [hcomp1, ← Ideal.map_map, hmap_ker]
  have hquot_equiv : (A ⧸ Iy) ≃+* (A ⧸ K) := by
    rw [← hmap_Iy]
    exact Ideal.quotientEquiv Iy (Ideal.map (rightTransAlgEquiv g).toRingHom Iy)
      (rightTransAlgEquiv g).toRingEquiv rfl
  rw [← algDim_eq_of_ringEquiv hquot_equiv]
  exact (add_comm _ _).trans hIy_dim.symm

/-- **Group Homomorphism Dimension Formula (general reduced case)**: for any `BialgHom`
`φ : B →ₐc[k] A` where `A` is a reduced finitely generated Hopf algebra over `k = k̄` and `B` is
a finitely generated Hopf algebra over `k`, letting `K = Ideal.map φ (ker ε_B)` (kernel ideal) and
`J = ker φ` (image closure ideal), we have `algDim (A ⧸ K) + algDim (B ⧸ J) = algDim A`. -/
theorem algDim_eq_algDim_ker_add_algDim_image {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : B →ₐc[k] A) :
    let K : Ideal A := Ideal.map φ.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
    let J : Ideal B := RingHom.ker φ.toAlgHom.toRingHom
    algDim (A ⧸ K) + algDim (B ⧸ J) = algDim A := by
  intro K J
  have hntA : Nontrivial A :=
    nontrivial_of_ne 1 0 fun h =>
      one_ne_zero (by rw [← map_one (Bialgebra.counitAlgHom k A), h, map_zero])
  have hnoethA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let p₀ : Ideal A := identityComponentIdeal k A
  have hp₀_min : p₀ ∈ minimalPrimes A := identityComponentIdeal_mem_minimalPrimes k A
  have hp₀_prime : p₀.IsPrime := hp₀_min.1.1
  have : IsDomain (A ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
  let φ₀ : B →ₐc[k] (A ⧸ p₀) := (Bialgebra.Quotient.mkBialgHom p₀).comp φ
  let K₀ : Ideal (A ⧸ p₀) := Ideal.map φ₀.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
  let J₀ : Ideal B := RingHom.ker φ₀.toAlgHom.toRingHom
  have hconn : algDim ((A ⧸ p₀) ⧸ K₀) + algDim (B ⧸ J₀) = algDim (A ⧸ p₀) :=
    algDim_ker_add_algDim_image_of_isDomain φ₀
  -- Step 1: `algDim (A ⧸ p₀) = algDim A` (already proved in `Dimension.lean`!)
  have hdim_A : algDim (A ⧸ p₀) = algDim A :=
    algDim_quotient_identityComponentIdeal (k := k) (A := A)
  -- Helper: `PrimeSpectrum.comap` is strictly monotone for any surjective ring hom
  have hstrict_comap : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Surjective f → StrictMono (PrimeSpectrum.comap f) := by
    intro R S _ _ f hf P Q hPQ
    refine lt_of_le_of_ne (Ideal.comap_mono hPQ.le) fun hEq => hPQ.ne (PrimeSpectrum.ext ?_)
    have hmap := congrArg (Ideal.map f) (congrArg PrimeSpectrum.asIdeal hEq)
    simpa [Ideal.map_comap_of_surjective f hf] using hmap
  -- Nontriviality of `B ⧸ J`, `B ⧸ J₀`, `A ⧸ K`, `A ⧸ (K ⊔ p₀)`
  have hntBJ : Nontrivial (B ⧸ J) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop => ?_
    have h1 : (1 : B) ∈ J := htop.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one φ).symm.trans h1)
  have hntBJ₀ : Nontrivial (B ⧸ J₀) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop => ?_
    have h1 : (1 : B) ∈ J₀ := htop.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one φ₀).symm.trans h1)
  have hK_le_eps : K ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change (Bialgebra.counitAlgHom k A) (φ b) = 0
    have hc := LinearMap.congr_fun φ.counit_comp b
    change Coalgebra.counit (R := k) (φ b) = Coalgebra.counit (R := k) b at hc
    exact hc.trans hb
  have hKp₀_le_eps : K ⊔ p₀ ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
    sup_le hK_le_eps (identityComponentIdeal_le_ker_counit k A)
  have hntAK : Nontrivial (A ⧸ K) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop => ?_
    have h1 : (1 : A) ∈ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
      hK_le_eps (htop.symm ▸ Submodule.mem_top)
    exact one_ne_zero ((map_one (Bialgebra.counitAlgHom k A)).symm.trans h1)
  have hntAKp₀ : Nontrivial (A ⧸ (K ⊔ p₀)) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop => ?_
    have h1 : (1 : A) ∈ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
      hKp₀_le_eps (htop.symm ▸ Submodule.mem_top)
    exact one_ne_zero ((map_one (Bialgebra.counitAlgHom k A)).symm.trans h1)
  -- Step 2: `algDim (B ⧸ J) = algDim (B ⧸ J₀)`!
  have hcomap_equiv : ∀ p ∈ minimalPrimes A,
      ∃ _ : (B ⧸ Ideal.comap φ.toAlgHom.toRingHom p) ≃+* (B ⧸ J₀), True := by
    intro p hp
    have hp_prime : p.IsPrime := hp.1.1
    have hnt : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    obtain ⟨M, _⟩ := Ideal.exists_maximal (A ⧸ p)
    obtain ⟨g₀, _⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) (A := A ⧸ p) M
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (g₀.comp (Ideal.Quotient.mkₐ k p))
    have hp_le_g : p ≤ RingHom.ker g.ofConv.toRingHom := by
      intro a ha
      change g₀ (Ideal.Quotient.mk p a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hmap_p : Ideal.map (rightTransAlgEquiv g).toRingHom p = p₀ := by
      have hcomap_min : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p ∈ minimalPrimes A :=
        (comap_mem_minimalPrimes_iff (rightTransAlgEquiv g⁻¹).toRingEquiv p).mpr hp
      have hcomap_le : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p ≤
          RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
        intro a ha
        have h1 : rightTransAlgHom g⁻¹ a ∈ RingHom.ker g.ofConv.toRingHom := hp_le_g ha
        have h2 := AlgHom.congr_fun (comp_rightTransAlgHom g g⁻¹) a
        rw [mul_inv_cancel] at h2
        exact h2.symm.trans h1
      have hEq : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p = p₀ :=
        eq_identityComponentIdeal_of_mem_minimalPrimes k A hcomap_min hcomap_le
      rw [← hEq]
      ext a
      simp only [Ideal.mem_comap]
      constructor
      · intro ha
        obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv g).toRingHom
          (rightTransAlgEquiv g).surjective).mp ha
        have hcancel : (rightTransAlgEquiv g⁻¹) ((rightTransAlgEquiv g) x) = x := by
          change ((rightTransAlgHom g⁻¹).comp (rightTransAlgHom g)) x = x
          rw [← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]; rfl
        simpa [hcancel] using hx
      · intro ha
        rw [Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv g).toRingHom
          (rightTransAlgEquiv g).surjective]
        refine ⟨rightTransAlgEquiv g⁻¹ a, ha, ?_⟩
        change ((rightTransAlgHom g).comp (rightTransAlgHom g⁻¹)) a = a
        rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
    let y : WithConv (B →ₐ[k] k) := WithConv.toConv (g.ofConv.comp φ.toAlgHom)
    have hR_comm : (rightTransAlgEquiv g).toAlgHom.comp φ.toAlgHom =
        φ.toAlgHom.comp (rightTransAlgEquiv y).toAlgHom :=
      rightTransAlgHom_comp_bialgHom φ g
    have hmap_comap : Ideal.map (rightTransAlgEquiv y).toRingHom (Ideal.comap φ.toAlgHom.toRingHom p) = J₀ := by
      ext b
      constructor
      · intro hb
        obtain ⟨b', hb', rfl⟩ := (Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv y).toRingHom
          (rightTransAlgEquiv y).surjective).mp hb
        change Ideal.Quotient.mk p₀ (φ (rightTransAlgEquiv y b')) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_p]
        have h1 : φ (rightTransAlgEquiv y b') = rightTransAlgEquiv g (φ b') :=
          (AlgHom.congr_fun hR_comm b').symm
        rw [h1]
        exact Ideal.mem_map_of_mem _ hb'
      · intro hb
        rw [Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv y).toRingHom
          (rightTransAlgEquiv y).surjective]
        refine ⟨rightTransAlgEquiv y⁻¹ b, ?_, ?_⟩
        · change φ (rightTransAlgEquiv y⁻¹ b) ∈ p
          have h1 : Ideal.Quotient.mk p₀ (φ b) = 0 := hb
          have h2 : φ b ∈ Ideal.map (rightTransAlgEquiv g).toRingHom p := by
            rw [hmap_p]; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
          obtain ⟨a, ha, hab⟩ := (Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv g).toRingHom
            (rightTransAlgEquiv g).surjective).mp h2
          have hinv : rightTransAlgEquiv g (φ (rightTransAlgEquiv y⁻¹ b)) = φ b := by
            have h3 := AlgHom.congr_fun hR_comm (rightTransAlgEquiv y⁻¹ b)
            have hcancel : rightTransAlgEquiv y (rightTransAlgEquiv y⁻¹ b) = b := by
              change ((rightTransAlgHom y).comp (rightTransAlgHom y⁻¹)) b = b
              rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
            simpa [hcancel] using h3
          have heq : φ (rightTransAlgEquiv y⁻¹ b) = a :=
            (rightTransAlgEquiv g).injective (hinv.trans hab.symm)
          rwa [heq]
        · change ((rightTransAlgHom y).comp (rightTransAlgHom y⁻¹)) b = b
          rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
    refine ⟨?_, trivial⟩
    rw [← hmap_comap]
    exact Ideal.quotientEquiv _ _ (rightTransAlgEquiv y).toRingEquiv rfl
  have hdim_B : algDim (B ⧸ J) = algDim (B ⧸ J₀) := by
    have hle1 : algDim (B ⧸ J₀) ≤ algDim (B ⧸ J) := by
      have hJle : J ≤ J₀ := by
        intro b hb
        change Ideal.Quotient.mk p₀ (φ b) = 0
        rw [show φ b = 0 from hb, map_zero]
      let π : (B ⧸ J) →+* (B ⧸ J₀) := Ideal.Quotient.factor hJle
      have hkrull : ringKrullDim (B ⧸ J₀) ≤ ringKrullDim (B ⧸ J) :=
        Order.krullDim_le_of_strictMono (PrimeSpectrum.comap π)
          (hstrict_comap π (Ideal.Quotient.factor_surjective hJle))
      exact (algDim_le_iff (k := k)).mpr hkrull
    have hle2 : algDim (B ⧸ J) ≤ algDim (B ⧸ J₀) := by
      apply (algDim_le_iff (k := k)).mpr
      have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
      have : Nonempty (PrimeSpectrum (B ⧸ J)) := inferInstance
      rw [ringKrullDim, Order.krullDim_eq_iSup_length, ringKrullDim_eq_algDim (k := k)]
      refine WithBot.coe_le_coe.mpr (ciSup_le fun s => ?_)
      let Q : Ideal B := Ideal.comap (Ideal.Quotient.mk J) (s 0).asIdeal
      have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
      have hJ_le_Q : J ≤ Q := by
        intro b hb; change Ideal.Quotient.mk J b ∈ (s 0).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]; exact (s 0).asIdeal.zero_mem
      have hex_p : ∃ p ∈ minimalPrimes A, Ideal.comap φ.toAlgHom.toRingHom p ≤ Q := by
        by_contra hnone
        push Not at hnone
        simp only [not_le_iff_exists_mem_notMem] at hnone
        choose b hb using hnone
        let S : Finset (Ideal A) := hfin.toFinset
        let prod_b : B := ∏ p ∈ S.attach, b p.1 (hfin.mem_toFinset.mp p.2)
        have hprod_not : prod_b ∉ Q := by
          have hfinset_not : ∀ (T : Finset (Ideal A)) (hT : ∀ p ∈ T, p ∈ minimalPrimes A),
              ∏ p ∈ T.attach, b p.1 (hT p.1 p.2) ∉ Q := by
            intro T
            induction T using Finset.induction with
            | empty =>
              intro _ h1
              simp only [Finset.attach_empty, Finset.prod_empty] at h1
              exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
            | insert x t hx ih =>
              intro hT hmem
              have hprod_eq : ∏ p ∈ (insert x t).attach, b p.1 (hT p.1 p.2) =
                  b x (hT x (Finset.mem_insert_self x t)) *
                  ∏ p ∈ t.attach, b p.1 (hT p.1 (Finset.mem_insert_of_mem p.2)) := by
                classical
                have h1 := Finset.prod_insert (a := (⟨x, Finset.mem_insert_self x t⟩ : {p // p ∈ insert x t}))
                  (s := t.attach.image fun p => ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
                  (f := fun p : {p // p ∈ insert x t} => b p.1 (hT p.1 p.2))
                  (by
                    intro hIn
                    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hIn
                    have hval : p.1 = x := congrArg (fun u : {q // q ∈ insert x t} => u.1) hp
                    exact hx (hval ▸ p.2))
                have hset : insert (⟨x, Finset.mem_insert_self x t⟩ : {p // p ∈ insert x t})
                    (t.attach.image fun p => ⟨p.1, Finset.mem_insert_of_mem p.2⟩) = (insert x t).attach := by
                  ext ⟨p, hp⟩
                  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, iff_true]
                  rcases Finset.mem_insert.mp hp with rfl | hpt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨⟨p, hpt⟩, rfl⟩
                rw [hset] at h1
                rw [h1, Finset.prod_image (by
                  rintro ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ hEq
                  dsimp only at hEq
                  exact Subtype.ext (congrArg (fun u : {q // q ∈ insert x t} => u.1) hEq))]
              rw [hprod_eq] at hmem
              rcases hQ_prime.mem_or_mem hmem with h1 | h2
              · exact (hb x (hT x (Finset.mem_insert_self x t))).2 h1
              · exact ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)) h2
          exact hfinset_not S (fun p hp => hfin.mem_toFinset.mp hp)
        have hprod_ker : prod_b ∈ J := by
          change φ prod_b = 0
          have hnil : IsNilpotent (φ prod_b) := by
            rw [← mem_nilradical, nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
            intro P ⟨_, hP_prime⟩
            obtain ⟨p, hp_min, hpP⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
            have hpS : (⟨p, hfin.mem_toFinset.mpr hp_min⟩ : {x // x ∈ S}) ∈ S.attach :=
              Finset.mem_attach _ _
            have hdvd : b p hp_min ∣ prod_b :=
              Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} => b x.1 (hfin.mem_toFinset.mp x.2)) hpS
            obtain ⟨c, hc⟩ := hdvd
            rw [hc, map_mul]
            exact Ideal.mul_mem_right _ P (hpP (hb p hp_min).1)
          exact hnil.eq_zero
        exact hprod_not (hJ_le_Q hprod_ker)
      obtain ⟨p, hp_min, hpQ⟩ := hex_p
      obtain ⟨e, _⟩ := hcomap_equiv p hp_min
      let Jp := Ideal.comap φ.toAlgHom.toRingHom p
      have hnt_p : Nontrivial (B ⧸ Jp) :=
        Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.comap (f := φ.toAlgHom.toRingHom) (hK := hp_min.1.1)).ne_top
      have : Nonempty (PrimeSpectrum (B ⧸ Jp)) := inferInstance
      have hdim_p : ringKrullDim (B ⧸ Jp) = (algDim (B ⧸ J₀) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_algDim (k := k), algDim_eq_of_ringEquiv e]
      let s' : LTSeries (PrimeSpectrum (B ⧸ Jp)) :=
        { length := s.length
          toFun := fun i =>
            ⟨Ideal.map (Ideal.Quotient.mk Jp) (Ideal.comap (Ideal.Quotient.mk J) (s i).asIdeal), by
              have hle : Jp ≤ Ideal.comap (Ideal.Quotient.mk J) (s i).asIdeal :=
                hpQ.trans (Ideal.comap_mono (s.monotone (Fin.zero_le i)))
              exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
                (by simpa [Ideal.mk_ker] using hle)⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            have hle_i : Jp ≤ Ideal.comap (Ideal.Quotient.mk J) (s i.castSucc).asIdeal :=
              hpQ.trans (Ideal.comap_mono (s.monotone (Fin.zero_le _)))
            have hle_s : Jp ≤ Ideal.comap (Ideal.Quotient.mk J) (s i.succ).asIdeal :=
              hpQ.trans (Ideal.comap_mono (s.monotone (Fin.zero_le _)))
            change Ideal.map (Ideal.Quotient.mk Jp) (Ideal.comap (Ideal.Quotient.mk J) (s i.castSucc).asIdeal) <
              Ideal.map (Ideal.Quotient.mk Jp) (Ideal.comap (Ideal.Quotient.mk J) (s i.succ).asIdeal)
            refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hlt.le)) ?_
            intro hEq
            have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk Jp)) hEq
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle_i, sup_eq_left.mpr hle_s] at hcomap
            have hmap := congrArg (Ideal.map (Ideal.Quotient.mk J)) hcomap
            rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
            exact hlt.ne hmap }
      have hle_wb : ((s.length : ℕ∞) : WithBot ℕ∞) ≤ (algDim (B ⧸ J₀) : WithBot ℕ∞) := by
        rw [← hdim_p, ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun t : LTSeries (PrimeSpectrum (B ⧸ Jp)) => (t.length : ℕ∞)) s')
      exact WithBot.coe_le_coe.mp hle_wb
    exact le_antisymm hle2 hle1
  -- Step 3: `algDim (A ⧸ K) = algDim ((A ⧸ p₀) ⧸ K₀)`!
  have hK₀_equiv : ((A ⧸ p₀) ⧸ K₀) ≃+* (A ⧸ (K ⊔ p₀)) := by
    have hK₀_eq : K₀ = Ideal.map (Ideal.Quotient.mk p₀) (K ⊔ p₀) := by
      change Ideal.map ((Ideal.Quotient.mk p₀).comp φ.toAlgHom.toRingHom)
        (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom) = _
      rw [← Ideal.map_map, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq]
    rw [hK₀_eq]
    exact DoubleQuot.quotQuotEquivQuotOfLE le_sup_right
  have hdim_K : algDim (A ⧸ K) = algDim ((A ⧸ p₀) ⧸ K₀) := by
    rw [algDim_eq_of_ringEquiv hK₀_equiv]
    have hle1 : algDim (A ⧸ (K ⊔ p₀)) ≤ algDim (A ⧸ K) := by
      let π : (A ⧸ K) →+* (A ⧸ (K ⊔ p₀)) := Ideal.Quotient.factor le_sup_left
      exact (algDim_le_iff (k := k)).mpr
        (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap π)
          (hstrict_comap π (Ideal.Quotient.factor_surjective le_sup_left)))
    have hle2 : algDim (A ⧸ K) ≤ algDim (A ⧸ (K ⊔ p₀)) := by
      apply (algDim_le_iff (k := k)).mpr
      have : Nonempty (PrimeSpectrum (A ⧸ K)) := inferInstance
      rw [ringKrullDim, Order.krullDim_eq_iSup_length, ringKrullDim_eq_algDim (k := k)]
      refine WithBot.coe_le_coe.mpr (ciSup_le fun s => ?_)
      let Q : Ideal A := Ideal.comap (Ideal.Quotient.mk K) (s 0).asIdeal
      have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
      have hK_le_Q : K ≤ Q := by
        intro a ha; change Ideal.Quotient.mk K a ∈ (s 0).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact (s 0).asIdeal.zero_mem
      obtain ⟨p, hp_min, hp_le_Q⟩ := Ideal.exists_minimalPrimes_le (J := Q) bot_le
      have hKp_le_Q : K ⊔ p ≤ Q := sup_le hK_le_Q hp_le_Q
      have hntQ : Nontrivial (A ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ_prime.ne_top
      obtain ⟨M, _⟩ := Ideal.exists_maximal (A ⧸ Q)
      obtain ⟨g₀, _⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) (A := A ⧸ Q) M
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (g₀.comp (Ideal.Quotient.mkₐ k Q))
      have hQ_le_g : Q ≤ RingHom.ker g.ofConv.toRingHom := by
        intro a ha; change g₀ (Ideal.Quotient.mk Q a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      have hgφ : WithConv.toConv (g.ofConv.comp φ.toAlgHom) = 1 := by
        apply WithConv.ofConv_injective; ext b
        have hsub : b - algebraMap k B (Bialgebra.counitAlgHom k B b) ∈
            RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
          change (Bialgebra.counitAlgHom k B) (b - algebraMap k B (Bialgebra.counitAlgHom k B b)) = 0
          simp
        have hmem : φ (b - algebraMap k B (Bialgebra.counitAlgHom k B b)) ∈ K :=
          Ideal.mem_map_of_mem _ hsub
        have h0 : g.ofConv (φ (b - algebraMap k B (Bialgebra.counitAlgHom k B b))) = 0 :=
          hQ_le_g (hK_le_Q hmem)
        rw [map_sub, map_sub, AlgHomClass.commutes φ, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
        exact h0
      have hR_fix_φ : (rightTransAlgEquiv g).toAlgHom.comp φ.toAlgHom = φ.toAlgHom := by
        change (rightTransAlgHom g).comp φ.toAlgHom = φ.toAlgHom
        rw [rightTransAlgHom_comp_bialgHom, hgφ, rightTransAlgHom_one, AlgHom.comp_id]
      have hmap_K : Ideal.map (rightTransAlgEquiv g).toRingHom K = K := by
        have hcomp : (rightTransAlgEquiv g).toRingHom.comp φ.toAlgHom.toRingHom = φ.toAlgHom.toRingHom :=
          congrArg AlgHom.toRingHom hR_fix_φ
        dsimp [K]
        rw [Ideal.map_map]
        exact congrArg (fun f : B →+* A => Ideal.map f (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)) hcomp
      have hmap_p : Ideal.map (rightTransAlgEquiv g).toRingHom p = p₀ := by
        have hcomap_min : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p ∈ minimalPrimes A :=
          (comap_mem_minimalPrimes_iff (rightTransAlgEquiv g⁻¹).toRingEquiv p).mpr hp_min
        have hcomap_le : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p ≤
            RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
          intro a ha
          have h1 : rightTransAlgHom g⁻¹ a ∈ RingHom.ker g.ofConv.toRingHom :=
            hQ_le_g (hp_le_Q ha)
          have h2 := AlgHom.congr_fun (comp_rightTransAlgHom g g⁻¹) a
          rw [mul_inv_cancel] at h2
          exact h2.symm.trans h1
        have hEq : Ideal.comap (rightTransAlgEquiv g⁻¹).toRingHom p = p₀ :=
          eq_identityComponentIdeal_of_mem_minimalPrimes k A hcomap_min hcomap_le
        rw [← hEq]
        ext a
        simp only [Ideal.mem_comap]
        constructor
        · intro ha
          obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv g).toRingHom
            (rightTransAlgEquiv g).surjective).mp ha
          have hcancel : (rightTransAlgEquiv g⁻¹) ((rightTransAlgEquiv g) x) = x := by
            change ((rightTransAlgHom g⁻¹).comp (rightTransAlgHom g)) x = x
            rw [← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]; rfl
          simpa [hcancel] using hx
        · intro ha
          rw [Ideal.mem_map_iff_of_surjective (rightTransAlgEquiv g).toRingHom
            (rightTransAlgEquiv g).surjective]
          refine ⟨rightTransAlgEquiv g⁻¹ a, ha, ?_⟩
          change ((rightTransAlgHom g).comp (rightTransAlgHom g⁻¹)) a = a
          rw [← rightTransAlgHom_mul, mul_inv_cancel, rightTransAlgHom_one]; rfl
      have hmap_sup : Ideal.map (rightTransAlgEquiv g).toRingHom (K ⊔ p) = K ⊔ p₀ := by
        rw [Ideal.map_sup, hmap_K, hmap_p]
      have hequiv_Kp : (A ⧸ (K ⊔ p)) ≃+* (A ⧸ (K ⊔ p₀)) := by
        rw [← hmap_sup]
        exact Ideal.quotientEquiv _ _ (rightTransAlgEquiv g).toRingEquiv rfl
      let Kp := K ⊔ p
      have hnt_Kp : Nontrivial (A ⧸ Kp) :=
        Ideal.Quotient.nontrivial_iff.mpr (fun htop => hQ_prime.ne_top (top_unique (htop ▸ hKp_le_Q)))
      have : Nonempty (PrimeSpectrum (A ⧸ Kp)) := inferInstance
      have hdim_Kp : ringKrullDim (A ⧸ Kp) = (algDim (A ⧸ (K ⊔ p₀)) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_algDim (k := k), algDim_eq_of_ringEquiv hequiv_Kp]
      let s' : LTSeries (PrimeSpectrum (A ⧸ Kp)) :=
        { length := s.length
          toFun := fun i =>
            ⟨Ideal.map (Ideal.Quotient.mk Kp) (Ideal.comap (Ideal.Quotient.mk K) (s i).asIdeal), by
              have hle : Kp ≤ Ideal.comap (Ideal.Quotient.mk K) (s i).asIdeal :=
                hKp_le_Q.trans (Ideal.comap_mono (s.monotone (Fin.zero_le i)))
              exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
                (by simpa [Ideal.mk_ker] using hle)⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            have hle_i : Kp ≤ Ideal.comap (Ideal.Quotient.mk K) (s i.castSucc).asIdeal :=
              hKp_le_Q.trans (Ideal.comap_mono (s.monotone (Fin.zero_le _)))
            have hle_s : Kp ≤ Ideal.comap (Ideal.Quotient.mk K) (s i.succ).asIdeal :=
              hKp_le_Q.trans (Ideal.comap_mono (s.monotone (Fin.zero_le _)))
            change Ideal.map (Ideal.Quotient.mk Kp) (Ideal.comap (Ideal.Quotient.mk K) (s i.castSucc).asIdeal) <
              Ideal.map (Ideal.Quotient.mk Kp) (Ideal.comap (Ideal.Quotient.mk K) (s i.succ).asIdeal)
            refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hlt.le)) ?_
            intro hEq
            have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk Kp)) hEq
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle_i, sup_eq_left.mpr hle_s] at hcomap
            have hmap := congrArg (Ideal.map (Ideal.Quotient.mk K)) hcomap
            rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
              Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
            exact hlt.ne hmap }
      have hle_wb : ((s.length : ℕ∞) : WithBot ℕ∞) ≤ (algDim (A ⧸ (K ⊔ p₀)) : WithBot ℕ∞) := by
        rw [← hdim_Kp, ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun t : LTSeries (PrimeSpectrum (A ⧸ Kp)) => (t.length : ℕ∞)) s')
      exact WithBot.coe_le_coe.mp hle_wb
    exact le_antisymm hle2 hle1
  rw [hdim_K, hdim_B, ← hdim_A]
  exact hconn

end FiberDimension


end FiberDimensionModule

end GroupScheme

end AlgebraicGeometry
