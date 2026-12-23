/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.GIT.CellPlace
import AlgGroups.Structure.GIT.SignLemma
import AlgGroups.Structure.Kempf.RationalRep
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The Hilbert–Mumford theorem

`G = Spec A` is a connected reductive group over `k = k̄`.

* `exists_cochar_of_place`: let `x : A → K` be a generic point of `G` and `O ⊆ K` a valuation ring. If the coordinates of `x · w₁` lie in `O` and those of
  `x · w₂` in the maximal ideal of `O`, then some cocharacter `γ` of `G` has only weights `≥ 0` in `w₁` and only weights `> 0` in `w₂`.

No decomposition `G(K) = G(O) T(K) G(O)` is proved in general; what is used is that some translate of `x` by elements of `G(k)` lies in `U⁻(O) T(K) U(O)`. This
translate is one for which a matrix coefficient of a highest weight vector of weight `2ρ` has maximal valuation.
-/

set_option linter.unusedSectionVars false

universe u v w

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Coef

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The matrix coefficient `g ↦ φ(ρ(g) v)`. -/
noncomputable def coef (hρ : IsRational ρ) (φ : Module.Dual k V) (v : V) : A := (hρ φ v).choose

theorem ofConv_coef (hρ : IsRational ρ) (φ : Module.Dual k V) (v : V) (g : WithConv (A →ₐ[k] k)) : g.ofConv (coef hρ φ v) = φ (ρ g v) :=
  ((hρ φ v).choose_spec g).symm

variable [Algebra.FiniteType k A] [_root_.IsReduced A]

theorem coef_add_left (hρ : IsRational ρ) (φ φ' : Module.Dual k V) (v : V) : coef hρ (φ + φ') v = coef hρ φ v + coef hρ φ' v :=
  eq_of_forall_point (k := k) fun g => by simp only [map_add, ofConv_coef, LinearMap.add_apply]

theorem coef_add_right (hρ : IsRational ρ) (φ : Module.Dual k V) (v v' : V) : coef hρ φ (v + v') = coef hρ φ v + coef hρ φ v' :=
  eq_of_forall_point (k := k) fun g => by simp only [map_add, ofConv_coef]

theorem coef_smul_left (hρ : IsRational ρ) (r : k) (φ : Module.Dual k V) (v : V) : coef hρ (r • φ) v = r • coef hρ φ v :=
  eq_of_forall_point (k := k) fun g => by simp only [map_smul, ofConv_coef, LinearMap.smul_apply]

theorem coef_smul_right (hρ : IsRational ρ) (r : k) (φ : Module.Dual k V) (v : V) : coef hρ φ (r • v) = r • coef hρ φ v :=
  eq_of_forall_point (k := k) fun g => by simp only [map_smul, ofConv_coef]

theorem coef_zero_left (hρ : IsRational ρ) (v : V) : coef hρ 0 v = 0 := by
  have := coef_smul_left hρ 0 0 v; rwa [zero_smul, zero_smul] at this

theorem coef_zero_right (hρ : IsRational ρ) (φ : Module.Dual k V) : coef hρ φ 0 = 0 := by
  have := coef_smul_right hρ 0 φ 0; rwa [zero_smul, zero_smul] at this

/-- **Some matrix coefficient of `φ` and `v` has maximal valuation**, up to translation by elements of `G(k)`, in a simple module. -/
theorem exists_max_translate [FiniteDimensional k V] [IsDomain A] (hρ : IsRational ρ) (hs : NoSub ρ) {φ : Module.Dual k V} (hφ : φ ≠ 0) {v : V} (hv : v ≠ 0)
    {K : Type*} [Field K] [Algebra k K] (x : A →ₐ[k] K) (hx : Function.Injective x) (O : ValuationSubring K) (hO : ∀ r : k, algebraMap k K r ∈ O) :
    ∃ g₁ g₂ : WithConv (A →ₐ[k] k), x (coef hρ (φ ∘ₗ ρ g₁) (ρ g₂ v)) ≠ 0 ∧
      ∀ φ' v', O.valuation (x (coef hρ φ' v')) ≤ O.valuation (x (coef hρ (φ ∘ₗ ρ g₁) (ρ g₂ v))) := by
  classical
  let S₂ : Set V := Set.range fun g => ρ g v
  let S₁ : Set (Module.Dual k V) := Set.range fun g => φ ∘ₗ ρ g
  have h2 : Submodule.span k S₂ = ⊤ := by
    refine (hs _ fun g w hw => ?_).resolve_left fun h => hv ?_
    · induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨g', rfl⟩ := hw; exact Submodule.subset_span ⟨g * g', by change ρ (g * g') v = _; rw [map_mul]; rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · rw [← Submodule.mem_bot k, ← h]; exact Submodule.subset_span ⟨1, by simp⟩
  have h1 : Submodule.span k S₁ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k S₁)]
    have : (Submodule.span k S₁).dualCoannihilator = ⊥ := by
      refine (hs _ fun g w hw => ?_).resolve_right fun h => hφ ?_
      · rw [Submodule.mem_dualCoannihilator] at hw ⊢
        intro ψ hψ
        induction hψ using Submodule.span_induction with
        | mem ψ hψ =>
          obtain ⟨g', rfl⟩ := hψ
          have := hw _ (Submodule.subset_span ⟨g' * g, rfl⟩)
          rw [LinearMap.comp_apply, map_mul] at this
          exact this
        | zero => rfl
        | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
        | smul r x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
      · ext w
        have hw : w ∈ (Submodule.span k S₁).dualCoannihilator := h ▸ trivial
        exact (Submodule.mem_dualCoannihilator _).1 hw _ (Submodule.subset_span ⟨1, by change φ ∘ₗ ρ 1 = φ; rw [map_one]; rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  obtain ⟨T₁, hT₁, hsp1, hli1⟩ := exists_linearIndependent k S₁
  obtain ⟨T₂, hT₂, hsp2, hli2⟩ := exists_linearIndependent k S₂
  have hf1 : T₁.Finite := hli1.setFinite
  have hf2 : T₂.Finite := hli2.setFinite
  rw [h1] at hsp1
  rw [h2] at hsp2
  have hn1 : T₁.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Submodule.span_empty] at hsp1
    exact hφ ((Submodule.mem_bot k).1 (hsp1 ▸ trivial))
  have hn2 : T₂.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Submodule.span_empty] at hsp2
    exact hv ((Submodule.mem_bot k).1 (hsp2 ▸ trivial))
  obtain ⟨⟨φ₀, v₀⟩, h0, hmax⟩ := (hf1.toFinset ×ˢ hf2.toFinset).exists_max_image (fun z => O.valuation (x (coef hρ z.1 z.2)))
    (Finset.Nonempty.product (by simpa using hn1) (by simpa using hn2))
  rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at h0
  have hk : ∀ (r : k) (z : A) (M : O.ValueGroup), O.valuation (x z) ≤ M → O.valuation (x (r • z)) ≤ M := fun r z M hz => by
    rw [map_smul, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO r))).trans hz
  have hall : ∀ φ' v', O.valuation (x (coef hρ φ' v')) ≤ O.valuation (x (coef hρ φ₀ v₀)) := by
    intro φ' v'
    have hφ' : φ' ∈ Submodule.span k T₁ := hsp1 ▸ trivial
    have hv' : v' ∈ Submodule.span k T₂ := hsp2 ▸ trivial
    induction hφ' using Submodule.span_induction with
    | mem φ' hφ' =>
      induction hv' using Submodule.span_induction with
      | mem v' hv' => exact hmax (φ', v') (Finset.mem_product.2 ⟨hf1.mem_toFinset.2 hφ', hf2.mem_toFinset.2 hv'⟩)
      | zero => rw [coef_zero_right, map_zero, map_zero]; exact zero_le
      | add y z _ _ hy hz => rw [coef_add_right, map_add]; exact O.valuation.map_add_le hy hz
      | smul r y _ hy => rw [coef_smul_right]; exact hk _ _ _ hy
    | zero => rw [coef_zero_left, map_zero, map_zero]; exact zero_le
    | add y z _ _ hy hz => rw [coef_add_left, map_add]; exact O.valuation.map_add_le hy hz
    | smul r y _ hy => rw [coef_smul_left]; exact hk _ _ _ hy
  obtain ⟨g₁, rfl⟩ := hT₁ h0.1
  obtain ⟨g₂, rfl⟩ := hT₂ h0.2
  refine ⟨g₁, g₂, fun hzero => ?_, hall⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k V, ψ v ≠ 0 := by
    by_contra! h; exact hv ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  have h3 := hall ψ v
  change O.valuation _ ≤ O.valuation (x (coef hρ (φ ∘ₗ ρ g₁) (ρ g₂ v))) at h3
  rw [hzero, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h3
  have h4 : coef hρ ψ v = 0 := hx (h3.trans (map_zero x).symm)
  have h5 := ofConv_coef hρ ψ v 1
  rw [h4, map_zero, map_one] at h5
  exact hψ h5.symm

theorem trans_coef (hρ : IsRational ρ) (g₁ g₂ : WithConv (A →ₐ[k] k)) (φ : Module.Dual k V) (v : V) :
    leftTransAlgHom g₁ (rightTransAlgHom g₂ (coef hρ φ v)) = coef hρ (φ ∘ₗ ρ g₁) (ρ g₂ v) := by
  refine eq_of_forall_point (k := k) fun h => ?_
  have h1 := AlgHom.congr_fun (comp_leftTransAlgHom h g₁) (rightTransAlgHom g₂ (coef hρ φ v))
  have h2 := AlgHom.congr_fun (comp_rightTransAlgHom (g₁ * h) g₂) (coef hρ φ v)
  refine (h1.trans h2).trans ?_
  rw [ofConv_coef, ofConv_coef, map_mul, map_mul]; rfl

theorem trans_injective (g₁ g₂ : WithConv (A →ₐ[k] k)) : Function.Injective ((leftTransAlgHom (k := k) (A := A) g₁).comp (rightTransAlgHom g₂)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine eq_of_forall_point (k := k) fun h => ?_
  have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (g₁⁻¹ * h * g₂⁻¹) g₁) (rightTransAlgHom g₂ a)
  have h2 := AlgHom.congr_fun (comp_rightTransAlgHom (g₁ * (g₁⁻¹ * h * g₂⁻¹)) g₂) a
  have h3 : (g₁⁻¹ * h * g₂⁻¹).ofConv (leftTransAlgHom g₁ (rightTransAlgHom g₂ a)) = (g₁ * (g₁⁻¹ * h * g₂⁻¹) * g₂).ofConv a := h1.trans h2
  rw [show g₁ * (g₁⁻¹ * h * g₂⁻¹) * g₂ = h by group, show leftTransAlgHom g₁ (rightTransAlgHom g₂ a) = 0 from ha, map_zero] at h3
  rw [← h3, map_zero]

end Coef

section Torus

variable {I : Ideal A} [I.IsHopfIdeal k] {K : Type*} [Field K] [Algebra k K]

/-- The value of the characters of `T` at a `K`-point of `T`. -/
noncomputable def charHom (ξ : A →ₐ[k] K) (hξ : ∀ a ∈ I, ξ a = 0) : Multiplicative (CharLattice k I) →* K where
  toFun m := Ideal.Quotient.liftₐ I ξ hξ (Additive.toMul (Multiplicative.toAdd m)).val
  map_one' := by simp
  map_mul' m n := by simp

/-- A regular function on `G` which extends the character `χ` of `T`. -/
noncomputable def torusCharFun (χ : CharLattice k I) : A := (Ideal.Quotient.mk_surjective (I := I) (Additive.toMul χ).val).choose

theorem charHom_eq (ξ : A →ₐ[k] K) (hξ : ∀ a ∈ I, ξ a = 0) (χ : CharLattice k I) : charHom ξ hξ (.ofAdd χ) = ξ (torusCharFun χ) := by
  change Ideal.Quotient.liftₐ I ξ hξ (Additive.toMul χ).val = _
  rw [← (Ideal.Quotient.mk_surjective (I := I) (Additive.toMul χ).val).choose_spec]; rfl

theorem ofConv_torusCharFun (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (χ : CharLattice k I) :
    t.ofConv (torusCharFun χ) = torusPtChar I t ht (.ofAdd χ) := by
  rw [torusPtChar_ofAdd, ← (Ideal.Quotient.mk_surjective (I := I) (Additive.toMul χ).val).choose_spec]; rfl

theorem charHom_ne_zero (ξ : A →ₐ[k] K) (hξ : ∀ a ∈ I, ξ a = 0) (χ : CharLattice k I) : charHom ξ hξ (.ofAdd χ) ≠ 0 := fun h => by
  have : charHom ξ hξ (.ofAdd χ) * charHom ξ hξ (.ofAdd (-χ)) = 1 := by rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this

variable [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- A linear map which vanishes on all weight spaces but one is an eigenvector of the torus. -/
theorem map_torus_of_vanish (hT : IsTorus k (Spec[k] (A ⧸ I))) (hρ : IsRational ρ) {N : Type*} [AddCommGroup N] [Module k N]
    (f : V →ₗ[k] N) {μ : CharLattice k I} (hf : ∀ ν ≠ μ, ∀ w ∈ wt I ρ ν, f w = 0) (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (w : V) :
    f (ρ t w) = torusPtChar I t ht (.ofAdd μ) • f w := by
  obtain ⟨S, z, hz, rfl⟩ := exists_wt_decomp hT hρ w
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hz ν t ht, map_smul]
  by_cases h : ν = μ
  · rw [h]
  · rw [hf ν h _ (hz ν), smul_zero, smul_zero]

/-- A sum of weight vectors of weights `χ` with `n ≤ ⟨χ, γ⟩`. -/
theorem weightGE_sum (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ) (S : Finset (CharLattice k I)) (z : CharLattice k I → V)
    (hz : ∀ μ, z μ ∈ wt I ρ μ) (n : ℤ) (h : ∀ μ ∈ S, z μ ≠ 0 → n ≤ cocharLatticeOf I γ hγ μ) : WeightGE ρ γ n (∑ μ ∈ S, z μ) := by
  intro f
  refine ⟨∑ μ ∈ S, Polynomial.C (f (z μ)) * Polynomial.X ^ (cocharLatticeOf I γ hγ μ - n).toNat, fun s => ?_⟩
  rw [map_sum, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [hz μ _ (cocharEval_kills I γ hγ s), torusPtChar_cocharEval _ _ hγ, map_smul, smul_eq_mul]
  by_cases h0 : z μ = 0
  · rw [h0, map_zero]; simp
  · have h1 := h μ hμ h0
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h2 : (s : k) ^ cocharLatticeOf I γ hγ μ = (s : k) ^ n * (s : k) ^ (cocharLatticeOf I γ hγ μ - n).toNat := by
      rw [← zpow_natCast, ← zpow_add₀ s.ne_zero]; congr 1; omega
    rw [h2]; ring

end Torus

/-- Homomorphisms to a field map integral elements into a valuation ring which contains the image of the base. -/
theorem mem_of_isIntegral_adjoin {D : Type*} [CommRing D] [Algebra k D] (L : Set D) {K : Type*} [Field K] [Algebra k K] (f : D →ₐ[k] K)
    (O : ValuationSubring K) (hO : ∀ r : k, algebraMap k K r ∈ O) (hL : ∀ l ∈ L, f l ∈ O) {d : D} (hd : _root_.IsIntegral (Algebra.adjoin k L) d) :
    f d ∈ O := by
  have h1 : ∀ s ∈ Algebra.adjoin k L, f s ∈ O := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact hL s hs
    | algebraMap r => rw [AlgHom.commutes]; exact hO r
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let f' : Algebra.adjoin k L →+* O := ((f : D →+* K).comp (Algebra.adjoin k L).subtype).codRestrict O fun s => h1 s.1 s.2
  obtain ⟨p, hp, hp0⟩ := hd
  have h2 : _root_.IsIntegral O (f d) := by
    refine ⟨p.map f', hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h3 := congrArg (f : D →+* K) hp0
    rw [Polynomial.hom_eval₂, map_zero] at h3
    exact h3
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [← hy]; exact y.2

section Core

variable [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- Polynomial identities, in the form needed below. -/
def GenericFactor (I : Ideal A) (c : Cocharacter k (Spec[k] A)) {K : Type u} [Field K] [Algebra k K] (ξq ξt ξu x : A →ₐ[k] K) : Prop :=
  ∀ P : MvPolynomial (Fin 4 × A) k, (∀ q t u : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) q → KillsIdeal k A I t →
    KillsIdeal k A (dynamicUnipotentIdeal k A c) u → MvPolynomial.aeval (fun i => (![q, t, u, q * t * u] i.1).ofConv i.2) P = 0) →
    MvPolynomial.aeval (fun i => ![ξq, ξt, ξu, x] i.1 i.2) P = 0

variable {c : Cocharacter k (Spec[k] A)} {K : Type u} [Field K] [Algebra k K] {ξq ξt ξu x : A →ₐ[k] K}

/-- The weight components of `t u · w`, in terms of `q` and `g · w`. -/
theorem GenericFactor.weight_eq (hP : GenericFactor I c ξq ξt ξu x) (hT : IsTorus k (Spec[k] (A ⧸ I))) (hξt : ∀ a ∈ I, ξt a = 0)
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) W} (hρ : IsRational ρ) (w : W)
    (ψ : Module.Dual k W) {μ : CharLattice k I} (hψ : ∀ ν ≠ μ, ∀ z ∈ wt I ρ ν, ψ z = 0) :
    charHom ξt hξt (.ofAdd μ) * ξu (coef hρ ψ w) = ∑ i, ξq (HopfAlgebra.antipode k (coef hρ ψ (Module.finBasis k W i))) *
      x (coef hρ ((Module.finBasis k W).coord i) w) := by
  classical
  let e := Module.finBasis k W
  have h1 := hP (MvPolynomial.X (1, torusCharFun μ) * MvPolynomial.X (2, coef hρ ψ w) -
    ∑ i, MvPolynomial.X (0, HopfAlgebra.antipode k (coef hρ ψ (e i))) * MvPolynomial.X (3, coef hρ (e.coord i) w)) fun q t u hq ht hu => by
      simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X]
      change t.ofConv _ * u.ofConv _ - ∑ i, q⁻¹.ofConv (coef hρ ψ (e i)) * (q * t * u).ofConv _ = 0
      simp only [ofConv_coef, ofConv_torusCharFun t ht]
      have h2 : ρ (q * t * u) w = ∑ i, e.coord i (ρ (q * t * u) w) • e i := (e.sum_repr _).symm
      have h3 : ψ (ρ (t * u) w) = ∑ i, ψ (ρ q⁻¹ (e i)) * e.coord i (ρ (q * t * u) w) := by
        have h4 : ρ (t * u) w = ρ q⁻¹ (ρ (q * t * u) w) := by rw [← mul_apply_eq_comp, ← map_mul]; congr 2; group
        rw [h4, h2, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h2, map_smul, map_smul, smul_eq_mul, mul_comm]
      rw [← h3, map_mul, mul_apply_eq_comp, map_torus_of_vanish hT hρ ψ hψ t ht, smul_eq_mul, sub_self]
  simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X] at h1
  change ξt _ * ξu _ - ∑ i, ξq _ * x _ = 0 at h1
  rw [charHom_eq, sub_eq_zero.1 h1]

/-- **The weight components.** If the coordinates of `x · w` lie in an `O`-submodule `M` of `K`, then so do those of the weight components of `t u · w`. -/
theorem GenericFactor.weight_mem (hP : GenericFactor I c ξq ξt ξu x) (hT : IsTorus k (Spec[k] (A ⧸ I))) (hξt : ∀ a ∈ I, ξt a = 0)
    (O : ValuationSubring K) (hq : ∀ a, ξq a ∈ O) {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) W} (hρ : IsRational ρ) (w : W) (M : Submodule O K) (hM : ∀ ψ, x (coef hρ ψ w) ∈ M)
    (ψ : Module.Dual k W) {μ : CharLattice k I} (hψ : ∀ ν ≠ μ, ∀ z ∈ wt I ρ ν, ψ z = 0) :
    charHom ξt hξt (.ofAdd μ) * ξu (coef hρ ψ w) ∈ M := by
  rw [hP.weight_eq hT hξt hρ w ψ hψ]
  exact M.sum_mem fun i _ => M.smul_mem (⟨_, hq _⟩ : O) (hM _)

/-- **Specialisation.** At a `k`-point `h` specialising the generic point `ξu`, only weights whose value at `ξt` lies in `M` occur in `h · w`. -/
theorem GenericFactor.exists_decomp (hP : GenericFactor I c ξq ξt ξu x) (hT : IsMaxTorusIdeal k A I) (hξt : ∀ a ∈ I, ξt a = 0)
    (O : ValuationSubring K) (hq : ∀ a, ξq a ∈ O) {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) W} (hρ : IsRational ρ) (w : W) (M : Submodule O K) (hM : ∀ ψ, x (coef hρ ψ w) ∈ M)
    (h : WithConv (A →ₐ[k] k)) (hh : ∀ f, h.ofConv f ≠ 0 → O.valuation (ξu f) = 1) :
    ∃ (S : Finset (CharLattice k I)) (z : CharLattice k I → W), (∀ μ, z μ ∈ wt I ρ μ) ∧ ρ h w = ∑ μ ∈ S, z μ ∧
      ∀ μ ∈ S, z μ ≠ 0 → charHom ξt hξt (.ofAdd μ) ∈ M := by
  classical
  choose π hπ1 hπ2 hπ3 using exists_wtProj hT hρ
  obtain ⟨S, z, hz, he⟩ := exists_wt_decomp hT.isTorus hρ (ρ h w)
  refine ⟨S, z, hz, he, fun μ hμ h0 => ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k W, ψ (z μ) ≠ 0 := by
    by_contra! h; exact h0 ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  have h1 : π μ (ρ h w) = z μ := by
    rw [he, map_sum, Finset.sum_eq_single_of_mem μ hμ fun ν _ hν => hπ3 μ ν hν _ (hz ν), hπ2 μ _ (hz μ)]
  have h2 := hP.weight_mem hT.isTorus hξt O hq hρ w M hM (ψ ∘ₗ π μ) (μ := μ) fun ν hν y hy => by rw [LinearMap.comp_apply, hπ3 μ ν hν y hy, map_zero]
  have h3 := hh (coef hρ (ψ ∘ₗ π μ) w) (by rw [ofConv_coef, LinearMap.comp_apply, h1]; exact hψ)
  have h4 : ξu (coef hρ (ψ ∘ₗ π μ) w) ≠ 0 := fun h => by rw [h, map_zero] at h3; exact zero_ne_one h3
  have h5 : (ξu (coef hρ (ψ ∘ₗ π μ) w))⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, h3, inv_one]
  have h6 := M.smul_mem (⟨_, h5⟩ : O) h2
  rwa [show (⟨_, h5⟩ : O) • (charHom ξt hξt (.ofAdd μ) * ξu (coef hρ (ψ ∘ₗ π μ) w)) = charHom ξt hξt (.ofAdd μ) from by
    change (ξu (coef hρ (ψ ∘ₗ π μ) w))⁻¹ * _ = _
    field_simp] at h6

/-- A `K`-point with values in `O` specialises to a `k`-point. -/
theorem exists_specialisation {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {ξu : A →ₐ[k] K} (O : ValuationSubring K) (hu : ∀ a, ξu a ∈ O) :
    ∃ h : WithConv (A →ₐ[k] k), ∀ f, h.ofConv f ≠ 0 → O.valuation (ξu f) = 1 := by
  let J : Ideal A :=
    { carrier := {f | O.valuation (ξu f) < 1}
      zero_mem' := by change O.valuation (ξu 0) < 1; rw [map_zero, map_zero]; exact zero_lt_one
      add_mem' := fun {f g} hf hg => by change O.valuation (ξu (f + g)) < 1; rw [map_add]; exact O.valuation.map_add_lt hf hg
      smul_mem' := fun r f hf => by
        change O.valuation (ξu (r * f)) < 1
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hu r))).trans_lt hf }
  have hJ : J ≠ ⊤ := fun h => by
    have h1 : O.valuation (ξu 1) < 1 := (Ideal.eq_top_iff_one J).1 h
    rw [map_one, map_one] at h1; exact lt_irrefl _ h1
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  refine ⟨WithConv.toConv χ, fun f hf => le_antisymm ((O.valuation_le_one_iff _).2 (hu f)) (not_lt.1 fun hlt => hf ?_)⟩
  have h1 : f ∈ RingHom.ker χ.toRingHom := hχ ▸ hJm hlt
  exact h1

variable {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base} (hc : CocharFactorsThrough I c) (hy : PosOn b (cocharLatticeOf I c hc))

include hy in
/-- **The unipotent factors of a well-chosen generic point are integral.** -/
theorem GenericFactor.integral (hP : GenericFactor I c ξq ξt ξu x) (hξq : ∀ a ∈ dynamicUnipotentIdeal k A c.neg, ξq a = 0) (hξt : ∀ a ∈ I, ξt a = 0)
    (hξu : ∀ a ∈ dynamicUnipotentIdeal k A c, ξu a = 0) (O : ValuationSubring K) (hO : ∀ r : k, algebraMap k K r ∈ O)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ)
    {v : V} {φ : Module.Dual k V} (hφ : φ v = 1) (hv : v ∈ wt I ρ (twoRho b))
    (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v)
    (hinv : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a w, φ (ρ (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a) w) = φ w)
    (h0 : ∀ ν ≠ twoRho b, ∀ w ∈ wt I ρ ν, φ w = 0)
    (hmax : ∀ φ' v', O.valuation (x (coef hρ φ' v')) ≤ O.valuation (x (coef hρ φ v))) : (∀ a, ξq a ∈ O) ∧ ∀ a, ξu a ∈ O := by
  classical
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hφ; exact zero_ne_one hφ
  have hc' := CocharFactorsThrough.neg I hc
  choose π hπ1 hπ2 hπ3 using exists_wtProj hT hρ
  have hsum : ∀ w : V, (∀ μ, π μ w = 0) → w = 0 := fun w hw => by
    obtain ⟨S, z, hz, rfl⟩ := exists_wt_decomp hT.isTorus hρ w
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have h1 := hw μ
    rw [map_sum, Finset.sum_eq_single_of_mem μ hμ fun ν _ hν => hπ3 μ ν hν _ (hz ν), hπ2 μ _ (hz μ)] at h1
    exact h1
  have hπt : ∀ μ t (ht : ∀ a ∈ I, t.ofConv a = 0) w, π μ (ρ t w) = torusPtChar I t ht (.ofAdd μ) • π μ w := fun μ t ht w =>
    map_torus_of_vanish hT.isTorus hρ (π μ) (hπ3 μ) t ht w
  have hφt : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0) w, φ (ρ t w) = torusPtChar I t ht (.ofAdd (twoRho b)) * φ w := fun t ht w =>
    map_torus_of_vanish hT.isTorus hρ φ h0 t ht w
  have hφq : ∀ q, KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) q → ∀ w, φ (ρ q w) = φ w := fun q hq =>
    unipotent_neg_induction hc hy (p := fun x => ∀ w, φ (ρ x w) = φ w) (by simp)
      (fun x x' hx hx' w => by rw [map_mul, mul_apply_eq_comp, hx, hx']) hinv hq
  have hvu : ∀ u, KillsIdeal k A (dynamicUnipotentIdeal k A c) u → ρ u v = v := fun u hu =>
    unipotent_induction hc hy (p := fun x => ρ x v = v) (by simp) (fun x x' hx hx' => by rw [map_mul, mul_apply_eq_comp, hx', hx]) hfix hu
  have hinvt : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0) μ, ∀ w ∈ wt I ρ μ, ρ t⁻¹ w = (torusPtChar I t ht (.ofAdd μ))⁻¹ • w := fun t ht μ w hw => by
    have h1 := hw t ht
    have h2 : ρ t⁻¹ (ρ t w) = w := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [h1, map_smul] at h2
    conv_rhs => rw [← h2]
    rw [smul_smul, inv_mul_cancel₀ (torusPtChar_ne_zero ht _), one_smul]
  -- the matrix coefficients of `x`
  have hx1 : ∀ φ', x (coef hρ φ' v) = charHom ξt hξt (.ofAdd (twoRho b)) * ξq (coef hρ φ' v) := fun φ' => by
    have h1 := hP (MvPolynomial.X (3, coef hρ φ' v) - MvPolynomial.X (1, torusCharFun (twoRho b)) * MvPolynomial.X (0, coef hρ φ' v)) fun q t u hq ht hu => by
      simp only [map_sub, map_mul, MvPolynomial.aeval_X]
      change (q * t * u).ofConv _ - t.ofConv _ * q.ofConv _ = 0
      rw [ofConv_coef, ofConv_coef, ofConv_torusCharFun t ht, map_mul, mul_apply_eq_comp, hvu u hu, map_mul, mul_apply_eq_comp, hv t ht, map_smul, map_smul,
        smul_eq_mul, sub_self]
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at h1
    rw [charHom_eq]; exact sub_eq_zero.1 h1
  have hx2 : ∀ w, x (coef hρ φ w) = charHom ξt hξt (.ofAdd (twoRho b)) * ξu (coef hρ φ w) := fun w => by
    have h1 := hP (MvPolynomial.X (3, coef hρ φ w) - MvPolynomial.X (1, torusCharFun (twoRho b)) * MvPolynomial.X (2, coef hρ φ w)) fun q t u hq ht hu => by
      simp only [map_sub, map_mul, MvPolynomial.aeval_X]
      change (q * t * u).ofConv _ - t.ofConv _ * u.ofConv _ = 0
      rw [ofConv_coef, ofConv_coef, ofConv_torusCharFun t ht, mul_assoc, map_mul, mul_apply_eq_comp, hφq q hq, map_mul, mul_apply_eq_comp, hφt t ht, sub_self]
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at h1
    rw [charHom_eq]; exact sub_eq_zero.1 h1
  have hx3 : ξu (coef hρ φ v) = 1 := by
    have h1 := hP (MvPolynomial.X (2, coef hρ φ v) - 1) fun q t u hq ht hu => by
      simp only [map_sub, map_one, MvPolynomial.aeval_X]
      change u.ofConv _ - 1 = 0
      rw [ofConv_coef, hvu u hu, hφ, sub_self]
    simp only [map_sub, map_one, MvPolynomial.aeval_X] at h1
    exact sub_eq_zero.1 h1
  have hne : O.valuation (charHom ξt hξt (.ofAdd (twoRho b))) ≠ 0 := (map_ne_zero _).2 (charHom_ne_zero ξt hξt _)
  have hval : ∀ z : K, O.valuation (charHom ξt hξt (.ofAdd (twoRho b)) * z) ≤ O.valuation (x (coef hρ φ v)) → z ∈ O := fun z hz => by
    rw [hx2, hx3, mul_one, map_mul] at hz
    rw [← O.valuation_le_one_iff]
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (pos_iff_ne_zero.2 hne)
  refine ⟨fun a => ?_, fun a => ?_⟩
  · let ξ' : A ⧸ dynamicUnipotentIdeal k A c.neg →ₐ[k] K := Ideal.Quotient.liftₐ _ ξq hξq
    refine mem_of_isIntegral_adjoin _ ξ' O hO ?_ (isIntegral_unipotent c.neg {f | ∃ φ' μ, f = coef hρ (φ' ∘ₗ π μ) v} ?_ ?_ (Ideal.Quotient.mk _ a))
    · rintro _ ⟨_, ⟨φ', μ, rfl⟩, rfl⟩
      change ξq _ ∈ O
      exact hval _ (by rw [← hx1]; exact hmax _ _)
    · rintro _ ⟨φ', μ, rfl⟩
      refine ⟨cocharLatticeOf I c.neg hc' μ - cocharLatticeOf I c.neg hc' (twoRho b), fun u _ s => ?_⟩
      have ht := cocharEval_kills I c.neg hc' s
      rw [ofConv_coef, ofConv_coef, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hinvt _ ht _ v hv, map_smul, map_smul, map_smul, LinearMap.comp_apply,
        hπt μ _ ht, map_smul, torusPtChar_cocharEval _ _ hc', torusPtChar_cocharEval _ _ hc', zpow_sub₀ s.ne_zero, LinearMap.comp_apply, smul_eq_mul, smul_eq_mul]
      ring
    · intro u hu h
      refine eq_one_of_highest_right hc hy hv hv0 hfix hu ?_
      rw [← sub_eq_zero]
      refine hsum _ fun μ => ?_
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro φ'
      have := h _ ⟨φ', μ, rfl⟩
      rw [ofConv_coef, ofConv_coef, map_one, one_apply_eq_self] at this
      rw [map_sub, map_sub, sub_eq_zero]; exact this
  · let ξ' : A ⧸ dynamicUnipotentIdeal k A c →ₐ[k] K := Ideal.Quotient.liftₐ _ ξu hξu
    refine mem_of_isIntegral_adjoin _ ξ' O hO ?_ (isIntegral_unipotent c {f | ∃ μ w, f = coef hρ φ (π μ w)} ?_ ?_ (Ideal.Quotient.mk _ a))
    · rintro _ ⟨_, ⟨μ, w, rfl⟩, rfl⟩
      change ξu _ ∈ O
      exact hval _ (by rw [← hx2]; exact hmax _ _)
    · rintro _ ⟨μ, w, rfl⟩
      refine ⟨cocharLatticeOf I c hc (twoRho b) - cocharLatticeOf I c hc μ, fun u _ s => ?_⟩
      have ht := cocharEval_kills I c hc s
      rw [ofConv_coef, ofConv_coef, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hinvt _ ht _ _ (hπ1 μ w), map_smul, map_smul, map_smul,
        hφt _ ht, torusPtChar_cocharEval _ _ hc, torusPtChar_cocharEval _ _ hc, zpow_sub₀ s.ne_zero, smul_eq_mul]
      ring
    · intro u hu h
      refine eq_one_of_highest_left hc hy hφ hv hinv h0 hu fun w => ?_
      obtain ⟨S, z, hz, rfl⟩ := exists_wt_decomp hT.isTorus hρ w
      simp only [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have := h _ ⟨μ, z μ, rfl⟩
      rwa [ofConv_coef, ofConv_coef, map_one, one_apply_eq_self, hπ2 μ _ (hz μ)] at this

end Core

/-- **A generic point of a connected reductive group lies in `U⁻(O) T(K) U(O)`** after translation by elements of `G(k)`. -/
theorem exists_good_factor [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A))
    {K : Type u} [Field K] [Algebra k K] (x : A →ₐ[k] K) (hx : Function.Injective x) (O : ValuationSubring K) (hO : ∀ r : k, algebraMap k K r ∈ O) :
    ∃ (I : Ideal A) (_ : I.IsHopfIdeal k) (_ : IsDomain (A ⧸ I)) (_ : IsMaxTorusIdeal k A I) (c : Cocharacter k (Spec[k] A))
      (g₁ g₂ : WithConv (A →ₐ[k] k)) (ξq ξt ξu : A →ₐ[k] K), (∀ a ∈ I, ξt a = 0) ∧ (∀ a, ξq a ∈ O) ∧ (∀ a, ξu a ∈ O) ∧
      GenericFactor I c ξq ξt ξu (x.comp ((leftTransAlgHom (k := k) (A := A) g₁).comp (rightTransAlgHom g₂))) := by
  classical
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b, -⟩ := RootDatum.exists_base_dominant (reductiveRootDatum I hred hT) 0
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨m, ρ, hρ, hs, h3⟩ := hasSimple_iff_dominant.2 (show Dominant b (twoRho b) from fun j hj => by rw [coroot_twoRho hj]; norm_num)
  obtain ⟨v, φ, hφ, hv, hfix, hinv, h0⟩ := exists_highestPair hρ h3
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hφ; exact zero_ne_one hφ
  have hφ0 : φ ≠ 0 := fun h => by rw [h] at hφ; exact zero_ne_one hφ
  obtain ⟨g₁, g₂, -, hmax⟩ := exists_max_translate hρ hs hφ0 hv0 x hx O hO
  let x' := x.comp ((leftTransAlgHom (k := k) (A := A) g₁).comp (rightTransAlgHom g₂))
  obtain ⟨ξq, ξt, ξu, hξq, hξt, hξu, hP⟩ := exists_cell_factor hc hy x' (hx.comp (trans_injective g₁ g₂))
  obtain ⟨hq, hu⟩ := GenericFactor.integral hc hy hP hξq hξt hξu O hO hρ hφ hv hfix hinv h0 fun φ' v' => by
    rw [show x' (coef hρ φ' v') = _ from congrArg x (trans_coef hρ g₁ g₂ φ' v'), show x' (coef hρ φ v) = _ from congrArg x (trans_coef hρ g₁ g₂ φ v)]
    exact hmax _ _
  exact ⟨I, inferInstance, inferInstance, hT, c, g₁, g₂, ξq, ξt, ξu, hξt, hq, hu, hP⟩

/-- **The Hilbert–Mumford theorem, for a generic point and a valuation ring.** -/
theorem exists_cochar_of_place [Algebra.FiniteType k A] [IsDomain A] (hred : IsReductive k (Spec[k] A))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁] [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    {ρ₁ : Representation k (WithConv (A →ₐ[k] k)) W₁} {ρ₂ : Representation k (WithConv (A →ₐ[k] k)) W₂} (hρ₁ : IsRational ρ₁) (hρ₂ : IsRational ρ₂)
    (w₁ : W₁) (w₂ : W₂) {K : Type u} [Field K] [Algebra k K] (x : A →ₐ[k] K) (hx : Function.Injective x) (O : ValuationSubring K)
    (hO : ∀ r : k, algebraMap k K r ∈ O) (h1 : ∀ ψ, x (coef hρ₁ ψ w₁) ∈ O) (h2 : ∀ ψ, O.valuation (x (coef hρ₂ ψ w₂)) < 1) :
    ∃ γ : Cocharacter k (Spec[k] A), WeightGE ρ₁ γ 0 w₁ ∧ WeightGE ρ₂ γ 1 w₂ := by
  classical
  obtain ⟨I, _, _, hT, c, g₁, g₂, ξq, ξt, ξu, hξt, hq, hu, hP⟩ := exists_good_factor hred x hx O hO
  let x' := x.comp ((leftTransAlgHom (k := k) (A := A) g₁).comp (rightTransAlgHom g₂))
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨h, hh⟩ := exists_specialisation (k := k) (ξu := ξu) O hu
  let M₁ : Submodule O K :=
    { carrier := {z | z ∈ O}
      zero_mem' := O.zero_mem
      add_mem' := fun ha hb => O.add_mem _ _ ha hb
      smul_mem' := fun r z hz => O.mul_mem _ _ r.2 hz }
  let M₂ : Submodule O K :=
    { carrier := {z | O.valuation z < 1}
      zero_mem' := by change O.valuation 0 < 1; rw [map_zero]; exact zero_lt_one
      add_mem' := fun ha hb => O.valuation.map_add_lt ha hb
      smul_mem' := fun r z hz => by
        change O.valuation ((r : K) * z) < 1
        rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 r.2)).trans_lt hz }
  have hg : ∀ {W : Type _} [AddCommGroup W] [Module k W] (σ : Representation k (WithConv (A →ₐ[k] k)) W) w, σ g₂ (σ g₂⁻¹ w) = w := fun σ w => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hg' : ∀ {W : Type _} [AddCommGroup W] [Module k W] (σ : Representation k (WithConv (A →ₐ[k] k)) W) w, σ g₂ (σ g₂⁻¹ w) = w := fun σ w => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  obtain ⟨S₁, z₁, hz₁, he₁, hm₁⟩ := GenericFactor.exists_decomp hP hT hξt O hq hρ₁ (ρ₁ g₂⁻¹ w₁) M₁ (fun ψ => by
    rw [show x' (coef hρ₁ ψ _) = _ from congrArg x (trans_coef hρ₁ g₁ g₂ ψ _), hg]; exact h1 _) h hh
  obtain ⟨S₂, z₂, hz₂, he₂, hm₂⟩ := GenericFactor.exists_decomp hP hT hξt O hq hρ₂ (ρ₂ g₂⁻¹ w₂) M₂ (fun ψ => by
    rw [show x' (coef hρ₂ ψ _) = _ from congrArg x (trans_coef hρ₂ g₁ g₂ ψ _), hg']; exact h2 _) h hh
  obtain ⟨y, hy1, hy2⟩ := exists_addMonoidHom_of_valuationSubring O (charHom ξt hξt) (S₁ ∪ S₂)
  obtain ⟨γ, hγ, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  refine ⟨cocharConj (h * g₂⁻¹)⁻¹ γ, ?_, ?_⟩
  · have h4 : WeightGE ρ₁ γ 0 (ρ₁ (h * g₂⁻¹) w₁) := by
      rw [map_mul, mul_apply_eq_comp, he₁]
      refine weightGE_sum γ hγ S₁ z₁ hz₁ 0 fun μ hμ h0 => ?_
      rcases ((O.valuation_le_one_iff _).2 (hm₁ μ hμ h0)).eq_or_lt with h5 | h5
      · exact (hy1 μ h5).ge
      · exact (hy2 μ (Finset.mem_union_left _ hμ) h5).le
    have h5 := (weightGE_cocharConj_iff (h * g₂⁻¹)⁻¹).2 h4
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h5
  · have h4 : WeightGE ρ₂ γ 1 (ρ₂ (h * g₂⁻¹) w₂) := by
      rw [map_mul, mul_apply_eq_comp, he₂]
      exact weightGE_sum γ hγ S₂ z₂ hz₂ 1 fun μ hμ h0 => hy2 μ (Finset.mem_union_right _ hμ) (hm₂ μ hμ h0)
    have h5 := (weightGE_cocharConj_iff (h * g₂⁻¹)⁻¹).2 h4
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h5

end GroupScheme
end AlgebraicGeometry
