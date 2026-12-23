/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.UnipotentIntegral
import ReductiveReps.HighestWeight.RestrictedReduction
import ReductiveReps.Isomorphism.HighestCoefficient

/-!
# Generic points and the open cell

Let `G = Spec A` be connected reductive, `B = T U_c` a Borel subgroup and `x : A → K` an injective homomorphism to a field, that is, a generic point of `G`.

* `cellAlg c`: the algebra of rational functions on the open cell `U_{-c}(k) P_c(k)`.
* `exists_cellAlg_hom`: `x` extends to `cellAlg c → K`.
* `exists_cell_factor`: the factorisation `x = q t u` with `K`-points `q`, `t`, `u` of `U_{-c}`, `T`, `U_c`, expressed on functions.
* `eq_one_of_highest_right`, `eq_one_of_highest_left`: the stabilisers in `U_{-c}(k)` and `U_c(k)` of a highest weight vector of weight `2ρ` and of the
  corresponding linear form are trivial.
-/

set_option linter.unusedSectionVars false

universe u

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

section CellAlg

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  (c : Cocharacter k (Spec[k] A))

/-- The pairs `(u, p)` with `u ∈ U_{-c}(k)`, `p ∈ P_c(k)`. -/
def CellSet : Type u := {τ : WithConv (A →ₐ[k] k) × WithConv (A →ₐ[k] k) //
  KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) τ.1 ∧ KillsIdeal k A (dynamicParabolicIdeal k A c) τ.2}

/-- The point `u p`. -/
noncomputable def CellSet.pt {c : Cocharacter k (Spec[k] A)} (τ : CellSet c) : WithConv (A →ₐ[k] k) := τ.1.1 * τ.1.2

variable {c} in
theorem CellSet.eq_zero {f : A} (h : ∀ τ : CellSet c, τ.pt.ofConv f = 0) : f = 0 := eq_zero_of_forall_cell c fun u p hu hp => h ⟨(u, p), hu, hp⟩

/-- The rational functions on the open cell which are defined at every `k`-point. -/
noncomputable def cellAlg : Subalgebra k (CellSet c → k) where
  carrier := {φ | ∃ s b : A, s ≠ 0 ∧ ∀ τ : CellSet c, τ.pt.ofConv b = τ.pt.ofConv s * φ τ}
  mul_mem' := by
    rintro φ ψ ⟨s, b, hs, hb⟩ ⟨s', b', hs', hb'⟩
    exact ⟨s * s', b * b', mul_ne_zero hs hs', fun τ => by rw [map_mul, map_mul, hb, hb', Pi.mul_apply]; ring⟩
  add_mem' := by
    rintro φ ψ ⟨s, b, hs, hb⟩ ⟨s', b', hs', hb'⟩
    exact ⟨s * s', s' * b + s * b', mul_ne_zero hs hs', fun τ => by rw [map_add, map_mul, map_mul, map_mul, hb, hb', Pi.add_apply]; ring⟩
  algebraMap_mem' r := ⟨1, algebraMap k A r, one_ne_zero, fun τ => by rw [map_one, one_mul, AlgHom.commutes]; rfl⟩

variable {c}

theorem cellRat_mem {φ : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → k} (h : CellRat c φ) : (fun τ : CellSet c => φ τ.1.1 τ.1.2) ∈ cellAlg c := by
  obtain ⟨s, b, hs, hb⟩ := h
  exact ⟨s, b, hs, fun τ => hb _ _ τ.2.1 τ.2.2⟩

/-- **A generic point extends to the rational functions on the open cell.** -/
theorem exists_cellAlg_hom {K : Type u} [Field K] [Algebra k K] (x : A →ₐ[k] K) (hx : Function.Injective x) :
    ∃ Ξ : cellAlg c →ₐ[k] K, ∀ (φ : cellAlg c) (s b : A), (∀ τ : CellSet c, τ.pt.ofConv b = τ.pt.ofConv s * φ.1 τ) → x b = x s * Ξ φ := by
  classical
  have hx0 : ∀ s, s ≠ 0 → x s ≠ 0 := fun s hs h => hs (hx (h.trans (map_zero x).symm))
  choose S B hS hB using fun φ : cellAlg c => φ.2
  have key : ∀ (φ : cellAlg c) (s b : A), (∀ τ : CellSet c, τ.pt.ofConv b = τ.pt.ofConv s * φ.1 τ) → x b = x s * (x (B φ) / x (S φ)) := by
    intro φ s b h
    have h1 : b * S φ - s * B φ = 0 := CellSet.eq_zero (c := c) fun τ => by rw [map_sub, map_mul, map_mul, h, hB]; ring
    have h2 := congrArg x h1
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h2
    rw [mul_div_assoc', eq_div_iff (hx0 _ (hS φ)), h2]
  have huniq : ∀ (φ : cellAlg c) (y : K) (s b : A), s ≠ 0 → (∀ τ : CellSet c, τ.pt.ofConv b = τ.pt.ofConv s * φ.1 τ) → x b = x s * y →
      x (B φ) / x (S φ) = y := fun φ y s b hs h hy => mul_left_cancel₀ (hx0 s hs) ((key φ s b h).symm.trans hy)
  refine ⟨AlgHom.mk' (RingHom.mk' ⟨⟨fun φ => x (B φ) / x (S φ), ?_⟩, ?_⟩ ?_) ?_, key⟩
  · exact huniq 1 1 1 1 one_ne_zero (fun τ => by rw [map_one]; exact (one_mul _).symm) (by rw [map_one, one_mul])
  · intro φ ψ
    refine huniq (φ * ψ) _ (S φ * S ψ) (B φ * B ψ) (mul_ne_zero (hS φ) (hS ψ)) (fun τ => ?_) ?_
    · rw [map_mul, map_mul, hB, hB]; change _ = _ * (φ.1 τ * ψ.1 τ); ring
    · rw [map_mul, map_mul]
      field_simp [hx0 _ (hS φ), hx0 _ (hS ψ)]
  · intro φ ψ
    refine huniq (φ + ψ) _ (S φ * S ψ) (S ψ * B φ + S φ * B ψ) (mul_ne_zero (hS φ) (hS ψ)) (fun τ => ?_) ?_
    · rw [map_add, map_mul, map_mul, map_mul, hB, hB]; change _ = _ * (φ.1 τ + ψ.1 τ); ring
    · rw [map_add, map_mul, map_mul, map_mul]
      change _ = _ * (x (B φ) / x (S φ) + x (B ψ) / x (S ψ))
      have h1 := hx0 _ (hS φ)
      have h2 := hx0 _ (hS ψ)
      field_simp
  · intro r φ
    change x (B (r • φ)) / x (S (r • φ)) = r • (x (B φ) / x (S φ))
    refine huniq (r • φ) _ (S φ) (r • B φ) (hS φ) (fun τ => ?_) ?_
    · rw [map_smul, hB]; change _ = _ * (r • φ.1 τ); rw [smul_eq_mul, smul_eq_mul]; ring
    · have h1 := hx0 _ (hS φ)
      rw [map_smul, Algebra.smul_def, Algebra.smul_def]; field_simp

end CellAlg

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}
  {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hy : PosOn b (cocharLatticeOf I c hc))

include hy in
/-- **The factorisation of a generic point in the open cell.** There are homomorphisms `ξq, ξt, ξu : A → K`, killing the ideals of `U_{-c}`, `T` and `U_c`, such
that every polynomial identity between the coordinates of `q`, `t`, `u` and `g = q t u` which holds for `k`-points holds for `ξq, ξt, ξu, x`. -/
theorem exists_cell_factor {K : Type u} [Field K] [Algebra k K] (x : A →ₐ[k] K) (hx : Function.Injective x) :
    ∃ ξq ξt ξu : A →ₐ[k] K, (∀ a ∈ dynamicUnipotentIdeal k A c.neg, ξq a = 0) ∧ (∀ a ∈ I, ξt a = 0) ∧ (∀ a ∈ dynamicUnipotentIdeal k A c, ξu a = 0) ∧
      ∀ P : MvPolynomial (Fin 4 × A) k, (∀ q t u : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) q → KillsIdeal k A I t →
        KillsIdeal k A (dynamicUnipotentIdeal k A c) u → MvPolynomial.aeval (fun i => (![q, t, u, q * t * u] i.1).ofConv i.2) P = 0) →
        MvPolynomial.aeval (fun i => ![ξq, ξt, ξu, x] i.1 i.2) P = 0 := by
  classical
  obtain ⟨Ξ, hΞ⟩ := exists_cellAlg_hom (c := c) x hx
  have hlim : ∀ τ : CellSet c, ∃ l : WithConv (A →ₐ[k] k), (∀ a, l.ofConv a = τ.1.2.ofConv (dynCoeff k c 0 a)) ∧ KillsIdeal k A I l ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c) (l⁻¹ * τ.1.2) := fun τ => by
    obtain ⟨l, h1, h2, h3⟩ := BMR.exists_limit c τ.2.2
    rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at h2
    exact ⟨l, h1, h2, h3⟩
  choose l h1 h2 h3 using hlim
  let pts : Fin 4 → CellSet c → WithConv (A →ₐ[k] k) := fun i τ => ![τ.1.1, l τ, (l τ)⁻¹ * τ.1.2, τ.1.1 * l τ * ((l τ)⁻¹ * τ.1.2)] i
  have hpt : ∀ τ : CellSet c, τ.1.1 * l τ * ((l τ)⁻¹ * τ.1.2) = τ.pt := fun τ => by unfold CellSet.pt; group
  have hmem : ∀ i a, (fun τ => (pts i τ).ofConv a) ∈ cellAlg c := by
    intro i a
    fin_cases i
    · exact cellRat_mem (cellRat_left a)
    · have := cellRat_mem (cellRat_right (c := c) (dynCoeff k c 0 a))
      convert this using 2 with τ
      exact h1 τ a
    · obtain ⟨E, hE⟩ := exists_eq_limit_inv_mul c a
      have := cellRat_mem (cellRat_right (c := c) E)
      convert this using 2 with τ
      exact (hE _ _ (h1 τ)).symm
    · refine ⟨1, a, one_ne_zero, fun τ => ?_⟩
      rw [map_one, one_mul]
      change _ = (τ.1.1 * l τ * ((l τ)⁻¹ * τ.1.2)).ofConv a
      rw [hpt]
  let ev : Fin 4 → A →ₐ[k] cellAlg c := fun i =>
    (AlgHom.pi fun τ => (pts i τ).ofConv).codRestrict (cellAlg c) fun a => hmem i a
  have hev : ∀ i a τ, (ev i a).1 τ = (pts i τ).ofConv a := fun i a τ => rfl
  have h0 : ∀ i a, (∀ τ, (pts i τ).ofConv a = 0) → Ξ (ev i a) = 0 := fun i a h => by
    rw [show ev i a = 0 from Subtype.ext (funext fun τ => h τ), map_zero]
  refine ⟨Ξ.comp (ev 0), Ξ.comp (ev 1), Ξ.comp (ev 2), fun a ha => h0 0 a fun τ => τ.2.1 a ha, fun a ha => h0 1 a fun τ => h2 τ a ha,
    fun a ha => h0 2 a fun τ => h3 τ a ha, fun P hP => ?_⟩
  have h4 : ∀ i a, ![Ξ.comp (ev 0), Ξ.comp (ev 1), Ξ.comp (ev 2), x] i a = Ξ (ev i a) := by
    intro i a
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change x a = Ξ (ev 3 a)
      have := hΞ (ev 3 a) 1 a fun τ => by
        rw [map_one, one_mul, hev]
        change _ = (τ.1.1 * l τ * ((l τ)⁻¹ * τ.1.2)).ofConv a
        rw [hpt]
      rw [this, map_one, one_mul]
  simp only [h4]
  have h5 : MvPolynomial.aeval (fun i : Fin 4 × A => Ξ (ev i.1 i.2)) P = Ξ (MvPolynomial.aeval (fun i : Fin 4 × A => ev i.1 i.2) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [h5, show MvPolynomial.aeval (fun i : Fin 4 × A => ev i.1 i.2) P = 0 from ?_, map_zero]
  refine Subtype.ext (funext fun τ => ?_)
  have h6 := hP _ _ _ τ.2.1 (h2 τ) (h3 τ)
  let evτ : cellAlg c →ₐ[k] k := (Pi.evalAlgHom k (fun _ : CellSet c => k) τ).comp (cellAlg c).val
  change evτ _ = 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact h6

section Stabiliser

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

include hy in
/-- The stabiliser in `U_{-c}(k)` of a highest weight vector of weight `2ρ` is trivial. -/
theorem eq_one_of_highest_right {v : V} (hv : v ∈ wt I ρ (twoRho b)) (hv0 : v ≠ 0)
    (hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) v = v) {u : WithConv (A →ₐ[k] k)}
    (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u) (h : ρ u v = v) : u = 1 :=
  eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup c ((killsIdeal_unipotent_iff k _).1 hu) (mem_parSubgroup_of_apply_eq hc hy hv hv0 hfix h)

include hy in
/-- The stabiliser in `U_c(k)` of the linear form dual to a highest weight vector of weight `2ρ` is trivial. -/
theorem eq_one_of_highest_left {v : V} {φ : Module.Dual k V} (hφ : φ v = 1) (hv : v ∈ wt I ρ (twoRho b))
    (hinv : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a w, φ (ρ (rootPt I hred hT (neg_mem_rootSet I hred hT i.2) a) w) = φ w)
    (h0 : ∀ ν ≠ twoRho b, ∀ w ∈ wt I ρ ν, φ w = 0) {u : WithConv (A →ₐ[k] k)}
    (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c) u) (h : ∀ w, φ (ρ u w) = φ w) : u = 1 := by
  have hc' := CocharFactorsThrough.neg I hc
  have hreg2 : IsRegularCochar I hT.isTorus (cocharLatticeOf I c.neg hc') := fun α hα h => hy.isRegularCochar α hα (by
    rwa [cocharLatticeOf_neg I c hc, neg_eq_zero] at h)
  -- `p = u₁ t` with `u₁ ∈ U_{-c}` and `t ∈ T`
  have hB : ∀ p ∈ parSubgroup k k c.neg, ∃ t, KillsIdeal k A I t ∧ ∀ w, φ (ρ p w) = φ (ρ t w) := by
    intro p hp
    obtain ⟨l, -, hl, hu⟩ := BMR.exists_limit c.neg ((killsIdeal_parabolic_iff k _).2 (inv_mem hp))
    rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c.neg hc' hreg2] at hl
    refine ⟨l⁻¹, (mem_killSubgroup_iff I _).1 (inv_mem ((mem_killSubgroup_iff I _).2 hl)), fun w => ?_⟩
    have hu' : KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) (l⁻¹ * p⁻¹)⁻¹ :=
      (killsIdeal_unipotent_iff k _).2 (inv_mem ((killsIdeal_unipotent_iff k _).1 hu))
    have h5 : ∀ w, φ (ρ (l⁻¹ * p⁻¹)⁻¹ w) = φ w :=
      unipotent_neg_induction hc hy (p := fun x => ∀ w, φ (ρ x w) = φ w) (by simp)
        (fun x x' hx hx' w => by rw [map_mul, mul_apply_eq_comp, hx, hx']) hinv hu'
    rw [← h5 (ρ l⁻¹ w), ← mul_apply_eq_comp, ← map_mul]
    congr 3; group
  obtain ⟨p, hp, n, hn, q, hq, he⟩ := exists_bruhat I hred hT hc' hreg2 u
  obtain ⟨t₁, ht₁, h1⟩ := hB p hp
  obtain ⟨t₂, ht₂, h2⟩ := hB q⁻¹ (inv_mem hq)
  have h3 : φ (ρ t₁ (ρ n v)) = φ (ρ t₂ v) := by
    rw [← h1, ← h2, ← h (ρ q⁻¹ v), he, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 3; group
  rw [hv t₂ ht₂, map_smul, hφ] at h3
  have h4 : (QuotientGroup.mk ⟨n, hn⟩ : WeylGroup k I) • twoRho b = twoRho b := by
    by_contra hne
    have h6 := rep_mem_wt_smul ⟨n, hn⟩ hv
    rw [h6 t₁ ht₁, map_smul, h0 _ hne _ h6, smul_zero, smul_eq_mul, mul_one] at h3
    exact torusPtChar_ne_zero ht₂ _ h3.symm
  have h6 : KillsIdeal k A I n := killsIdeal_of_mk_eq_one hred hT ⟨n, hn⟩ (eq_one_of_smul_twoRho b h4)
  refine eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup c.neg ?_ (he ▸ mul_mem (mul_mem hp (torus_le_parSubgroup hT hc' h6)) hq)
  rw [Cocharacter.neg_neg_eq]
  exact (killsIdeal_unipotent_iff k _).1 hu

end Stabiliser

end GroupScheme
end AlgebraicGeometry
