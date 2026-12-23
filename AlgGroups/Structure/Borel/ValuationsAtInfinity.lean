/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.ChevalleyQuotient
import AlgGroups.Structure.Tori.ToriRigidity
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.GroupTheory.Solvable

/-!
# Valuation rings at infinity of an affine curve

Projective Zariski-closed subsets of `k^m`, and the finite nonempty set of valuation rings of the function field of an affine curve which do not contain
its coordinate ring.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Projective Zariski-closed subsets and the 1-dimensional Borel Fixed Point Theorem -/

section ProjectiveClosed

variable {k : Type u} [Field k]

/-- A subset `Z ⊆ (Fin m → k)` is *projective Zariski-closed* if it is a nonempty cone of nonzero
vectors cut out in `k^m \ {0}` by a family of polynomials `F ⊆ k[X_1, ..., X_m]`. -/
structure IsProjectiveClosed {m : ℕ} (Z : Set (Fin m → k)) : Prop where
  nonempty : Z.Nonempty
  ne_zero : ∀ v ∈ Z, v ≠ 0
  smul_mem : ∀ (c : k), c ≠ 0 → ∀ v ∈ Z, c • v ∈ Z
  exists_polys : ∃ F : Set (MvPolynomial (Fin m) k),
    ∀ v : Fin m → k, v ≠ 0 → (v ∈ Z ↔ ∀ f ∈ F, MvPolynomial.eval v f = 0)

/-- The intersection of a projective Zariski-closed subset `Z ⊆ k^m` with a nonzero subspace
`W ≤ k^m` (identified with `Fin d → k` via a basis `b`), provided `Z ∩ W` is nonempty, is again
projective Zariski-closed in `k^d`. -/
lemma isProjectiveClosed_restrict {m d : ℕ} {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    {W : Submodule k (Fin m → k)} (b : Module.Basis (Fin d) k W)
    (hne : ∃ w : W, (w : Fin m → k) ∈ Z) :
    IsProjectiveClosed { x : Fin d → k | (b.equivFun.symm x : Fin m → k) ∈ Z } := by
  obtain ⟨F, hF⟩ := hZ.exists_polys
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hne
    refine ⟨b.equivFun w, ?_⟩
    change (b.equivFun.symm (b.equivFun w) : Fin m → k) ∈ Z
    simpa only [LinearEquiv.symm_apply_apply] using hw
  · intro x hx hx0
    have h0 : (b.equivFun.symm x : Fin m → k) = 0 := by rw [hx0, map_zero]; rfl
    exact hZ.ne_zero _ hx h0
  · intro c hc x hx
    change (b.equivFun.symm (c • x) : Fin m → k) ∈ Z
    rw [map_smul, Submodule.coe_smul_of_tower]
    exact hZ.smul_mem c hc _ hx
  · let emb : (Fin d → k) →ₗ[k] (Fin m → k) := W.subtype.comp b.equivFun.symm.toLinearMap
    let linPoly (i : Fin m) : MvPolynomial (Fin d) k :=
      ∑ j : Fin d, MvPolynomial.C (emb (Pi.single j 1) i) * MvPolynomial.X j
    have hlinPoly_eval : ∀ (x : Fin d → k) (i : Fin m),
        MvPolynomial.eval x (linPoly i) = emb x i := by
      intro x i
      dsimp only [linPoly]
      rw [map_sum]
      have hx_sum : x = ∑ j : Fin d, x j • Pi.single j (1 : k) := by
        ext l
        rw [Finset.sum_apply, Finset.sum_eq_single l]
        · simp
        · intro j _ hjl; simp [hjl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      conv_rhs => rw [hx_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    let pb : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin d) k := MvPolynomial.aeval linPoly
    have hpb_eval : ∀ (x : Fin d → k) (f : MvPolynomial (Fin m) k),
        MvPolynomial.eval x (pb f) = MvPolynomial.eval (emb x) f := by
      intro x f
      have hcomp : (MvPolynomial.aeval x).comp pb = MvPolynomial.aeval (emb x) := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, pb, MvPolynomial.aeval_X]
        change MvPolynomial.eval x (linPoly i) = emb x i
        exact hlinPoly_eval x i
      have h1 := AlgHom.congr_fun hcomp f
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h1
    refine ⟨pb '' F, fun x hx0 => ?_⟩
    have hemb_ne : emb x ≠ 0 := by
      intro h0
      apply hx0
      have h1 : b.equivFun.symm x = 0 := Subtype.ext h0
      exact b.equivFun.symm.injective (h1.trans (map_zero _).symm)
    change emb x ∈ Z ↔ _
    rw [hF (emb x) hemb_ne]
    constructor
    · rintro h _ ⟨f, hf, rfl⟩
      rw [hpb_eval]; exact h f hf
    · intro h f hf
      rw [← hpb_eval]; exact h _ ⟨f, hf, rfl⟩

end ProjectiveClosed

section ValuationsAtInfinity

variable {k A : Type u} [Field k] [IsAlgClosed k]
variable [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

/-- If `a ∈ V` and `b ∈ V.nonunits`, then `a * b ∈ V.nonunits`. -/
private lemma mul_mem_nonunits_of_mem_of_mem_nonunits {K : Type*} [Field K] (V : ValuationSubring K)
    {a b : K} (ha : a ∈ V) (hb : b ∈ V.nonunits) : a * b ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  by_cases hab : a * b = 0
  · exact Or.inl hab
  · right
    intro hinv
    rcases V.mem_nonunits_iff_or.mp hb with hb0 | hbinv
    · exact hab (by rw [hb0, mul_zero])
    · apply hbinv
      have ha0 : a ≠ 0 := fun h => hab (by rw [h, zero_mul])
      have hb0' : b ≠ 0 := fun h => hab (by rw [h, mul_zero])
      have heq : b⁻¹ = a * (a * b)⁻¹ := by field_simp [ha0, hb0']
      rw [heq]
      exact V.mul_mem _ _ ha hinv

/-- If `a ∈ V.nonunits` and `b ∈ V`, then `a * b ∈ V.nonunits`. -/
private lemma mul_mem_nonunits_of_mem_nonunits_of_mem {K : Type*} [Field K] (V : ValuationSubring K)
    {a b : K} (ha : a ∈ V.nonunits) (hb : b ∈ V) : a * b ∈ V.nonunits := by
  rw [mul_comm]
  exact mul_mem_nonunits_of_mem_of_mem_nonunits V hb ha

/-- Product of two elements of `V` lies in `V.nonunits` iff one of them does. -/
private lemma mul_mem_nonunits_iff {K : Type*} [Field K] (V : ValuationSubring K)
    {a b : K} (ha : a ∈ V) (hb : b ∈ V) :
    a * b ∈ V.nonunits ↔ a ∈ V.nonunits ∨ b ∈ V.nonunits := by
  constructor
  · intro hab
    by_contra h
    push Not at h
    have ha0 : a ≠ 0 := fun h0 => h.1 (h0 ▸ V.nonunits.zero_mem)
    have hb0 : b ≠ 0 := fun h0 => h.2 (h0 ▸ V.nonunits.zero_mem)
    have hainv : a⁻¹ ∈ V := by
      by_contra hn; exact h.1 (V.mem_nonunits_iff_or.mpr (Or.inr hn))
    have hbinv : b⁻¹ ∈ V := by
      by_contra hn; exact h.2 (V.mem_nonunits_iff_or.mpr (Or.inr hn))
    rcases V.mem_nonunits_iff_or.mp hab with h0 | hinv
    · exact mul_ne_zero ha0 hb0 h0
    · apply hinv
      rw [mul_inv]
      exact V.mul_mem _ _ hainv hbinv
  · rintro (ha1 | hb1)
    · exact mul_mem_nonunits_of_mem_nonunits_of_mem V ha1 hb
    · exact mul_mem_nonunits_of_mem_of_mem_nonunits V ha hb1

/-- Integral closure of any valuation subring `V ≤ K` in its fraction field `K`: any element of `K`
satisfying a monic polynomial with coefficients in `V` lies in `V`. -/
private lemma mem_valuationSubring_of_isIntegral {K : Type*} [Field K] (V : ValuationSubring K)
    {x : K} (p : Polynomial K) (hp : p.Monic)
    (hcoeff : ∀ i, p.coeff i ∈ V) (hroot : Polynomial.eval x p = 0) : x ∈ V := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
  have hinv_nu : x⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hx)
  have hinv_mem : x⁻¹ ∈ V := V.nonunits_subset hinv_nu
  set d := p.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), p.coeff i * x ^ i = 0 := by
    rwa [← Polynomial.eval_eq_sum_range]
  have hmul := congrArg (· * (x⁻¹) ^ d) hsum
  rw [zero_mul, Finset.sum_mul, Finset.sum_range_succ] at hmul
  have hlead : p.coeff d * x ^ d * (x⁻¹) ^ d = 1 := by
    rw [hp.coeff_natDegree, one_mul, ← mul_pow, mul_inv_cancel₀ hx0, one_pow]
  rw [hlead] at hmul
  have hneg : (-1 : K) = ∑ i ∈ Finset.range d, p.coeff i * x ^ i * (x⁻¹) ^ d := by
    linear_combination -hmul
  have hterm : ∀ i ∈ Finset.range d, p.coeff i * x ^ i * (x⁻¹) ^ d ∈ V.nonunits := by
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    have hpow : x ^ i * (x⁻¹) ^ d = (x⁻¹) ^ (d - i) := by
      have hd : d = i + (d - i) := (Nat.add_sub_cancel' hid.le).symm
      conv_lhs => rw [hd, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
    rw [mul_assoc, hpow]
    have hsub : d - i = (d - i - 1) + 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc]
    have hprod : p.coeff i * (x⁻¹) ^ (d - i - 1) ∈ V :=
      V.mul_mem _ _ (hcoeff i) (pow_mem hinv_mem _)
    exact mul_mem_nonunits_of_mem_of_mem_nonunits V hprod hinv_nu
  have hsum_nu : ∑ i ∈ Finset.range d, p.coeff i * x ^ i * (x⁻¹) ^ d ∈ V.nonunits :=
    V.nonunits.sum_mem hterm
  rw [← hneg] at hsum_nu
  have h1_nu : (1 : K) ∈ V.nonunits := by
    simpa only [neg_neg] using V.nonunits.neg_mem hsum_nu
  exact (V.mem_nonunits_iff.mp h1_nu).ne (map_one _)

/-- A product of a `Finset` of elements of `V` lies in `V.nonunits` iff some factor does. -/
private lemma prod_mem_nonunits_iff {K ι : Type*} [Field K] (V : ValuationSubring K)
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ V) :
    (∏ i ∈ s, f i) ∈ V.nonunits ↔ ∃ i ∈ s, f i ∈ V.nonunits := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro h; exact (V.mem_nonunits_iff.mp h).ne (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haV : f a ∈ V := hf a (Finset.mem_insert_self a s)
    have hsV : ∀ i ∈ s, f i ∈ V := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprodV : (∏ i ∈ s, f i) ∈ V := prod_mem hsV
    rw [mul_mem_nonunits_iff V haV hprodV, ih hsV]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- A product of a `Multiset` of elements of `V` lies in `V.nonunits` iff some factor does. -/
private lemma multiset_prod_mem_nonunits_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (s : Multiset K) (hs : ∀ x ∈ s, x ∈ V) :
    s.prod ∈ V.nonunits ↔ ∃ x ∈ s, x ∈ V.nonunits := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.notMem_zero, false_and, exists_false, iff_false]
    intro h; exact (V.mem_nonunits_iff.mp h).ne (map_one _)
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have haV : a ∈ V := hs a (Multiset.mem_cons_self a s)
    have hsV : ∀ x ∈ s, x ∈ V := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hprodV : s.prod ∈ V := multiset_prod_mem s hsV
    rw [mul_mem_nonunits_iff V haV hprodV, ih hsV]
    simp only [Multiset.mem_cons, exists_eq_or_imp]

omit [IsAlgClosed k] in
/-- Factor out the largest power of `X` dividing every polynomial in a finite family `p : Fin n → k[X]`. -/
private lemma exists_primitive_poly_family {n : ℕ} (p : Fin n → Polynomial k)
    (hne : ∃ i, p i ≠ 0) :
    ∃ (e : ℕ) (q : Fin n → Polynomial k),
      (∀ i, p i = Polynomial.X ^ e * q i) ∧ (∃ i, (q i).coeff 0 ≠ 0) := by
  suffices h : ∀ (N : ℕ) (p : Fin n → Polynomial k),
      (∑ i : Fin n, (p i).natDegree) ≤ N → (∃ i, p i ≠ 0) →
      ∃ (e : ℕ) (q : Fin n → Polynomial k),
        (∀ i, p i = Polynomial.X ^ e * q i) ∧ (∃ i, (q i).coeff 0 ≠ 0) by
    exact h _ p le_rfl hne
  intro N
  induction N with
  | zero =>
    intro p hsum ⟨i₀, hi₀⟩
    refine ⟨0, p, fun i => by simp, i₀, ?_⟩
    have hdeg0 : (p i₀).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun i => (p i).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)).trans hsum)
    intro h0
    apply hi₀
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
  | succ N ih =>
    intro p hsum hne
    by_cases h0 : ∃ i, (p i).coeff 0 ≠ 0
    · exact ⟨0, p, fun i => by simp, h0⟩
    · push Not at h0
      have hdvd : ∀ i, Polynomial.X ∣ p i := fun i => Polynomial.X_dvd_iff.mpr (h0 i)
      choose q hq using hdvd
      have hne' : ∃ i, q i ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hne
        exact ⟨i₀, fun h => hi₀ (by rw [hq i₀, h, mul_zero])⟩
      have hdeg_lt : ∑ i : Fin n, (q i).natDegree < ∑ i : Fin n, (p i).natDegree := by
        obtain ⟨i₀, hi₀⟩ := hne'
        refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · intro i _
          by_cases hqi : q i = 0
          · rw [hqi, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · rw [hq i, Polynomial.natDegree_X_mul hqi]; exact Nat.le_succ _
        · rw [hq i₀, Polynomial.natDegree_X_mul hi₀]; exact Nat.lt_succ_self _
      obtain ⟨e, r, hr, hr0⟩ := ih q (by omega) hne'
      refine ⟨e + 1, r, fun i => ?_, hr0⟩
      rw [hq i, hr i, pow_succ', mul_assoc]

/-- The set `V_∞(A)` of valuation subrings of `K = FractionRing A` containing `k` but not `A`. -/
def valuationsAtInfinity (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] :
    Set (ValuationSubring (FractionRing A)) :=
  { V | (∀ r : k, algebraMap k (FractionRing A) r ∈ V) ∧
        ¬ (∀ a : A, algebraMap A (FractionRing A) a ∈ V) }

omit [IsAlgClosed k] in
/-- Extract a 1-variable Noether normalisation `φ : Polynomial k →ₐ[k] A` (injective and integral)
when `algDim A = 1`. -/
private lemma exists_noether_one_dim (hdim : algDim A = 1) :
    ∃ φ : Polynomial k →ₐ[k] A, Function.Injective φ ∧ φ.toRingHom.IsIntegral := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  have hs : s = 1 := by
    have h1 : ringKrullDim A = ringKrullDim (MvPolynomial (Fin s) k) :=
      ringKrullDim_eq_of_ringHom_isIntegral g.toRingHom hinj hint
    have h2 : ringKrullDim (MvPolynomial (Fin s) k) = (s : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_algDim (k := k), algDim_mvPolynomial]
    have h3 : ringKrullDim A = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_algDim (k := k), hdim]
    rw [h2, h3] at h1
    exact (Nat.cast_injective (WithBot.coe_injective h1)).symm
  subst hs
  let e : Polynomial k ≃ₐ[k] MvPolynomial (Fin 1) k :=
    { toFun := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
      invFun := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
      left_inv := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n a =>
          simp [Polynomial.C_mul_X_pow_eq_monomial]
      right_inv := fun f => by
        induction f using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          fin_cases i
          simp [hp]
      map_mul' := map_mul _
      map_add' := map_add _
      map_smul' := fun r p => map_smul _ r p }
  refine ⟨g.comp e.toAlgHom, hinj.comp e.injective, ?_⟩
  intro a
  obtain ⟨P, hPmon, hPa⟩ := hint a
  refine ⟨P.map e.symm.toRingHom, hPmon.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (g.comp e.toAlgHom).toRingHom.comp e.symm.toRingHom = g.toRingHom := by
    apply RingHom.ext; intro x
    change g (e (e.symm x)) = g x
    rw [e.apply_symm_apply]
  simpa only [hcomp] using hPa

/-- Every 1-dimensional finitely generated domain `A` over `k = k̄` has a nonempty, finite set
`valuationsAtInfinity k A`, and every `V ∈ valuationsAtInfinity k A` admits a residue ring
homomorphism `res : V →+* k` fixing `k` with kernel `V.nonunits`. -/
lemma valuationsAtInfinity_properties (hdim : algDim A = 1) :
    (valuationsAtInfinity k A).Nonempty ∧
    (valuationsAtInfinity k A).Finite ∧
    ∀ V (hV : V ∈ valuationsAtInfinity k A), ∃ res : V →+* k,
      (∀ r : k, res ⟨algebraMap k (FractionRing A) r, hV.1 r⟩ = r) ∧
      ∀ x : V, res x = 0 ↔ (x : FractionRing A) ∈ V.nonunits := by
  classical
  let K := FractionRing A
  obtain ⟨φ, hφ_inj, hφ_int⟩ := exists_noether_one_dim (k := k) (A := A) hdim
  let t : K := algebraMap A K (φ Polynomial.X)
  have hφK_inj : Function.Injective ((algebraMap A K).comp φ.toRingHom) :=
    (IsFractionRing.injective A K).comp hφ_inj
  have ht0 : t ≠ 0 := fun h => by
    have : Polynomial.X = (0 : Polynomial k) := hφK_inj (by simpa [t] using h)
    exact Polynomial.X_ne_zero this
  -- The algebra hom `ψ_inv : k[X] →ₐ[k] K` sending `X ↦ t⁻¹`.
  let ψ_inv : Polynomial k →ₐ[k] K := Polynomial.aeval t⁻¹
  have hψ_inv_X : ψ_inv Polynomial.X = t⁻¹ := Polynomial.aeval_X t⁻¹
  have hψ_inv_inj : Function.Injective ψ_inv := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    set d := p.natDegree
    let q : Polynomial k := ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc0 := congrArg (Polynomial.lcoeff k 0) hq0
      rw [map_zero, map_sum] at hc0
      rw [Finset.sum_eq_single d] at hc0
      · simp only [Polynomial.lcoeff_apply, Nat.sub_self, pow_zero, mul_one,
          Polynomial.coeff_C_zero] at hc0
        exact (Polynomial.leadingCoeff_ne_zero.mpr hp0) hc0
      · intro i hi hid
        have hid' : i < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
        have hpos : 0 < d - i := Nat.sub_pos_of_lt hid'
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right (fun h => absurd h hpos.ne), mul_zero]
      · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
    have hq_eval : algebraMap A K (φ q) = 0 := by
      have hmul : ψ_inv p * t ^ d = 0 := by rw [hp, zero_mul]
      have h1 : ψ_inv p = ∑ i ∈ Finset.range (d + 1), algebraMap k K (p.coeff i) * (t⁻¹) ^ i := by
        dsimp only [ψ_inv]
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]
      rw [h1, Finset.sum_mul] at hmul
      have h2 : algebraMap A K (φ q) = ∑ i ∈ Finset.range (d + 1), algebraMap k K (p.coeff i) * (t⁻¹) ^ i * t ^ d := by
        dsimp only [q]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_mul, map_mul, map_pow, map_pow]
        have hC : algebraMap A K (φ (Polynomial.C (p.coeff i))) = algebraMap k K (p.coeff i) := by
          change algebraMap A K (φ (algebraMap k (Polynomial k) (p.coeff i))) = _
          rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
        rw [hC, mul_assoc]
        congr 1
        have hd_eq : d = i + (d - i) := (Nat.add_sub_cancel' hid).symm
        conv_rhs => rw [hd_eq, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_mul]
      rw [h2, hmul]
    exact hq_ne (hφK_inj (by simpa using hq_eval))
  -- Step 1: Nonemptiness of `valuationsAtInfinity k A`.
  let R_inf : Subring K := ψ_inv.toRingHom.range
  have hne : (valuationsAtInfinity k A).Nonempty := by
    let eR : Polynomial k ≃+* R_inf := RingEquiv.ofBijective ψ_inv.toRingHom.rangeRestrict
      ⟨fun a b h => hψ_inv_inj (congrArg Subtype.val h), ψ_inv.toRingHom.rangeRestrict_surjective⟩
    let I : Ideal R_inf := Ideal.span {⟨t⁻¹, ⟨Polynomial.X, hψ_inv_X⟩⟩}
    have hI_ne : I ≠ ⊤ := by
      intro htop
      have h1mem : (1 : R_inf) ∈ I := htop.symm ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1mem
      obtain ⟨c, hc⟩ := h1mem
      have h1 := congrArg eR.symm hc
      rw [map_one, map_mul] at h1
      have hX : eR.symm ⟨t⁻¹, ⟨Polynomial.X, hψ_inv_X⟩⟩ = Polynomial.X := by
        apply eR.injective; rw [eR.apply_symm_apply]; apply Subtype.ext; exact hψ_inv_X.symm
      rw [hX] at h1
      have h0 := congrArg (Polynomial.eval (0 : k)) h1
      simp at h0
    obtain ⟨V₀, hRV₀, hIV₀⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne
    refine ⟨V₀, ?_, ?_⟩
    · intro r
      exact hRV₀ ⟨Polynomial.C r, by simp [ψ_inv]; rfl⟩
    · intro hall
      have htV₀ : t ∈ V₀ := hall (φ Polynomial.X)
      have htinv_nu : t⁻¹ ∈ V₀.nonunits :=
        hIV₀ ⟨⟨t⁻¹, ⟨Polynomial.X, hψ_inv_X⟩⟩, Ideal.subset_span rfl, rfl⟩
      rcases V₀.inv_mem_nonunits_iff.mp htinv_nu with h0 | hnt
      · exact ht0 h0
      · exact hnt htV₀
  -- Step 2: Every `V ∈ valuationsAtInfinity k A` satisfies `t⁻¹ ∈ V.nonunits` and `R_inf ≤ V.toSubring`.
  have hV_tinv : ∀ V ∈ valuationsAtInfinity k A, t⁻¹ ∈ V.nonunits ∧ R_inf ≤ V.toSubring := by
    intro V ⟨hkV, hnotA⟩
    have ht_not : t ∉ V := by
      intro htV
      apply hnotA
      intro a
      obtain ⟨P, hPmon, hPa⟩ := hφ_int a
      have hP_V : ∀ i, algebraMap A K (φ (P.coeff i)) ∈ V := by
        intro i
        induction (P.coeff i) using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add]; exact V.add_mem _ _ hp hq
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
          have hC : algebraMap A K (φ (Polynomial.C c)) = algebraMap k K c := by
            change algebraMap A K (φ (algebraMap k (Polynomial k) c)) = _
            rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
          rw [hC]
          exact V.mul_mem _ _ (hkV c) (pow_mem htV n)
      refine mem_valuationSubring_of_isIntegral V
        (P.map ((algebraMap A K).comp φ.toRingHom)) (hPmon.map _) ?_ ?_
      · intro i; rw [Polynomial.coeff_map]; exact hP_V i
      · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hPa, map_zero]
    have htinv_nu : t⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr ht_not)
    refine ⟨htinv_nu, ?_⟩
    rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change ψ_inv (Polynomial.C c) * (ψ_inv Polynomial.X) ^ n ∈ V.toSubring
      rw [hψ_inv_X]
      have hC : ψ_inv (Polynomial.C c) = algebraMap k K c := by
        change ψ_inv (algebraMap k (Polynomial k) c) = _; exact AlgHom.commutes ψ_inv c
      rw [hC]
      exact V.mul_mem _ _ (hkV c) (pow_mem (V.nonunits_subset htinv_nu) n)
  -- Step 3: Let `F : Subfield K` be the subfield of rational functions in `t⁻¹` over `k`.
  let F : Subfield K :=
    { carrier := { x : K | ∃ p q : Polynomial k, q ≠ 0 ∧ x = ψ_inv p / ψ_inv q }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have h1 : ψ_inv q₁ ≠ 0 := fun h => hq₁ (hψ_inv_inj (by simpa using h))
        have h2 : ψ_inv q₂ ≠ 0 := fun h => hq₂ (hψ_inv_inj (by simpa using h))
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
        ring
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hF_k : ∀ r : k, algebraMap k K r ∈ F := fun r =>
    ⟨Polynomial.C r, 1, one_ne_zero, by simp [ψ_inv]⟩
  have hF_t : t ∈ F := ⟨1, Polynomial.X, Polynomial.X_ne_zero, by simp [hψ_inv_X]⟩
  have hF_phi : ∀ p : Polynomial k, algebraMap A K (φ p) ∈ F := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact F.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      have hC : algebraMap A K (φ (Polynomial.C c)) = algebraMap k K c := by
        change algebraMap A K (φ (algebraMap k (Polynomial k) c)) = _
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      rw [hC]
      exact F.mul_mem (hF_k c) (F.pow_mem hF_t n)
  -- Show `Module.Finite F K`.
  have hfin_FK : Module.Finite F K := by
    let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
    have hft_phi : Algebra.FiniteType (Polynomial k) A := by
      obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
      refine ⟨⟨S, ?_⟩⟩
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ Algebra.adjoin k (S : Set A) := hS.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · intro s hs; exact Algebra.subset_adjoin hs
      · intro r
        have hr : algebraMap k A r = algebraMap (Polynomial k) A (Polynomial.C r) := by
          change algebraMap k A r = φ (Polynomial.C r)
          exact (AlgHom.commutes φ r).symm
        rw [hr]; exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy; exact Subalgebra.mul_mem _ hx hy
    have hmod_fin : Module.Finite (Polynomial k) A := hφ_int.to_finite hft_phi
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Polynomial k) (M := A)
    refine Module.finite_def.mpr ⟨G.image (algebraMap A K), ?_⟩
    rw [eq_top_iff]
    intro x _
    have hA_mem : ∀ a : A, algebraMap A K a ∈ Submodule.span F (G.image (algebraMap A K) : Set K) := by
      intro a
      have ha : a ∈ Submodule.span (Polynomial k) (G : Set A) := hG.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro g hg
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro p u _ hu
        have hsmul : algebraMap A K (p • u) = (⟨algebraMap A K (φ p), hF_phi p⟩ : F) • algebraMap A K u := by
          change algebraMap A K (φ p * u) = algebraMap A K (φ p) * algebraMap A K u
          exact map_mul _ _ _
        rw [hsmul]
        exact Submodule.smul_mem _ _ hu
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hinv_b : (algebraMap A K (b : A))⁻¹ ∈ Submodule.span F (G.image (algebraMap A K) : Set K) := by
      obtain ⟨P, hPmon, hPb⟩ := hφ_int (b : A)
      have hP0 : P ≠ 0 := hPmon.ne_zero
      have hfac : ∀ (d : ℕ) (Q : Polynomial (Polynomial k)), Q.natDegree ≤ d → Q ≠ 0 →
          Polynomial.eval₂ φ.toRingHom (b : A) Q = 0 →
          ∃ Q' : Polynomial (Polynomial k), Q'.coeff 0 ≠ 0 ∧ Polynomial.eval₂ φ.toRingHom (b : A) Q' = 0 := by
        intro d
        induction d with
        | zero =>
          intro Q hQd hQ0 hQb
          refine ⟨Q, ?_, hQb⟩
          intro h0
          exact hQ0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQd), h0, map_zero])
        | succ d ih =>
          intro Q hQd hQ0 hQb
          by_cases h0 : Q.coeff 0 ≠ 0
          · exact ⟨Q, h0, hQb⟩
          · push Not at h0
            obtain ⟨Q₁, hQ₁⟩ := Polynomial.X_dvd_iff.mpr h0
            have hQ₁0 : Q₁ ≠ 0 := fun h => hQ0 (by rw [hQ₁, h, mul_zero])
            have hQ₁deg : Q₁.natDegree ≤ d := by
              rw [hQ₁, Polynomial.natDegree_X_mul hQ₁0] at hQd; omega
            have hQ₁b : Polynomial.eval₂ φ.toRingHom (b : A) Q₁ = 0 := by
              rw [hQ₁, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hQb
              exact (mul_eq_zero.mp hQb).resolve_left hb0
            exact ih Q₁ hQ₁deg hQ₁0 hQ₁b
      obtain ⟨Q, hQ0, hQb⟩ := hfac P.natDegree P le_rfl hP0 hPb
      obtain ⟨Q₁, hQ₁⟩ : Polynomial.X ∣ Q - Polynomial.C (Q.coeff 0) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
      have heval : (b : A) * Polynomial.eval₂ φ.toRingHom (b : A) Q₁ = -φ (Q.coeff 0) := by
        have h1 := congrArg (Polynomial.eval₂ φ.toRingHom (b : A)) hQ₁
        rw [Polynomial.eval₂_sub, hQb, Polynomial.eval₂_C, zero_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_X] at h1
        exact h1.symm
      have hc0_ne : algebraMap A K (φ (Q.coeff 0)) ≠ 0 := fun h => hQ0 (hφK_inj (by simpa using h))
      have hbK0 : algebraMap A K (b : A) ≠ 0 := fun h => hb0 (IsFractionRing.injective A K (by simp at h))
      have hinv_eq : (algebraMap A K (b : A))⁻¹ =
          (-(algebraMap A K (φ (Q.coeff 0)))⁻¹) * algebraMap A K (Polynomial.eval₂ φ.toRingHom (b : A) Q₁) := by
        have h1 := congrArg (algebraMap A K) heval
        rw [map_mul, map_neg] at h1
        field_simp [hbK0, hc0_ne]
        linear_combination h1
      have hcoeff_F : -(algebraMap A K (φ (Q.coeff 0)))⁻¹ ∈ F :=
        F.neg_mem (F.inv_mem (hF_phi (Q.coeff 0)))
      rw [hinv_eq]
      exact Submodule.smul_mem _ (⟨_, hcoeff_F⟩ : F) (hA_mem _)
    have hx_eq : IsLocalization.mk' K a b = algebraMap A K a * (algebraMap A K (b : A))⁻¹ := by
      have hbK0 : algebraMap A K (b : A) ≠ 0 :=
        fun h => hb0 (IsFractionRing.injective A K (by simp at h))
      rw [← div_eq_mul_inv, eq_div_iff hbK0, mul_comm]
      exact IsLocalization.mk'_spec' K a b
    have hmul_A : ∀ (a₀ : A) (y : K), y ∈ Submodule.span F (G.image (algebraMap A K) : Set K) →
        algebraMap A K a₀ * y ∈ Submodule.span F (G.image (algebraMap A K) : Set K) := by
      intro a₀ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro z hz
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        rw [← map_mul]; exact hA_mem (a₀ * g)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        have : algebraMap A K a₀ * (c • u) = c • (algebraMap A K a₀ * u) := by
          change algebraMap A K a₀ * ((c : K) * u) = (c : K) * (algebraMap A K a₀ * u); ring
        rw [this]; exact Submodule.smul_mem _ c hu
    dsimp only
    rw [hx_eq]
    exact hmul_A a _ hinv_b
  -- Step 4: Every `x ∈ K` satisfies a primitive polynomial relation over `R_inf`.
  have hprim_rel : ∀ x : K, ∃ (d : ℕ) (q : Fin (d + 1) → Polynomial k),
      (∑ i : Fin (d + 1), ψ_inv (q i) * x ^ (i : ℕ)) = 0 ∧ (∃ i, (q i).coeff 0 ≠ 0) := by
    intro x
    have hint_x : _root_.IsIntegral F x := Algebra.IsIntegral.isIntegral x
    obtain ⟨P, hPmon, hPx⟩ := hint_x
    set d := P.natDegree
    have hsum : ∑ i : Fin (d + 1), (P.coeff (i : ℕ) : K) * x ^ (i : ℕ) = 0 := by
      have h1 : Polynomial.aeval x P = 0 := hPx
      rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h1
      simp only [Algebra.smul_def] at h1
      exact h1
    have hF_rep : ∀ i : Fin (d + 1), ∃ p q : Polynomial k, q ≠ 0 ∧ (P.coeff (i : ℕ) : K) = ψ_inv p / ψ_inv q :=
      fun i => (P.coeff (i : ℕ)).2
    choose p_num p_den hp_den hP_eq using hF_rep
    let D : Polynomial k := ∏ j : Fin (d + 1), p_den j
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp_den j
    have hD_psi : ψ_inv D ≠ 0 := fun h => hD0 (hψ_inv_inj (by simpa using h))
    let r : Fin (d + 1) → Polynomial k := fun i => p_num i * ∏ j ∈ Finset.univ.erase i, p_den j
    have hr_eq : ∀ i : Fin (d + 1), ψ_inv (r i) = ψ_inv D * (P.coeff (i : ℕ) : K) := by
      intro i
      rw [hP_eq i]
      have hDi : D = p_den i * ∏ j ∈ Finset.univ.erase i, p_den j :=
        (Finset.mul_prod_erase Finset.univ p_den (Finset.mem_univ i)).symm
      have hpi0 : ψ_inv (p_den i) ≠ 0 := fun h => hp_den i (hψ_inv_inj (by simpa using h))
      dsimp only [r]
      rw [hDi, map_mul, map_mul]
      field_simp [hpi0]
    have hr_ne : ∃ i, r i ≠ 0 := by
      refine ⟨Fin.last d, fun hr0 => ?_⟩
      have h1 := hr_eq (Fin.last d)
      rw [hr0, map_zero] at h1
      have hlead : (P.coeff d : K) = 1 := by
        rw [hPmon.coeff_natDegree]; rfl
      change (0 : K) = ψ_inv D * (P.coeff d : K) at h1
      rw [hlead, mul_one] at h1
      exact hD_psi h1.symm
    obtain ⟨e, q, hq, hq0⟩ := exists_primitive_poly_family r hr_ne
    refine ⟨d, q, ?_, hq0⟩
    have hsum_r : ∑ i : Fin (d + 1), ψ_inv (r i) * x ^ (i : ℕ) = 0 := by
      have h1 : ∑ i : Fin (d + 1), (ψ_inv D * (P.coeff (i : ℕ) : K)) * x ^ (i : ℕ) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
      simpa only [hr_eq] using h1
    have hfactor : (t⁻¹) ^ e * ∑ i : Fin (d + 1), ψ_inv (q i) * x ^ (i : ℕ) = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_r
      rw [hq i, map_mul, map_pow, hψ_inv_X, mul_assoc]
    exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero e (inv_ne_zero ht0))
  -- Step 5: Residue field of every `V ∈ valuationsAtInfinity k A` is `k`.
  have hres : ∀ V (hV : V ∈ valuationsAtInfinity k A), ∃ res : V →+* k,
      (∀ r : k, res ⟨algebraMap k K r, hV.1 r⟩ = r) ∧
      ∀ x : V, res x = 0 ↔ (x : K) ∈ V.nonunits := by
    intro V hV
    have hV_k : ∀ r : k, algebraMap k K r ∈ V := hV.1
    have ⟨htinv_nu, hR_V⟩ := hV_tinv V hV
    have hex_res : ∀ u : K, u ∈ V → ∃! r : k, u - algebraMap k K r ∈ V.nonunits := by
      intro u hu
      obtain ⟨d, q, hq_sum, ⟨i₀, hi₀⟩⟩ := hprim_rel u
      let P : Polynomial k := ∑ i : Fin (d + 1), Polynomial.C ((q i).coeff 0) * Polynomial.X ^ (i : ℕ)
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hc := congrArg (Polynomial.lcoeff k (i₀ : ℕ)) hP0
        rw [map_zero, map_sum, Finset.sum_eq_single i₀] at hc
        · simp [Polynomial.lcoeff_apply, hi₀] at hc
        · intro i _ hii₀
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [ite_eq_right (fun h => absurd (Fin.val_injective h.symm) hii₀), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hPu_nu : Polynomial.aeval u P ∈ V.nonunits := by
        have hdiff : ∀ i : Fin (d + 1),
            ψ_inv (q i) - algebraMap k K ((q i).coeff 0) ∈ V.nonunits := by
          intro i
          obtain ⟨q₁, hq₁⟩ : Polynomial.X ∣ q i - Polynomial.C ((q i).coeff 0) := by
            rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
          have h1 : ψ_inv (q i) - algebraMap k K ((q i).coeff 0) = t⁻¹ * ψ_inv q₁ := by
            have hC : ψ_inv (Polynomial.C ((q i).coeff 0)) = algebraMap k K ((q i).coeff 0) := by
              change ψ_inv (algebraMap k (Polynomial k) _) = _; exact AlgHom.commutes ψ_inv _
            rw [← hC, ← map_sub, hq₁, map_mul, hψ_inv_X]
          rw [h1]
          exact mul_mem_nonunits_of_mem_nonunits_of_mem V htinv_nu (hR_V ⟨q₁, rfl⟩)
        have hsum_nu : (∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * u ^ (i : ℕ)) ∈ V.nonunits :=
          V.nonunits.sum_mem fun i _ =>
            mul_mem_nonunits_of_mem_nonunits_of_mem V (hdiff i) (pow_mem hu _)
        have hP_eval : Polynomial.aeval u P =
            ∑ i : Fin (d + 1), algebraMap k K ((q i).coeff 0) * u ^ (i : ℕ) := by
          dsimp only [P]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have heq : Polynomial.aeval u P =
            -(∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * u ^ (i : ℕ)) := by
          rw [hP_eval]
          have hsub : ∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * u ^ (i : ℕ) =
              (∑ i : Fin (d + 1), ψ_inv (q i) * u ^ (i : ℕ)) -
              ∑ i : Fin (d + 1), algebraMap k K ((q i).coeff 0) * u ^ (i : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => sub_mul _ _ _
          rw [hsub, hq_sum, zero_sub, neg_neg]
        rw [heq]
        exact V.nonunits.neg_mem hsum_nu
      have hsplit := (IsAlgClosed.splits P).eq_prod_roots
      have hprod_nu : ((P.roots.map fun r => u - algebraMap k K r).prod) ∈ V.nonunits := by
        have h1 : Polynomial.aeval u P =
            algebraMap k K P.leadingCoeff * (P.roots.map fun r => u - algebraMap k K r).prod := by
          conv_lhs => rw [hsplit]
          rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
          congr 1
          refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
          simp
        rw [h1] at hPu_nu
        have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have hlc_inv : algebraMap k K P.leadingCoeff⁻¹ ∈ V := hV_k _
        have h2 := mul_mem_nonunits_of_mem_of_mem_nonunits V hlc_inv hPu_nu
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc0, map_one, one_mul] at h2
      have hfac_V : ∀ x ∈ P.roots.map (fun r => u - algebraMap k K r), x ∈ V := by
        intro x hx
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
        exact V.sub_mem hu (hV_k r)
      obtain ⟨x₀, hx₀_mem, hx₀_nu⟩ := (multiset_prod_mem_nonunits_iff V _ hfac_V).mp hprod_nu
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx₀_mem
      refine ⟨r, hx₀_nu, fun r' hr'_nu => ?_⟩
      by_contra hne_r
      have hdiff : algebraMap k K (r - r') ∈ V.nonunits := by
        rw [map_sub]
        have : algebraMap k K r - algebraMap k K r' = (u - algebraMap k K r') - (u - algebraMap k K r) := by ring
        rw [this]
        exact V.nonunits.sub_mem hr'_nu hx₀_nu
      have hinv : algebraMap k K (r - r')⁻¹ ∈ V := hV_k _
      have h1_nu := mul_mem_nonunits_of_mem_of_mem_nonunits V hinv hdiff
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne_r)), map_one] at h1_nu
      exact (V.mem_nonunits_iff.mp h1_nu).ne (map_one _)
    choose resFun hres_spec hres_uniq using fun x : V => hex_res x.1 x.2
    refine ⟨{
      toFun := resFun
      map_one' := (hres_uniq 1 1 (by simp [V.nonunits.zero_mem])).symm
      map_mul' := fun x y => by
        refine (hres_uniq (x * y) (resFun x * resFun y) ?_).symm
        have heq : (x : K) * (y : K) - algebraMap k K (resFun x * resFun y) =
            ((x : K) - algebraMap k K (resFun x)) * (y : K) +
            algebraMap k K (resFun x) * ((y : K) - algebraMap k K (resFun y)) := by
          rw [map_mul]; ring
        change (x : K) * (y : K) - algebraMap k K (resFun x * resFun y) ∈ V.nonunits
        rw [heq]
        exact V.nonunits.add_mem
          (mul_mem_nonunits_of_mem_nonunits_of_mem V (hres_spec x) y.2)
          (mul_mem_nonunits_of_mem_of_mem_nonunits V (hV_k (resFun x)) (hres_spec y))
      map_zero' := (hres_uniq 0 0 (by simp [V.nonunits.zero_mem])).symm
      map_add' := fun x y => by
        refine (hres_uniq (x + y) (resFun x + resFun y) ?_).symm
        change (x : K) + (y : K) - algebraMap k K (resFun x + resFun y) ∈ V.nonunits
        rw [map_add]
        have : (x : K) + (y : K) - (algebraMap k K (resFun x) + algebraMap k K (resFun y)) =
            ((x : K) - algebraMap k K (resFun x)) + ((y : K) - algebraMap k K (resFun y)) := by ring
        rw [this]
        exact V.nonunits.add_mem (hres_spec x) (hres_spec y) }, ?_, fun x => ?_⟩
    · intro r
      refine (hres_uniq ⟨algebraMap k K r, hV_k r⟩ r ?_).symm
      change algebraMap k K r - algebraMap k K r ∈ V.nonunits
      rw [sub_self]; exact V.nonunits.zero_mem
    · constructor
      · intro h0
        have hx := hres_spec x
        change resFun x = 0 at h0
        rw [h0, map_zero, sub_zero] at hx
        exact hx
      · intro hx_nu
        refine (hres_uniq x 0 ?_).symm
        dsimp only
        rwa [map_zero, sub_zero]
  -- Step 6: Pairwise incomparability of elements in `valuationsAtInfinity k A`.
  have hincomp : ∀ V₁ ∈ valuationsAtInfinity k A, ∀ V₂ ∈ valuationsAtInfinity k A, V₁ ≤ V₂ → V₁ = V₂ := by
    intro V₁ hV₁ V₂ hV₂ hle
    apply le_antisymm hle
    rw [← ValuationSubring.nonunits_le_nonunits]
    intro y hy₁
    have ⟨htinv₂, hR_V₂⟩ := hV_tinv V₂ hV₂
    have hnu_le : V₂.nonunits ≤ V₁.nonunits := ValuationSubring.nonunits_le_nonunits.mpr hle
    have hyV₁ : y ∈ V₁ := V₁.nonunits_subset hy₁
    have hyV₂ : y ∈ V₂ := hle hyV₁
    obtain ⟨d, q, hq_sum, ⟨i₀, hi₀⟩⟩ := hprim_rel y
    let P : Polynomial k := ∑ i : Fin (d + 1), Polynomial.C ((q i).coeff 0) * Polynomial.X ^ (i : ℕ)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc := congrArg (Polynomial.lcoeff k (i₀ : ℕ)) hP0
      rw [map_zero, map_sum, Finset.sum_eq_single i₀] at hc
      · simp [Polynomial.lcoeff_apply, hi₀] at hc
      · intro i _ hii₀
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right (fun h => absurd (Fin.val_injective h.symm) hii₀), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hPy_nu : Polynomial.aeval y P ∈ V₂.nonunits := by
      have hdiff : ∀ i : Fin (d + 1), ψ_inv (q i) - algebraMap k K ((q i).coeff 0) ∈ V₂.nonunits := by
        intro i
        obtain ⟨q₁, hq₁⟩ : Polynomial.X ∣ q i - Polynomial.C ((q i).coeff 0) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
        have h1 : ψ_inv (q i) - algebraMap k K ((q i).coeff 0) = t⁻¹ * ψ_inv q₁ := by
          have hC : ψ_inv (Polynomial.C ((q i).coeff 0)) = algebraMap k K ((q i).coeff 0) := by
            change ψ_inv (algebraMap k (Polynomial k) _) = _; exact AlgHom.commutes ψ_inv _
          rw [← hC, ← map_sub, hq₁, map_mul, hψ_inv_X]
        rw [h1]
        exact mul_mem_nonunits_of_mem_nonunits_of_mem V₂ htinv₂ (hR_V₂ ⟨q₁, rfl⟩)
      have hsum_nu : (∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * y ^ (i : ℕ)) ∈ V₂.nonunits :=
        V₂.nonunits.sum_mem fun i _ =>
          mul_mem_nonunits_of_mem_nonunits_of_mem V₂ (hdiff i) (pow_mem hyV₂ _)
      have hP_eval : Polynomial.aeval y P =
          ∑ i : Fin (d + 1), algebraMap k K ((q i).coeff 0) * y ^ (i : ℕ) := by
        dsimp only [P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have heq : Polynomial.aeval y P =
          -(∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * y ^ (i : ℕ)) := by
        rw [hP_eval]
        have hsub : ∑ i : Fin (d + 1), (ψ_inv (q i) - algebraMap k K ((q i).coeff 0)) * y ^ (i : ℕ) =
            (∑ i : Fin (d + 1), ψ_inv (q i) * y ^ (i : ℕ)) -
            ∑ i : Fin (d + 1), algebraMap k K ((q i).coeff 0) * y ^ (i : ℕ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => sub_mul _ _ _
        rw [hsub, hq_sum, zero_sub, neg_neg]
      rw [heq]; exact V₂.nonunits.neg_mem hsum_nu
    obtain ⟨s, Qfun, hQfun, ⟨idx₀, hQ0_raw⟩⟩ :=
      exists_primitive_poly_family (fun _ : Fin 1 => P) ⟨0, hP_ne⟩
    have hidx0 : idx₀ = 0 := Subsingleton.elim idx₀ 0
    subst hidx0
    let Q := Qfun 0
    have hQ0 : Q.coeff 0 ≠ 0 := hQ0_raw
    have hPQ : P = Polynomial.X ^ s * Q := hQfun 0
    have hQy_V₁ : Polynomial.aeval y Q ∈ V₁ := by
      rw [Polynomial.aeval_eq_sum_range]
      exact V₁.toSubring.sum_mem fun i _ => by
        rw [Algebra.smul_def]
        exact V₁.mul_mem _ _ (hV₁.1 _) (pow_mem hyV₁ _)
    have hQy_not_nu₁ : Polynomial.aeval y Q ∉ V₁.nonunits := by
      intro hnu
      obtain ⟨Q₁, hQ₁⟩ : Polynomial.X ∣ Q - Polynomial.C (Q.coeff 0) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
      have hQ₁_V₁ : Polynomial.aeval y Q₁ ∈ V₁ := by
        rw [Polynomial.aeval_eq_sum_range]
        exact V₁.toSubring.sum_mem fun i _ => by
          rw [Algebra.smul_def]
          exact V₁.mul_mem _ _ (hV₁.1 _) (pow_mem hyV₁ _)
      have hsub : Polynomial.aeval y Q - algebraMap k K (Q.coeff 0) = y * Polynomial.aeval y Q₁ := by
        have h1 := congrArg (Polynomial.aeval y) hQ₁
        simpa [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h1
      have htail_nu : y * Polynomial.aeval y Q₁ ∈ V₁.nonunits :=
        mul_mem_nonunits_of_mem_nonunits_of_mem V₁ hy₁ hQ₁_V₁
      have hc0_nu : algebraMap k K (Q.coeff 0) ∈ V₁.nonunits := by
        have : algebraMap k K (Q.coeff 0) = Polynomial.aeval y Q - y * Polynomial.aeval y Q₁ := by
          linear_combination -hsub
        rw [this]
        exact V₁.nonunits.sub_mem hnu htail_nu
      have h1_nu := mul_mem_nonunits_of_mem_of_mem_nonunits V₁ (hV₁.1 (Q.coeff 0)⁻¹) hc0_nu
      rw [← map_mul, inv_mul_cancel₀ hQ0, map_one] at h1_nu
      exact (V₁.mem_nonunits_iff.mp h1_nu).ne (map_one _)
    have hQy_not_nu₂ : Polynomial.aeval y Q ∉ V₂.nonunits := fun h => hQy_not_nu₁ (hnu_le h)
    rw [hPQ, map_mul, map_pow, Polynomial.aeval_X] at hPy_nu
    have hys_nu : y ^ s ∈ V₂.nonunits :=
      ((mul_mem_nonunits_iff V₂ (pow_mem hyV₂ s) (hle hQy_V₁)).mp hPy_nu).resolve_right
        hQy_not_nu₂
    by_contra hy_not₂
    have hpow_not : ∀ n : ℕ, y ^ n ∉ V₂.nonunits := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]; intro h; exact (V₂.mem_nonunits_iff.mp h).ne (map_one _)
      | succ n ihn =>
        rw [pow_succ]
        intro h
        rcases (mul_mem_nonunits_iff V₂ (pow_mem hyV₂ n) hyV₂).mp h with h1 | h2
        · exact ihn h1
        · exact hy_not₂ h2
    exact hpow_not s hys_nu
  -- Step 7: Finiteness of `valuationsAtInfinity k A` (`|V_∞| ≤ finrank F K`) via simultaneous separation.
  have hfin : (valuationsAtInfinity k A).Finite := by
    by_contra hinf
    set m := Module.finrank F K + 1
    have hex_inj : ∃ V : Fin m → ValuationSubring K,
        Function.Injective V ∧ ∀ i, V i ∈ valuationsAtInfinity k A := by
      have _ : Infinite (valuationsAtInfinity k A) := Set.infinite_coe_iff.mpr hinf
      let f := Infinite.natEmbedding (valuationsAtInfinity k A)
      exact ⟨fun i => (f i.1).1, fun i j h => Fin.ext (f.injective (Subtype.ext h)), fun i => (f i.1).2⟩
    obtain ⟨V, hV_inj, hV_mem⟩ := hex_inj
    choose res hres_k hres_ker using fun i => hres (V i) (hV_mem i)
    have hex_y : ∀ i : Fin m, ∃ y : K,
        (∀ l : Fin m, y ∈ V l) ∧
        (y - 1 ∈ (V i).nonunits) ∧
        (∀ l : Fin m, l ≠ i → y ∈ (V l).nonunits) := by
      intro i
      have hex_w : ∀ j : Fin m, j ≠ i → ∃ w : K,
          (∀ l : Fin m, w ∈ V l) ∧ (w - 1 ∈ (V i).nonunits) ∧ (w ∈ (V j).nonunits) := by
        intro j hji
        have hnot1 : ¬ (V i ≤ V j) := fun h => hji (hV_inj (hincomp _ (hV_mem i) _ (hV_mem j) h)).symm
        have hnot2 : ¬ (V j ≤ V i) := fun h => hji (hV_inj (hincomp _ (hV_mem j) _ (hV_mem i) h))
        obtain ⟨a, ha_i, ha_not_j⟩ : ∃ a : K, a ∈ V i ∧ a ∉ V j := by
          by_contra hall; push Not at hall; exact hnot1 hall
        obtain ⟨b, hb_j, hb_not_i⟩ : ∃ b : K, b ∈ V j ∧ b ∉ V i := by
          by_contra hall; push Not at hall; exact hnot2 hall
        let u : K := b * a⁻¹
        have ha0 : a ≠ 0 := fun h => ha_not_j (h ▸ (V j).zero_mem)
        have hb0 : b ≠ 0 := fun h => hb_not_i (h ▸ (V i).zero_mem)
        have hu_j : u ∈ (V j).nonunits :=
          mul_mem_nonunits_of_mem_of_mem_nonunits (V j) hb_j
            ((V j).inv_mem_nonunits_iff.mpr (Or.inr ha_not_j))
        have huinv_i : u⁻¹ ∈ (V i).nonunits := by
          have : u⁻¹ = a * b⁻¹ := by dsimp only [u]; rw [mul_inv, inv_inv, mul_comm]
          rw [this]
          exact mul_mem_nonunits_of_mem_of_mem_nonunits (V i) ha_i
            ((V i).inv_mem_nonunits_iff.mpr (Or.inr hb_not_i))
        let bad : Finset k := insert 0 (Finset.univ.image fun l : Fin m =>
          if h : u ∈ V l then -(res l ⟨u, h⟩)⁻¹ else 0)
        obtain ⟨c, hc_not_bad⟩ := Infinite.exists_notMem_finset bad
        have hc0 : c ≠ 0 := fun h => hc_not_bad (h ▸ Finset.mem_insert_self 0 _)
        have hdenom_unit : ∀ l : Fin m, u ∈ V l →
            1 + algebraMap k K c * u ∈ V l ∧ 1 + algebraMap k K c * u ∉ (V l).nonunits := by
          intro l hul
          have hmem : 1 + algebraMap k K c * u ∈ V l :=
            (V l).add_mem _ _ (V l).one_mem ((V l).mul_mem _ _ ((hV_mem l).1 c) hul)
          refine ⟨hmem, fun hnu => ?_⟩
          have hres0 : res l ⟨1 + algebraMap k K c * u, hmem⟩ = 0 := (hres_ker l _).mpr hnu
          have hval : res l ⟨1 + algebraMap k K c * u, hmem⟩ = 1 + c * res l ⟨u, hul⟩ := by
            have hdecomp : (⟨1 + algebraMap k K c * u, hmem⟩ : V l) =
                1 + (⟨algebraMap k K c, (hV_mem l).1 c⟩ : V l) * ⟨u, hul⟩ := Subtype.ext rfl
            rw [hdecomp, map_add, map_one, map_mul, hres_k l c]
          rw [hval] at hres0
          have hru0 : res l ⟨u, hul⟩ ≠ 0 := fun h => by rw [h, mul_zero, add_zero] at hres0; exact one_ne_zero hres0
          have hc_eq : c = -(res l ⟨u, hul⟩)⁻¹ := by
            apply mul_right_cancel₀ hru0
            rw [neg_mul, inv_mul_cancel₀ hru0]
            linear_combination hres0
          apply hc_not_bad
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩)
          simp [hul, hc_eq]
        let w : K := (algebraMap k K c * u) / (1 + algebraMap k K c * u)
        have hcK0 : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc0
        have hdenom_ne : 1 + algebraMap k K c * u ≠ 0 := by
          intro h0
          have hu_eq : u = -(algebraMap k K c)⁻¹ := by
            apply mul_left_cancel₀ hcK0
            rw [mul_neg, mul_inv_cancel₀ hcK0]
            linear_combination h0
          have hu_in_i : u ∈ V i := by
            rw [hu_eq, ← map_inv₀]
            exact (V i).neg_mem _ ((hV_mem i).1 c⁻¹)
          have h1 := mul_mem_nonunits_of_mem_of_mem_nonunits (V i) hu_in_i huinv_i
          have hu0 : u ≠ 0 := mul_ne_zero hb0 (inv_ne_zero ha0)
          rw [mul_inv_cancel₀ hu0] at h1
          exact ((V i).mem_nonunits_iff.mp h1).ne (map_one _)
        refine ⟨w, ?_, ?_, ?_⟩
        · intro l
          by_cases hul : u ∈ V l
          · obtain ⟨_, hd_not_nu⟩ := hdenom_unit l hul
            have hd_inv : (1 + algebraMap k K c * u)⁻¹ ∈ V l := by
              by_contra hnot
              exact hd_not_nu ((V l).mem_nonunits_iff_or.mpr (Or.inr hnot))
            exact (V l).mul_mem _ _ ((V l).mul_mem _ _ ((hV_mem l).1 c) hul) hd_inv
          · have huinv_l : u⁻¹ ∈ (V l).nonunits := (V l).inv_mem_nonunits_iff.mpr (Or.inr hul)
            have hu0 : u ≠ 0 := mul_ne_zero hb0 (inv_ne_zero ha0)
            have hw_eq : w = algebraMap k K c * (u⁻¹ + algebraMap k K c)⁻¹ := by
              dsimp only [w]
              have hne' : u⁻¹ + algebraMap k K c ≠ 0 := fun h => hdenom_ne (by
                have := congrArg (u * ·) h
                rw [mul_add, mul_inv_cancel₀ hu0, mul_zero, mul_comm u] at this; exact this)
              field_simp [hu0, hdenom_ne, hne']
            have hsum_not_nu : u⁻¹ + algebraMap k K c ∉ (V l).nonunits := by
              intro hnu
              have hc_nu : algebraMap k K c ∈ (V l).nonunits := by
                have : algebraMap k K c = (u⁻¹ + algebraMap k K c) - u⁻¹ := by ring
                rw [this]; exact (V l).nonunits.sub_mem hnu huinv_l
              have h1 := mul_mem_nonunits_of_mem_of_mem_nonunits (V l) ((hV_mem l).1 c⁻¹) hc_nu
              rw [← map_mul, inv_mul_cancel₀ hc0, map_one] at h1
              exact ((V l).mem_nonunits_iff.mp h1).ne (map_one _)
            have hsum_inv : (u⁻¹ + algebraMap k K c)⁻¹ ∈ V l := by
              by_contra hnot
              exact hsum_not_nu ((V l).mem_nonunits_iff_or.mpr (Or.inr hnot))
            rw [hw_eq]
            exact (V l).mul_mem _ _ ((hV_mem l).1 c) hsum_inv
        · have hu0 : u ≠ 0 := mul_ne_zero hb0 (inv_ne_zero ha0)
          have hne' : u⁻¹ + algebraMap k K c ≠ 0 := fun h => hdenom_ne (by
            have := congrArg (u * ·) h
            rw [mul_add, mul_inv_cancel₀ hu0, mul_zero, mul_comm u] at this; exact this)
          have hsub_eq : w - 1 = -(u⁻¹ * (u⁻¹ + algebraMap k K c)⁻¹) := by
            dsimp only [w]
            field_simp [hu0, hdenom_ne, hne']
            ring
          have hsum_not_nu : u⁻¹ + algebraMap k K c ∉ (V i).nonunits := by
            intro hnu
            have hc_nu : algebraMap k K c ∈ (V i).nonunits := by
              have : algebraMap k K c = (u⁻¹ + algebraMap k K c) - u⁻¹ := by ring
              rw [this]; exact (V i).nonunits.sub_mem hnu huinv_i
            have h1 := mul_mem_nonunits_of_mem_of_mem_nonunits (V i) ((hV_mem i).1 c⁻¹) hc_nu
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one] at h1
            exact ((V i).mem_nonunits_iff.mp h1).ne (map_one _)
          have hsum_inv : (u⁻¹ + algebraMap k K c)⁻¹ ∈ V i := by
            by_contra hnot
            exact hsum_not_nu ((V i).mem_nonunits_iff_or.mpr (Or.inr hnot))
          rw [hsub_eq]
          exact (V i).nonunits.neg_mem (mul_mem_nonunits_of_mem_nonunits_of_mem (V i) huinv_i hsum_inv)
        · have hcu_nu : algebraMap k K c * u ∈ (V j).nonunits :=
            mul_mem_nonunits_of_mem_of_mem_nonunits (V j) ((hV_mem j).1 c) hu_j
          obtain ⟨_, hd_not_nu⟩ := hdenom_unit j ((V j).nonunits_subset hu_j)
          have hd_inv : (1 + algebraMap k K c * u)⁻¹ ∈ V j := by
            by_contra hnot
            exact hd_not_nu ((V j).mem_nonunits_iff_or.mpr (Or.inr hnot))
          exact mul_mem_nonunits_of_mem_nonunits_of_mem (V j) hcu_nu hd_inv
      choose w hw_V hw_i hw_j using hex_w
      let w' : Fin m → K := fun j => if h : j = i then 1 else w j h
      let y' : K := ∏ j : Fin m, w' j
      have hw'_V : ∀ j l : Fin m, w' j ∈ V l := by
        intro j l; dsimp only [w']; split_ifs with h
        · exact (V l).one_mem
        · exact hw_V j h l
      refine ⟨y', fun l => prod_mem fun j _ => hw'_V j l, ?_, ?_⟩
      · have hy'_V : y' ∈ V i := prod_mem fun j _ => hw'_V j i
        have hres_y' : res i ⟨y', hy'_V⟩ = 1 := by
          have hprod_sub : (⟨y', hy'_V⟩ : V i) = ∏ j : Fin m, (⟨w' j, hw'_V j i⟩ : V i) := by
            apply Subtype.ext; simp [y']
          rw [hprod_sub, map_prod]
          refine Finset.prod_eq_one fun j _ => ?_
          dsimp only [w']
          split_ifs with h
          · exact map_one (res i)
          · have hsub0 : res i (⟨w j h, hw_V j h i⟩ - 1) = 0 :=
              (hres_ker i _).mpr (hw_i j h)
            rw [map_sub, map_one, sub_eq_zero] at hsub0
            exact hsub0
        have hsub0 : res i (⟨y', hy'_V⟩ - 1) = 0 := by rw [map_sub, map_one, hres_y', sub_self]
        exact (hres_ker i _).mp hsub0
      · intro l hli
        refine (prod_mem_nonunits_iff (V l) Finset.univ w' (fun j _ => hw'_V j l)).mpr
          ⟨l, Finset.mem_univ l, ?_⟩
        dsimp only [w']
        rw [dite_eq_right (fun h => absurd h hli)]
        exact hw_j l hli
    choose y hy_V hy_i hy_ne using hex_y
    have hli : LinearIndependent F y := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne_g
      push Not at hne_g
      have hF_rep : ∀ i : Fin m, ∃ p q : Polynomial k, q ≠ 0 ∧ (g i : K) = ψ_inv p / ψ_inv q :=
        fun i => (g i).2
      choose p_num p_den hp_den hg_eq using hF_rep
      let D : Polynomial k := ∏ j : Fin m, p_den j
      have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp_den j
      have hD_psi : ψ_inv D ≠ 0 := fun h => hD0 (hψ_inv_inj (by simpa using h))
      let r : Fin m → Polynomial k := fun i => p_num i * ∏ j ∈ Finset.univ.erase i, p_den j
      have hr_eq : ∀ i : Fin m, ψ_inv (r i) = ψ_inv D * (g i : K) := by
        intro i
        rw [hg_eq i]
        have hDi : D = p_den i * ∏ j ∈ Finset.univ.erase i, p_den j :=
          (Finset.mul_prod_erase Finset.univ p_den (Finset.mem_univ i)).symm
        have hpi0 : ψ_inv (p_den i) ≠ 0 := fun h => hp_den i (hψ_inv_inj (by simpa using h))
        dsimp only [r]
        rw [hDi, map_mul, map_mul]
        field_simp [hpi0]
      have hr_ne : ∃ i, r i ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hne_g
        refine ⟨i₀, fun h0 => ?_⟩
        have h1 := hr_eq i₀
        rw [h0, map_zero] at h1
        have hgK0 : (g i₀ : K) ≠ 0 := fun h => hi₀ (Subtype.ext h)
        exact mul_ne_zero hD_psi hgK0 h1.symm
      obtain ⟨e, q, hq, ⟨i₀, hi₀⟩⟩ := exists_primitive_poly_family r hr_ne
      have hsum_q : ∑ i : Fin m, ψ_inv (q i) * y i = 0 := by
        have hsum_r : ∑ i : Fin m, ψ_inv (r i) * y i = 0 := by
          have h1 : ψ_inv D * ∑ i : Fin m, (g i : K) * y i = 0 := by
            have hg' : ∑ i : Fin m, (g i : K) * y i = 0 := hg
            rw [hg', mul_zero]
          rw [Finset.mul_sum] at h1
          refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
          rw [hr_eq i, mul_assoc]
        have hfac : (t⁻¹) ^ e * ∑ i : Fin m, ψ_inv (q i) * y i = 0 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_r
          rw [hq i, map_mul, map_pow, hψ_inv_X, mul_assoc]
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero e (inv_ne_zero ht0))
      have ⟨htinv₀, hR_V₀⟩ := hV_tinv (V i₀) (hV_mem i₀)
      have hres_q : ∀ i : Fin m, res i₀ ⟨ψ_inv (q i), hR_V₀ ⟨q i, rfl⟩⟩ = (q i).coeff 0 := by
        intro i
        obtain ⟨q₁, hq₁⟩ : Polynomial.X ∣ q i - Polynomial.C ((q i).coeff 0) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
        have hdiff_nu : ψ_inv (q i) - algebraMap k K ((q i).coeff 0) ∈ (V i₀).nonunits := by
          have hC : ψ_inv (Polynomial.C ((q i).coeff 0)) = algebraMap k K ((q i).coeff 0) := by
            change ψ_inv (algebraMap k (Polynomial k) _) = _; exact AlgHom.commutes ψ_inv _
          rw [← hC, ← map_sub, hq₁, map_mul, hψ_inv_X]
          exact mul_mem_nonunits_of_mem_nonunits_of_mem (V i₀) htinv₀ (hR_V₀ ⟨q₁, rfl⟩)
        have hsub0 : res i₀ (⟨ψ_inv (q i), hR_V₀ ⟨q i, rfl⟩⟩ - ⟨algebraMap k K ((q i).coeff 0), (hV_mem i₀).1 _⟩) = 0 :=
          (hres_ker i₀ _).mpr hdiff_nu
        rw [map_sub, hres_k i₀, sub_eq_zero] at hsub0
        exact hsub0
      have hres_y : ∀ i : Fin m, res i₀ ⟨y i, hy_V i i₀⟩ = if i = i₀ then 1 else 0 := by
        intro i
        split_ifs with h
        · subst h
          have hsub0 : res i (⟨y i, hy_V i i⟩ - 1) = 0 := (hres_ker i _).mpr (hy_i i)
          rw [map_sub, map_one, sub_eq_zero] at hsub0; exact hsub0
        · exact (hres_ker i₀ _).mpr (hy_ne i i₀ (Ne.symm h))
      have hsum_sub : (∑ i : Fin m, (⟨ψ_inv (q i), hR_V₀ ⟨q i, rfl⟩⟩ : V i₀) * ⟨y i, hy_V i i₀⟩) = 0 := by
        apply Subtype.ext; simpa using hsum_q
      have h0 := congrArg (res i₀) hsum_sub
      rw [map_zero, map_sum] at h0
      simp_rw [map_mul, hres_q, hres_y] at h0
      simp [hi₀] at h0
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨hne, hfin, hres⟩

/-- Pull back a valuation subring along a field equivalence `e : K ≃+* K`:
`x ∈ comapVal e V ↔ e x ∈ V`. -/
def comapVal {K : Type*} [Field K] (e : K ≃+* K) (V : ValuationSubring K) :
    ValuationSubring K where
  toSubring := V.toSubring.comap e.toRingHom
  mem_or_inv_mem' := fun x => by
    change e x ∈ V ∨ e x⁻¹ ∈ V
    rw [map_inv₀]
    exact V.mem_or_inv_mem (e x)

lemma mem_comapVal {K : Type*} [Field K] (e : K ≃+* K) (V : ValuationSubring K) (x : K) :
    x ∈ comapVal e V ↔ e x ∈ V := Iff.rfl

lemma mem_nonunits_comapVal {K : Type*} [Field K] (e : K ≃+* K) (V : ValuationSubring K) (x : K) :
    x ∈ (comapVal e V).nonunits ↔ e x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, mem_comapVal,
    map_inv₀, map_eq_zero_iff e e.injective]

end ValuationsAtInfinity

end GroupScheme

end AlgebraicGeometry
