/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Chain
import CompleteReducibility.SerreRankBound.Labels

/-!
# Homomorphisms from `SL₂` which are not completely reducible: chains of roots and heights

Let `H` be semisimple of type `t` in odd characteristic `p`, and let `φ : SL₂ → H` be a homomorphism whose image is not `H`-completely reducible.

* `exists_generic_chain`: there are a parabolic subgroup `P_c`, a homomorphism `ψ : SL₂ → L_c` with cocharacter `γ`, a level of `c` and an `i`, and for `s + s' = p - 2` a chain of `p` roots in
  this level such that no coefficient of a simple root decreases, and the value at `γ` grows by `2 pⁱ` in `s` steps, then by `2 pⁱ⁺¹`, then by `2 pⁱ` in `s'` steps.
* `gcr_of_heights`: **a bound for `p` in terms of heights of roots.** Let `r₀` be the maximum of `ht β' - ht β` for positive roots `β ≤ β'` with the same nonzero coefficient at some `α_j`,
  and `r₁` the same maximum when a second coefficient is also equal. If `p - 2 > r₁` and `2 (p - 1) > r₀` then the image of every homomorphism from `SL₂` is completely reducible.

If `⟨α_k, γ⟩ > 2 pⁱ` for some simple root `α_k` of `L_c`, then the first `p - 2` steps do not change the coefficient of `α_k`, and each step increases the height. If there is no such `k`,
then the value at `γ` grows by at most `2 pⁱ` times the height, and it grows by `4 (p - 1) pⁱ` in the chain.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Dominance (exists_dominant)
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `u ∈ R_u(P_γ)` if the coordinates of `γ(t) u γ(t)⁻¹` are polynomials in `t` and the values at `t = 0` are those of the neutral element. -/
theorem mem_uniSubgroup_of_polynomial (γ : Cocharacter k (Spec[k] A)) (u : WithConv (A →ₐ[k] k)) (h : ∀ a, ∃ q : Polynomial k, q.eval 0 = Coalgebra.counit (R := k) a ∧
      ∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) : u ∈ uniSubgroup k k γ := by
  have key : ∀ (a : A) (q : Polynomial k), (∀ t : kˣ, (cocharEval (k := k) γ t * u * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k)) →
      (orbitHom k k γ u).ofConv a = polyToLaurent k q := by
    intro a q hq
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_
    have h1 := hq t
    rw [← convPost_laurentEvalT_orbitHom, convPost_ofConv_apply] at h1
    rw [map_sub, h1, sub_eq_zero]
    have : (laurentEvalT (k := k) k t).comp (polyToLaurent k) = Polynomial.aeval (t : k) := by
      ext
      change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
      rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
      simp
    exact ((AlgHom.congr_fun this q).trans (Polynomial.aeval_def _ _)).symm
  rw [mem_uniSubgroup_iff]
  constructor
  · intro a n hn
    obtain ⟨q, -, hq⟩ := h a
    rw [← orbitHom_coeff, key a q hq]
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact polyToLaurent_coeff_negSucc k q m
  · intro a
    obtain ⟨q, h0, hq⟩ := h a
    rw [← orbitHom_coeff, key a q hq]
    change _ = Coalgebra.counit (R := k) a
    rw [← h0, ← Polynomial.coeff_zero_eq_eval_zero]
    exact polyToLaurent_coeff_ofNat k q 0

/-- The values of a regular function on `SL₂` at the matrices `x(t)` are given by a polynomial. -/
theorem exists_poly_val (F : SLHopf k (Fin 2)) : ∃ q : Polynomial k, ∀ t : k, (SLHopf.pt (k := k) (upper t)).ofConv F = q.eval t := by
  let U : Matrix.SpecialLinearGroup (Fin 2) (Polynomial k) := ⟨!![1, Polynomial.X; 0, 1], by simp [Matrix.det_fin_two]⟩
  refine ⟨(SLHopf.pt (k := k) U).ofConv F, fun t => ?_⟩
  have h : (SLHopf.pt (k := k) (upper t)).ofConv = (Polynomial.aeval t).comp (SLHopf.pt (k := k) U).ofConv := by
    refine SLHopf.algHom_ext fun i j => ?_
    rw [SLHopf.pt_glX, AlgHom.comp_apply, SLHopf.pt_glX]
    fin_cases i <;> fin_cases j <;> simp [U, upper]
  rw [h]; exact (Polynomial.aeval_def _ _)

/-- The image of `x(s)` lies in the unipotent radical of `P_y` if `y = N c + γ`, where `γ` is the cocharacter of `ψ` and `c` centralises the image. -/
theorem upper_mem_uniSubgroup {ψ : A →ₐc[k] SLHopf k (Fin 2)} {c γ y : Cocharacter k (Spec[k] A)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : ∀ x, kPointsPullHom (k := k) ψ x ∈ leviSubgroup k k c) {N : ℕ} (hy : ∀ t, cocharEval (k := k) y t = cocharEval (k := k) c (t ^ N) * cocharEval (k := k) γ t) (s : k) :
    ptHom ψ (upper s) ∈ uniSubgroup k k y := by
  refine mem_uniSubgroup_of_polynomial y _ fun a => ?_
  obtain ⟨q, hq⟩ := exists_poly_val (ψ a)
  refine ⟨q.comp (Polynomial.C s * Polynomial.X ^ 2), ?_, fun t => ?_⟩
  · rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [← hq, upper_zero]
    have h1 : ptHom ψ 1 = 1 := map_one _
    have h2 : (ptHom ψ 1).ofConv a = (SLHopf.pt (k := k) (1 : Matrix.SpecialLinearGroup (Fin 2) k)).ofConv (ψ a) := rfl
    rw [← h2, h1]; rfl
  · have h1 : ∀ g, Commute (cocharEval (k := k) c (t ^ N)) (ptHom ψ g) := fun g => (mem_leviSubgroup_iff_commute c _).1 (hψ _) (t ^ N)
    have h2 : cocharEval (k := k) y t * ptHom ψ (upper s) * (cocharEval (k := k) y t)⁻¹ = ptHom ψ (upper (s * (t : k) ^ 2)) := by
      have h3 : tor t * upper s * (tor t)⁻¹ = upper (s * (t : k) ^ 2) := by
        rw [mul_inv_eq_iff_eq_mul]
        apply ext_fin <;> simp only [mul_fin] <;> simp [upper, tor]
        field_simp
      have h4 : ptHom ψ (upper (s * (t : k) ^ 2)) = cocharEval (k := k) γ t * ptHom ψ (upper s) * (cocharEval (k := k) γ t)⁻¹ := by
        rw [← h3, map_mul, map_mul, map_inv, hγ]
      calc _ = cocharEval (k := k) c (t ^ N) * (cocharEval (k := k) γ t * ptHom ψ (upper s) * (cocharEval (k := k) γ t)⁻¹) * (cocharEval (k := k) c (t ^ N))⁻¹ := by
            rw [hy]; group
        _ = _ := by rw [← h4, (h1 _).eq, mul_inv_cancel_right]
    rw [h2]
    change (SLHopf.pt (k := k) (upper (s * (t : k) ^ 2))).ofConv (ψ a) = _
    rw [hq]; simp

section Torus
variable [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- `R_u(P_y) ≤ P_θ` if `θ ≥ 0` on the roots with `y > 0`. -/
theorem uniSubgroup_le_parSubgroup_of_pos (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {y θ : Cocharacter k (Spec[k] A)} (hy : CocharFactorsThrough I y)
    (hθ : CocharFactorsThrough I θ) (h : ∀ β ∈ rootSet I hT.isTorus, 0 < cocharLatticeOf I y hy β → 0 ≤ cocharLatticeOf I θ hθ β) :
    uniSubgroup k k y ≤ parSubgroup k k θ := fun u hu => by
  obtain ⟨N, αs, r, -, h1, rfl⟩ := uni_prod I hred hT y hy ((killsIdeal_unipotent_iff k u).2 hu)
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  change rootPtGen I hred hT (αs s).2 (r s) ∈ _
  rw [rootPtGen_eq_rootPt]
  rcases (h _ (αs s).2 (h1 s)).eq_or_lt with h2 | h2
  · exact leviSubgroup_le_parSubgroup θ k (rootPt_mem_leviSubgroup_of_eq_zero I hred hT _ hθ h2.symm _)
  · exact rootPt_mem_parSubgroup_of_pos I hred hT _ hθ h2 _

/-- The elements of `P_θ` do not decrease the value at `θ`. -/
theorem le_of_proj_ne_zero {θ : Cocharacter k (Spec[k] A)} (hθ : CocharFactorsThrough I θ) {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k θ)
    {β β' : CharLattice k I} {v : PointDerivation k A} (hv : v ∈ pdWeightSpace I hT.isTorus β) (h : torusWeightProj I hT.isTorus β' (Ad g v) ≠ 0) :
    cocharLatticeOf I θ hθ β ≤ cocharLatticeOf I θ hθ β' := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (PointDerivation k A), f (torusWeightProj I hT.isTorus β' (Ad g v)) ≠ 0 := by
    by_contra! hc; exact h ((Module.forall_dual_apply_eq_zero_iff k _).1 hc)
  obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) (f ∘ₗ torusWeightProj I hT.isTorus β') v
  obtain ⟨q, hq⟩ := exists_polynomial_conj_eq hg F
  have hA : ∀ x y : WithConv (A →ₐ[k] k), ∀ w, Ad (x * y) w = Ad x (Ad y w) := fun x y w => LinearMap.congr_fun (map_mul (AdRep k A) x y) w
  obtain ⟨m, hm⟩ : ∃ m : ℕ, cocharLatticeOf I θ hθ β = cocharLatticeOf I θ hθ β' + (m + 1 : ℕ) := ⟨(cocharLatticeOf I θ hθ β - cocharLatticeOf I θ hθ β' - 1).toNat, by omega⟩
  have key : ∀ t : kˣ, (t : k) ^ (m + 1) * q.eval (t : k) = f (torusWeightProj I hT.isTorus β' (Ad g v)) := fun t => by
    rw [← hq, ← hF]
    change (t : k) ^ (m + 1) * f (torusWeightProj I hT.isTorus β' (Ad (cocharEval (k := k) θ t * g * (cocharEval (k := k) θ t)⁻¹) v)) = _
    have h1 : Ad (cocharEval (k := k) θ t)⁻¹ v = ((t : k) ^ cocharLatticeOf I θ hθ β)⁻¹ • v := by
      have h2 := Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hθ t hv
      have h3 := congrArg (Ad (cocharEval (k := k) θ t)⁻¹) h2
      rw [← hA, inv_mul_cancel, map_smul] at h3
      rw [eq_inv_smul_iff₀ (zpow_ne_zero _ t.ne_zero), ← h3]
      exact LinearMap.congr_fun (map_one (AdRep k A)) v
    rw [hA, hA, h1, map_smul, map_smul, map_smul, map_smul, proj_Ad I hT hθ, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hθ t (torusWeightProj_mem_pdWeightSpace I hT.isTorus β' _),
      map_smul, smul_eq_mul, smul_eq_mul, hm, zpow_add₀ t.ne_zero, zpow_natCast]
    have := t.ne_zero
    field_simp
  have : Infinite k := IsAlgClosed.instInfinite
  have h1 : Polynomial.X ^ (m + 1) * q = Polynomial.C (f (torusWeightProj I hT.isTorus β' (Ad g v))) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    have := key (Units.mk0 t ht)
    rw [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact this
  have h2 := congrArg (Polynomial.eval 0) h1
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, zero_pow (by omega), zero_mul] at h2
  exact hf h2.symm

/-- A step between two roots of the same level of `c`: no coefficient of a simple root decreases, and the value at `γ` grows by `2 m`. -/
def Up (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {r : ℕ} (a : Fin r → rootSet I hT.isTorus) (D : Dat) (C Γ : CharLattice k I →+ ℤ) (m : ℕ)
    (β β' : rootSet I hT.isTorus) : Prop :=
  C β'.1 = C β.1 ∧ Γ β'.1 = Γ β.1 + 2 * m ∧ ∀ j, cw hred hT a D j β.1 ≤ cw hred hT a D j β'.1

theorem Reach.map {ι ι' : Type*} {R : ι → ι → Prop} {R' : ι' → ι' → Prop} (e : ι → ι') (h : ∀ x y, R x y → R' (e x) (e y)) (j : ℕ) : ∀ {x y}, Reach R j x y → Reach R' j (e x) (e y) := by
  induction j with
  | zero => intro x y h; exact congrArg e h
  | succ j ih => rintro x y ⟨δ, h1, h2⟩; exact ⟨e δ, ih h1, h _ _ h2⟩

/-- `ψ(x(1))` lies in the parabolic subgroups defined by the fundamental coweights. -/
theorem upper_mem_parSubgroup (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus}
    {D : Dat} (h : IsLabelled b a D) (hD : D.Valid r) {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D r L N₀) {c γ y : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hγI : CocharFactorsThrough I γ) (hy : CocharFactorsThrough I y) {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {N : ℕ} (hyN : cocharLatticeOf I y hy = cocharLatticeOf I γ hγI + N • cocharLatticeOf I c hc)
    (hdom : ∀ j, 0 ≤ cocharLatticeOf I y hy (a j).1) {j : Fin r} {θ : Cocharacter k (Spec[k] A)} (hθ : CocharFactorsThrough I θ) (hθj : cocharLatticeOf I θ hθ = cw hred hT a D j) :
    ptHom ψ (upper 1) ∈ parSubgroup k k θ := by
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  have hyt : ∀ t, cocharEval (k := k) y t = cocharEval (k := k) c (t ^ N) * cocharEval (k := k) γ t := fun t => by
    have h5 := cocharEval_zpow_eq_mul I hT.isTorus hy hγI hc 1 N (fun x => by rw [hyN, one_mul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]) t
    rw [zpow_one, zpow_natCast] at h5
    rw [h5, ← hγ]
    exact ((mem_leviSubgroup_iff_commute c _).1 (hψ ⟨_, rfl⟩) (t ^ N)).symm.eq
  refine uniSubgroup_le_parSubgroup_of_pos hred hT hy hθ (fun β hβ h7 => ?_) (upper_mem_uniSubgroup hγ (fun x => hψ ⟨x, rfl⟩) hyt 1)
  rw [hθj, cw_eq]
  have h8 := d_mul_apply h hD (cocharLatticeOf I y hy) ⟨β, hβ⟩
  rcases hL.sign _ (mem_rootList h hL ⟨β, hβ⟩) with ⟨h9, -⟩ | ⟨h9, -⟩
  · exact h9 j
  · refine absurd (mul_pos hd h7) (not_lt.2 ?_)
    rw [h8]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (by rw [cw_eq]; exact h9 j) (hdom j)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1000000 in
/-- **Chains of roots in a level**, for a given cocharacter `c` and a given base. -/
theorem exists_chain_of_link (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus}
    {D : Dat} (h : IsLabelled b a D) (hD : D.Valid r) {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D r L N₀) {c γ y : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hγI : CocharFactorsThrough I γ) (hy : CocharFactorsThrough I y) {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {N : ℕ} (hyN : cocharLatticeOf I y hy = cocharLatticeOf I γ hγI + N • cocharLatticeOf I c hc)
    (hdom : ∀ j, 0 ≤ cocharLatticeOf I y hy (a j).1) {n : ℤ} (hn : n ≠ 0) {i : ℕ} (hlink : HasLink p i (mat (adAct ψ)) (lev c n)) {s s' : ℕ} (hs : s + s' + 2 = p) :
    ∃ β₀ β₁ β₂ β₃ : rootSet I hT.isTorus, cocharLatticeOf I c hc β₀.1 = n ∧ cocharLatticeOf I γ hγI β₀.1 = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i) ∧
      Reach (Up hred hT a D (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) (p ^ i)) s β₀ β₁ ∧ Up hred hT a D (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) (p ^ (i + 1)) β₁ β₂ ∧
      Reach (Up hred hT a D (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) (p ^ i)) s' β₂ β₃ := by
  have : Infinite k := IsAlgClosed.instInfinite
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  obtain ⟨σ, hσ, hrat⟩ := exists_levelRep (hred := hred) (hT := hT) (hc := hc) ψ hψ hn
  let w : Lev I hT c hc n → ℤ := fun β => cocharLatticeOf I γ hγI β.1.1
  have hsingle : ∀ β, levVec I hred hT c hc n (Pi.single β 1) = rootDer I hred hT β.1.2 := fun β => by
    change ∑ β', (Pi.single β 1 : Lev I hT c hc n → k) β' • rootDer I hred hT β'.1.2 = _
    rw [Finset.sum_eq_single β (fun β' _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
  have hdiag : Diag (mat σ) w := fun t z β => by
    rw [mat_apply]
    refine congrFun (levVec_injective (hred := hred) n (a₁ := σ (SLHopf.pt (tor t)) z) (a₂ := fun β => ((t ^ w β : kˣ) : k) * z β) ((hσ _ z).trans ?_)) β
    change Ad (ptHom ψ (tor t)) _ = ∑ β, _ • rootDer I hred hT β.1.2
    rw [hγ, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, Ad_of_mem_pdWeightSpace I hT.isTorus _ (cocharEval_kills I γ hγI t) (rootDer_mem_pdWeightSpace I hred hT β.1.2), torusPtChar_cocharEval I γ hγI, smul_smul,
      Units.val_zpow_eq_zpow_val, mul_comm]
  -- transport of the composition factor
  have hrange : ∀ v ∈ lev c n, ∃ z, levVec I hred hT c hc n z = v := fun v hv => by
    have h1 : v ∈ dynWeightSpace c n := mem_dynWeightSpace_of_Ad c fun t => by rw [hv t, Units.val_zpow_eq_zpow_val]
    have h2 := proj_mem_span I hred hT c hc hn v
    rw [(mem_dynWeightSpace_iff _ _ _).1 h1] at h2
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range (levVec I hred hT c hc n)) h2
    rintro _ ⟨β, rfl⟩
    exact ⟨Pi.single β 1, hsingle β⟩
  obtain ⟨e, he⟩ := LinearMap.exists_leftInverse_of_injective (levVec I hred hT c hc n) (LinearMap.ker_eq_bot.2 (levVec_injective n))
  have he' : ∀ z, e (levVec I hred hT c hc n z) = z := fun z => LinearMap.congr_fun he z
  have hlink' : HasLink p i (mat σ) ⊤ := hlink.map e (fun v hv h0 => by
      obtain ⟨z, rfl⟩ := hrange v hv
      rw [he'] at h0; rw [h0, map_zero]) (fun _ _ => trivial) fun g v hv => by
    obtain ⟨z, rfl⟩ := hrange v hv
    rw [he', mat_apply, mat_apply]
    exact (congrArg e (hσ (SLHopf.pt g) z)).symm.trans (he' _)
  obtain ⟨D', hx, hy'⟩ := exists_polyLE_mat hrat
  obtain ⟨β₀, β₁, β₂, β₃, h1, h2, h3, h4⟩ := exists_chain hdiag hx hy' hlink' hs
  -- the nonzero entries
  have hstep : ∀ m β β', Arr (mat σ) w m β β' → Up hred hT a D (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) m β.1 β'.1 := fun m β β' ⟨h5, h6⟩ => by
    refine ⟨β'.2.trans β.2.symm, h5, fun j => ?_⟩
    obtain ⟨θ, hθ, hθj⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a D j)
    rw [← hθj]
    refine le_of_proj_ne_zero (hT := hT) hθ (upper_mem_parSubgroup hred hT h hD hL hc hγI hy hγ hψ hyN hdom hθ hθj) (v := rootDer I hred hT β.1.2) (rootDer_mem_pdWeightSpace I hred hT β.1.2) ?_
    · have h7 : Ad (ptHom ψ (upper 1)) (rootDer I hred hT β.1.2) = levVec I hred hT c hc n (mat σ (upper 1) (Pi.single β 1)) := by
        rw [← hsingle β, mat_apply]
        exact (hσ (SLHopf.pt (upper 1)) _).symm
      rw [h7]
      change torusWeightProj I hT.isTorus β'.1.1 (∑ δ, _ • rootDer I hred hT δ.1.2) ≠ 0
      rw [map_sum, Finset.sum_eq_single β']
      · rw [map_smul, (mem_pdWeightSpace_iff I hT.isTorus _ _).1 (rootDer_mem_pdWeightSpace I hred hT β'.1.2)]
        exact smul_ne_zero h6 (rootDer_ne_zero I hred hT β'.1.2)
      · intro δ _ hne
        rw [map_smul, torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => hne (Subtype.ext (Subtype.ext h.symm))) (rootDer_mem_pdWeightSpace I hred hT δ.1.2), smul_zero]
      · simp
  exact ⟨β₀.1, β₁.1, β₂.1, β₃.1, β₀.2, h1, h2.map _ (hstep _) _, hstep _ _ _ h3, h4.map _ (hstep _) _⟩

end Torus

/-! ### The generic situation -/

section Generic
variable [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1000000 in
/-- **Chains of roots.** Let `φ : SL₂ → H` be a homomorphism whose image is not completely reducible, with `H` semisimple of type `t`. Then there are a maximal torus `T`, a base
`α_1, …, α_r`, a cocharacter `c` of `T` and an `L_c`-irreducible homomorphism `ψ : SL₂ → L_c` which maps the diagonal torus into `T` by the cocharacter `γ`, such that
`⟨α_j, c⟩ ≥ 0` for all `j`, `⟨α_j, γ⟩ ≥ 0` for the simple roots `α_j` of `L_c`, and some level `n > 0` of `c` has the composition factor `(L(p - 2) ⊗ L(1)^[1])^[i]`. For
`s + s' = p - 2` this level contains a chain of roots which starts at the value `-2 (p - 1) pⁱ` of `γ` and has `s` steps of weight `2 pⁱ`, one of weight `2 pⁱ⁺¹`, and `s'` of weight `2 pⁱ`. -/
theorem exists_generic_chain {t : SimpleDynkinType} {D : Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank) {L : List (List ℤ)} {N₀ : ℕ}
    (hL : RootList D t.rank L N₀) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (φ : A →ₐc[k] SLHopf k (Fin 2))
    (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)) (hJ : IsMaxTorusIdeal k A J) (b : (reductiveRootDatum J hred hJ).Base) (a : Fin t.rank → rootSet J hJ.isTorus)
      (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c) (ψ : A →ₐc[k] SLHopf k (Fin 2)) (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough J γ) (n : ℤ) (i : ℕ),
      IsSemisimpleGroup J hred hJ ∧ IsLabelled b a D ∧ LIrr c (kPointsPullHom (k := k) ψ).range ∧ (∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) ∧ 0 < n ∧
      (∀ j, 0 ≤ cocharLatticeOf J c hc (a j).1) ∧ (∀ j, cocharLatticeOf J c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf J γ hγ (a j).1) ∧ HasLink p i (mat (adAct ψ)) (lev c n) ∧
      (∀ (j : Fin t.rank) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough J θ), cocharLatticeOf J θ hθ = cw hred hJ a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ) ∧
      ∀ s s' : ℕ, s + s' + 2 = p → ∃ β₀ β₁ β₂ β₃ : rootSet J hJ.isTorus, cocharLatticeOf J c hc β₀.1 = n ∧ cocharLatticeOf J γ hγ β₀.1 = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i) ∧
        Reach (Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ i)) s β₀ β₁ ∧
        Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ (i + 1)) β₁ β₂ ∧
        Reach (Up hred hJ a D (cocharLatticeOf J c hc) (cocharLatticeOf J γ hγ) (p ^ i)) s' β₂ β₃ := by
  have := SLHopf.isDomain (k := k) (n := 2) (by norm_num)
  obtain ⟨c, hmin⟩ := exists_minimal (kPointsPullHom (k := k) φ).range
  have hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c := fun x => hmin.1 ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_limHom c φ hφ
  have hψL : ∀ x, kPointsPullHom (k := k) ψ x ∈ leviSubgroup k k c := fun x => by rw [hψ]; exact limitMapPoints_mem_leviSubgroup c _
  obtain ⟨γ, hγ⟩ := exists_cochar ψ
  obtain ⟨J, hJ, hc, hγJ⟩ := exists_maxTorus_pair c γ fun s s' => by rw [← hγ]; exact (mem_leviSubgroup_iff_commute c _).1 (hψL _) s
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hssJ := isSemisimpleGroup_of_maxTorus hred hT hJ hss
  obtain ⟨b₀, e₀, he₀⟩ := isOfDynkinType_of_isMaxTorus hJ hty
  -- a base for which `N c + γ` is dominant
  let N : ℕ := 1 + ∑ β : rootSet J hJ.isTorus, (cocharLatticeOf J γ hγJ β.1).natAbs
  have hN : ∀ β : rootSet J hJ.isTorus, |cocharLatticeOf J γ hγJ β.1| < N := fun β => by
    have h1 : (cocharLatticeOf J γ hγJ β.1).natAbs ≤ ∑ β : rootSet J hJ.isTorus, (cocharLatticeOf J γ hγJ β.1).natAbs :=
      Finset.single_le_sum (f := fun β : rootSet J hJ.isTorus => (cocharLatticeOf J γ hγJ β.1).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
    have h3 : (cocharLatticeOf J γ hγJ β.1).natAbs < N := by simp only [N]; omega
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  obtain ⟨y, hy, hyN⟩ := exists_cocharLatticeOf_eq J hJ.isTorus (cocharLatticeOf J γ hγJ + N • cocharLatticeOf J c hc)
  have hyv : ∀ x, cocharLatticeOf J y hy x = cocharLatticeOf J γ hγJ x + N * cocharLatticeOf J c hc x := fun x => by
    rw [hyN, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  obtain ⟨b, ε, he, hya⟩ := exists_dominant b₀ e₀ (cocharLatticeOf J y hy)
  let a : Fin t.rank → rootSet J hJ.isTorus := fun i => (ε i).1
  have h : IsLabelled b a D := isLabelled_of_cartanMatrix (he.trans he₀) hC
  have hca : ∀ j, 0 ≤ cocharLatticeOf J c hc (a j).1 := fun j => by
    by_contra hlt
    have h1 := hya j
    rw [hyv] at h1
    have h3 := abs_lt.1 (hN (a j))
    change 0 ≤ cocharLatticeOf J γ hγJ (a j).1 + N * cocharLatticeOf J c hc (a j).1 at h1
    have h4 : (N : ℤ) * cocharLatticeOf J c hc (a j).1 ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  have hγa : ∀ j, cocharLatticeOf J c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf J γ hγJ (a j).1 := fun j h0 => by
    have h1 := hya j
    rw [hyv] at h1
    change 0 ≤ cocharLatticeOf J γ hγJ (a j).1 + N * cocharLatticeOf J c hc (a j).1 at h1
    rwa [h0, mul_zero, add_zero] at h1
  have hirr : LIrr c (kPointsPullHom (k := k) ψ).range := by
    have h1 := hmin.lirr
    rwa [show limitImage c (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range from by
      ext y
      rw [mem_limitImage_iff c hmin.1]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, hψ x⟩
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, (hψ x).symm⟩] at h1
  obtain ⟨n, hn0, hns⟩ : ∃ n : ℤ, 0 < n ∧ ¬ LevelSplits J hred hJ c hc ψ n := by
    by_contra! hcon
    exact hn (gcr_of_levelSplits hred J hJ φ c hc hmin ψ hψ hcon)
  obtain ⟨i, hlink⟩ := exists_link_of_not_levelSplits (p := p) h2 hns
  exact ⟨J, inferInstance, inferInstance, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, hssJ, h, hirr, hγ, hn0, hca, hγa, hlink,
    fun j θ hθ hθj => upper_mem_parSubgroup hred hJ h hD hL hc hγJ hy hγ (fun x hx => by obtain ⟨x, rfl⟩ := hx; exact hψL x) hyN hya hθ hθj, fun s s' hs =>
    exists_chain_of_link hred hJ h hD hL hc hγJ hy hγ (fun x hx => by obtain ⟨x, rfl⟩ := hx; exact hψL x) hyN hya hn0.ne' hlink hs⟩

end Generic

/-! ### Coefficients of roots -/

section Coefficients
variable [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}

/-- The coefficient of `α_j` in the root `β`. -/
noncomputable def mc (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (a : Fin r → rootSet I hT.isTorus) (D : Dat) (β : rootSet I hT.isTorus) (j : Fin r) : ℤ :=
  cw hred hT a D j β.1 / D.d

theorem apply_eq_mc (h : IsLabelled b a D) (hD : D.Valid r) (y : CharLattice k I →+ ℤ) (β : rootSet I hT.isTorus) : y β.1 = ∑ j, mc hred hT a D β j * y (a j).1 := by
  have hd : (D.d : ℤ) ≠ 0 := by exact_mod_cast hD.dpos.ne'
  refine mul_left_cancel₀ hd ?_
  rw [d_mul_apply h hD y β, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mc, ← mul_assoc, Int.mul_ediv_cancel' (d_dvd_cw h hD j β)]

theorem coe_eq_ofFn (β : rootSet I hT.isTorus) : coe D r (List.ofFn (lab hred hT a β.1)) = List.ofFn (mc hred hT a D β) := by
  rw [coe]; congr 1; funext j; rw [mc, cw_eq]

/-- The coefficients of a root with a positive value at a dominant functional. -/
theorem mc_nonneg (h : IsLabelled b a D) (hD : D.Valid r) {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D r L N₀) {C : CharLattice k I →+ ℤ} (hC : ∀ j, 0 ≤ C (a j).1)
    {β : rootSet I hT.isTorus} (hβ : 0 < C β.1) (j : Fin r) : 0 ≤ cw hred hT a D j β.1 := by
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  rcases hL.sign _ (mem_rootList h hL β) with ⟨h9, -⟩ | ⟨h9, -⟩
  · rw [cw_eq]; exact h9 j
  · refine absurd (mul_pos hd hβ) (not_lt.2 ?_)
    rw [d_mul_apply h hD C β]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (by rw [cw_eq]; exact h9 j) (hC j)

variable {C Γ : CharLattice k I →+ ℤ}

/-- One step: the coefficients grow, those of the simple roots outside the Levi subgroup and those with a large value at `γ` do not change, and the height grows. -/
theorem Up.coeffs (h : IsLabelled b a D) (hD : D.Valid r) (hC : ∀ j, 0 ≤ C (a j).1) (hΓ : ∀ j, C (a j).1 = 0 → 0 ≤ Γ (a j).1) {m : ℕ} {β β' : rootSet I hT.isTorus}
    (hu : Up hred hT a D C Γ m β β') :
    (∀ j, mc hred hT a D β j ≤ mc hred hT a D β' j) ∧ (∀ j, 0 < C (a j).1 → mc hred hT a D β j = mc hred hT a D β' j) ∧
      (∀ j, C (a j).1 = 0 → 2 * (m : ℤ) < Γ (a j).1 → mc hred hT a D β j = mc hred hT a D β' j) ∧
      ∑ j, (mc hred hT a D β' j - mc hred hT a D β j) * Γ (a j).1 = 2 * m ∧ (0 < m → ∑ j, mc hred hT a D β j + 1 ≤ ∑ j, mc hred hT a D β' j) := by
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  obtain ⟨h1, h2, h3⟩ := hu
  have h4 : ∀ j, mc hred hT a D β j ≤ mc hred hT a D β' j := fun j => Int.ediv_le_ediv hd (h3 j)
  have hdiff : ∀ y : CharLattice k I →+ ℤ, ∑ j, (mc hred hT a D β' j - mc hred hT a D β j) * y (a j).1 = y β'.1 - y β.1 := fun y => by
    rw [apply_eq_mc h hD y β, apply_eq_mc h hD y β', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
  have h5 : ∀ j, 0 < C (a j).1 → mc hred hT a D β j = mc hred hT a D β' j := fun j hj => by
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (h4 j)) (hC j)).1 ((hdiff C).trans (by rw [h1, sub_self])) j (Finset.mem_univ j)
    have := (mul_eq_zero.1 h6).resolve_right hj.ne'
    linarith
  have h6 : ∀ j, 0 ≤ (mc hred hT a D β' j - mc hred hT a D β j) * Γ (a j).1 := fun j => by
    rcases (hC j).eq_or_lt with h7 | h7
    · exact mul_nonneg (sub_nonneg.2 (h4 j)) (hΓ j h7.symm)
    · rw [h5 j h7, sub_self, zero_mul]
  have h7 : ∑ j, (mc hred hT a D β' j - mc hred hT a D β j) * Γ (a j).1 = 2 * m := by rw [hdiff, h2]; ring
  refine ⟨h4, h5, fun j _ hj => ?_, h7, fun hm => ?_⟩
  · by_contra hne
    have h8 : 1 ≤ mc hred hT a D β' j - mc hred hT a D β j := by have := lt_of_le_of_ne (h4 j) hne; omega
    have h9 := Finset.single_le_sum (fun j _ => h6 j) (Finset.mem_univ j)
    rw [h7] at h9
    nlinarith
  · by_contra hlt
    have h8 : ∑ j, (mc hred hT a D β' j - mc hred hT a D β j) = 0 := le_antisymm (by rw [Finset.sum_sub_distrib]; omega) (Finset.sum_nonneg fun j _ => sub_nonneg.2 (h4 j))
    have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (h4 j)).1 h8
    rw [Finset.sum_eq_zero fun j hj => by rw [h9 j hj, zero_mul]] at h7
    omega

/-- Several steps. -/
theorem Reach.coeffs (h : IsLabelled b a D) (hD : D.Valid r) (hC : ∀ j, 0 ≤ C (a j).1) (hΓ : ∀ j, C (a j).1 = 0 → 0 ≤ Γ (a j).1) {m : ℕ} (hm : 0 < m) (s : ℕ) :
    ∀ {β β' : rootSet I hT.isTorus}, Reach (Up hred hT a D C Γ m) s β β' → C β'.1 = C β.1 ∧
      (∀ j, mc hred hT a D β j ≤ mc hred hT a D β' j) ∧ (∀ j, 0 < C (a j).1 → mc hred hT a D β j = mc hred hT a D β' j) ∧
      (∀ j, C (a j).1 = 0 → 2 * (m : ℤ) < Γ (a j).1 → mc hred hT a D β j = mc hred hT a D β' j) ∧
      ∑ j, (mc hred hT a D β' j - mc hred hT a D β j) * Γ (a j).1 = 2 * m * s ∧ ∑ j, mc hred hT a D β j + s ≤ ∑ j, mc hred hT a D β' j := by
  induction s with
  | zero => rintro β _ rfl; exact ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp, by simp⟩
  | succ s ih =>
    rintro β β' ⟨δ, h1, h2⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ih h1
    obtain ⟨f1, f2, f3, f4, f5⟩ := h2.coeffs h hD hC hΓ
    refine ⟨h2.1.trans e0, fun j => (e1 j).trans (f1 j), fun j hj => (e2 j hj).trans (f2 j hj), fun j hj hj' => (e3 j hj hj').trans (f3 j hj hj'), ?_, ?_⟩
    · push_cast
      rw [mul_add, mul_one, ← e4, ← f4, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have := f5 hm
      push_cast; linarith

end Coefficients

/-! ### The criterion -/

/-- The list `P` contains the vectors of coefficients of the positive roots, and differences of heights are bounded: by `r₀` for `l ≤ l'` with the same nonzero coefficient at some `j`,
and by `r₁` if another coefficient is also equal. -/
structure Heights (D : Dat) (r : ℕ) (L : List (List ℤ)) (P : List (List ℕ)) (r₀ r₁ : ℕ) : Prop where
  mem : ∀ l ∈ L, (∀ j, 0 ≤ SerreBound.cf D r j l) → coe D r l ∈ P.map (·.map Nat.cast)
  chk : ∀ l ∈ P, ∀ l' ∈ P, (∀ j : Fin r, l.getD j 0 ≤ l'.getD j 0) → ∀ j : Fin r, l.getD j 0 = l'.getD j 0 → 0 < l.getD j 0 →
    l'.sum ≤ l.sum + r₀ ∧ ((∃ j' : Fin r, j' ≠ j ∧ l.getD j' 0 = l'.getD j' 0) → l'.sum ≤ l.sum + r₁)

/-- **A bound for `p` in terms of heights.** -/
theorem gcr_of_heights [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
    {p : ℕ} [Fact p.Prime] [CharP k p] {t : SimpleDynkinType} {D : Dat} (hCt : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank)
    {L : List (List ℤ)} {N₀ : ℕ} (hL : RootList D t.rank L N₀) {P : List (List ℕ)} {r₀ r₁ : ℕ} (hP : Heights D t.rank L P r₀ r₁) (hss : IsSemisimpleGroup I hred hT)
    (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (h0 : r₀ < 2 * (p - 1)) (h1 : r₁ + 2 < p) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  by_contra hn
  obtain ⟨J, _, _, hJ, b, a, c, hc, ψ, γ, hγJ, n, i, -, h, -, -, hn0, hca, hγa, -, -, hch⟩ := exists_generic_chain hCt hD hL hss hty h2 φ hn
  obtain ⟨β₀, β₁, β₂, β₃, hβ, -, hr, hu, -⟩ := hch (p - 2) 0 (by omega)
  set C := cocharLatticeOf J c hc
  set Γ := cocharLatticeOf J γ hγJ
  have hq : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := Reach.coeffs h hD hca hγa hq _ hr
  obtain ⟨f1, f2, -, f4, -⟩ := hu.coeffs h hD hca hγa
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  -- the vectors of natural numbers
  have hvec : ∀ β : rootSet J hJ.isTorus, C β.1 = n → ∃ l ∈ P, (∀ j, mc hred hJ a D β j = (l.getD j 0 : ℕ)) ∧ ∑ j, mc hred hJ a D β j = (l.sum : ℕ) := fun β hβ => by
    have h3 := hP.mem _ (mem_rootList h hL β) fun j => by rw [← cw_eq]; exact mc_nonneg h hD hL hca (by rw [hβ]; exact hn0) j
    obtain ⟨l, hl, h4⟩ := List.mem_map.1 h3
    rw [coe_eq_ofFn] at h4
    have h5 : ∀ j : Fin t.rank, mc hred hJ a D β j = (l.getD j 0 : ℕ) := fun j => by
      have h6 : (l.map (Nat.cast : ℕ → ℤ)).getD j 0 = (List.ofFn (mc hred hJ a D β)).getD j 0 := by rw [h4]
      have h7 : (List.ofFn (mc hred hJ a D β)).getD j 0 = mc hred hJ a D β j := by simp
      have h8 : (l.map (Nat.cast : ℕ → ℤ)).getD j 0 = (l.getD j 0 : ℕ) := List.getD_map (d := 0) (f := (Nat.cast : ℕ → ℤ)) ..
      rw [← h7, ← h6, h8]
    refine ⟨l, hl, h5, ?_⟩
    rw [← List.sum_ofFn, ← h4, Nat.cast_list_sum]
  obtain ⟨l₀, hl₀, g0, g0'⟩ := hvec β₀ hβ
  obtain ⟨l₁, hl₁, g1, g1'⟩ := hvec β₁ (e0.trans hβ)
  obtain ⟨l₂, hl₂, g2, g2'⟩ := hvec β₂ (hu.1.trans (e0.trans hβ))
  -- a simple root outside the Levi subgroup
  obtain ⟨j₀, hj₀, hj₀'⟩ : ∃ j, 0 < C (a j).1 ∧ 0 < mc hred hJ a D β₀ j := by
    by_contra! hcon
    have h3 := apply_eq_mc h hD C β₀
    refine absurd (hn0.trans_eq (hβ.symm.trans h3)) (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
    rcases (hca j).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hcon j h4) h4.le
  have hle : ∀ {l l' : List ℕ} {β β' : rootSet J hJ.isTorus}, (∀ j, mc hred hJ a D β j = (l.getD j 0 : ℕ)) → (∀ j, mc hred hJ a D β' j = (l'.getD j 0 : ℕ)) →
      ∀ j, mc hred hJ a D β j ≤ mc hred hJ a D β' j → l.getD j 0 ≤ l'.getD j 0 := fun h3 h4 j h5 => by rw [h3, h4] at h5; exact_mod_cast h5
  have heq : ∀ {l l' : List ℕ} {β β' : rootSet J hJ.isTorus}, (∀ j, mc hred hJ a D β j = (l.getD j 0 : ℕ)) → (∀ j, mc hred hJ a D β' j = (l'.getD j 0 : ℕ)) →
      ∀ j, mc hred hJ a D β j = mc hred hJ a D β' j → l.getD j 0 = l'.getD j 0 := fun h3 h4 j h5 => by rw [h3, h4] at h5; exact_mod_cast h5
  have hpos : 0 < l₀.getD j₀ 0 := by have := g0 j₀; rw [this] at hj₀'; exact_mod_cast hj₀'
  by_cases hG : ∃ j, C (a j).1 = 0 ∧ 2 * ((p ^ i : ℕ) : ℤ) < Γ (a j).1
  · -- some simple root of the Levi subgroup has a large value
    obtain ⟨j, hj, hj'⟩ := hG
    have h3 := (hP.chk l₀ hl₀ l₁ hl₁ (fun j => hle g0 g1 j (e1 j)) j₀ (heq g0 g1 _ (e2 _ hj₀)) hpos).2
      ⟨j, fun h => by rw [h] at hj; exact hj₀.ne' hj, heq g0 g1 _ (e3 _ hj hj')⟩
    rw [g0', g1'] at e5
    have : l₀.sum + (p - 2) ≤ l₁.sum := by exact_mod_cast e5
    omega
  · push Not at hG
    have h3 := (hP.chk l₀ hl₀ l₂ hl₂ (fun j => hle g0 g2 j ((e1 j).trans (f1 j))) j₀ (heq g0 g2 _ ((e2 _ hj₀).trans (f2 _ hj₀))) hpos).1
    have h4 : ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * Γ (a j).1 = 2 * (p ^ i : ℕ) * (2 * (p - 1 : ℕ)) := by
      have h5 : ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * Γ (a j).1 = 2 * (p ^ i : ℕ) * (p - 2 : ℕ) + 2 * (p ^ (i + 1) : ℕ) := by
        rw [← e4, ← f4, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5]
      have h6 : ((p - 2 : ℕ) : ℤ) = p - 2 := by rw [Nat.cast_sub (by omega)]; rfl
      have h7 : ((p - 1 : ℕ) : ℤ) = p - 1 := by rw [Nat.cast_sub (by omega)]; rfl
      rw [h6, h7]; push_cast; ring
    have h5 : ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * Γ (a j).1 ≤ ∑ j, (mc hred hJ a D β₂ j - mc hred hJ a D β₀ j) * (2 * (p ^ i : ℕ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases (hca j).eq_or_lt with h6 | h6
      · exact mul_le_mul_of_nonneg_left (hG j h6.symm) (sub_nonneg.2 ((e1 j).trans (f1 j)))
      · rw [(e2 j h6).trans (f2 j h6), sub_self, zero_mul, zero_mul]
    rw [h4, ← Finset.sum_mul, Finset.sum_sub_distrib, g0', g2', mul_comm] at h5
    have h6 : (2 * (p - 1 : ℕ) : ℤ) ≤ (l₂.sum : ℤ) - l₀.sum := le_of_mul_le_mul_right h5 (by positivity)
    have h7 : 2 * (p - 1) + l₀.sum ≤ l₂.sum := by
      have h8 : ((2 * (p - 1) + l₀.sum : ℕ) : ℤ) ≤ l₂.sum := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h8
    omega

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
