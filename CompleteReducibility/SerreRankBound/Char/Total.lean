/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Height
import CompleteReducibility.SerreRankBound.Char.Operators

/-!
# Homomorphisms from `SL₂` to a Levi subgroup: relations between the values of roots

Let `ψ : SL₂ → L_c ≤ H` map the diagonal torus into the maximal torus `T` by the cocharacter `γ`, and let `ψ(x(1))` be contained in the parabolic subgroups `P_θ` for the fundamental
coweights `θ`. We write the action of `SL₂` on the whole Lie algebra of `H` in a basis of weight vectors of `T` and apply the relations of `Char.Operators`.

* `exists_total`: the matrix form of the action. A nonzero entry of `g` with `ψ(g) ∈ P_θ` does not decrease the value at `θ`, and all entries preserve the levels of `c`.
* `upper_mem_parSubgroup_of_even`: `ψ(x(1))` is a product of root elements for roots `α` of `L_c` for which `⟨α, γ⟩` is positive and even.
* `dvd_sum_level`: if `⟨α_g, γ⟩ > 2 q`, `q = pⁱ`, for a simple root `α_g` of `L_c`, then `p q` divides the sum of the values at `γ` of the roots in a level of `c` with a given
  coefficient of `α_g`, provided that `q` divides all these values.
* `exists_root_below`, `exists_two_roots_below`: the next weight in a level.
* `no_level_seven`: a level cannot have the values `±10 q, ±4 q, ±2 q, 0`, each once, if `p = 5`.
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
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- A basis of weight vectors of the Lie algebra. -/
theorem exists_weightBasis (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) :
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → CharLattice k I) (b : Module.Basis ι k (PointDerivation k A)), (∀ x, b x ∈ pdWeightSpace I hT.isTorus (χ x)) ∧
      (∀ x, χ x ≠ 0 → χ x ∈ rootSet I hT.isTorus) ∧ (∀ x y, χ x ≠ 0 → χ x = χ y → x = y) ∧ ∀ β ∈ rootSet I hT.isTorus, ∃ x, χ x = β := by
  have hint : DirectSum.IsInternal (pdWeightSpace I hT.isTorus) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_pdWeightSpace I hT.isTorus) (iSup_pdWeightSpace I hT.isTorus)
  let b := hint.collectedBasis fun α => Module.finBasis k (pdWeightSpace I hT.isTorus α)
  have := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ x, b x ∈ pdWeightSpace I hT.isTorus x.1 := fun x => hint.collectedBasis_mem _ x
  have hroot : ∀ x : (Σ α, Fin (Module.finrank k (pdWeightSpace I hT.isTorus α))), x.1 ≠ 0 → x.1 ∈ rootSet I hT.isTorus := fun x hx =>
    ⟨hx, fun h0 => b.ne_zero x (by have := hb x; rwa [h0, Submodule.mem_bot] at this)⟩
  refine ⟨_, this, fun x => x.1, b, hb, hroot, fun x y hx hxy => ?_, fun β hβ => ?_⟩
  · obtain ⟨α, m⟩ := x
    obtain ⟨α', m'⟩ := y
    obtain rfl : α = α' := hxy
    have h1 := finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α (hroot ⟨α, m⟩ hx)
    have : m = m' := Fin.ext (by have := m.2; have := m'.2; omega)
    rw [this]
  · have h1 := finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT β hβ
    exact ⟨⟨β, ⟨0, by omega⟩⟩, rfl⟩

/-- **The action of `SL₂` on the Lie algebra in a basis of weight vectors.** -/
theorem exists_total (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) :
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → CharLattice k I) (σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (E : ℕ),
      Diag σ (fun x => cocharLatticeOf I γ hγI (χ x)) ∧ PolyLE E (fun t => σ (upper t)) ∧ PolyLE E (fun t => σ (lower t)) ∧
      (∀ x, χ x ≠ 0 → χ x ∈ rootSet I hT.isTorus) ∧ (∀ x y, χ x ≠ 0 → χ x = χ y → x = y) ∧ (∀ β ∈ rootSet I hT.isTorus, ∃ x, χ x = β) ∧
      (∀ g x y, σ g (Pi.single x 1) y ≠ 0 → cocharLatticeOf I c hc (χ y) = cocharLatticeOf I c hc (χ x)) ∧
      ∀ (g) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), ptHom ψ g ∈ parSubgroup k k θ →
        ∀ x y, σ g (Pi.single x 1) y ≠ 0 → cocharLatticeOf I θ hθ (χ x) ≤ cocharLatticeOf I θ hθ (χ y) := by
  obtain ⟨ι, hι, χ, b, hb, h1, h2, h3⟩ := exists_weightBasis hred hT
  let e := b.equivFun
  let σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k) :=
    { toFun := fun g => e.toLinearMap ∘ₗ mat (adAct ψ) g ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun z => by rw [map_one]; exact e.apply_symm_apply z
      map_mul' := fun g h => LinearMap.ext fun z => by
        rw [map_mul]
        exact congrArg (fun v => e (mat (adAct ψ) g v)) (e.symm_apply_apply _).symm }
  have hσ : ∀ g z, σ g z = e (mat (adAct ψ) g (e.symm z)) := fun _ _ => rfl
  have hrat : IsRational (adAct ψ) := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨ψ F, fun g => hF _⟩
  obtain ⟨E, hx, hy⟩ := exists_polyLE_mat hrat
  have hsingle : ∀ x, e.symm (Pi.single x 1) = b x := fun x => by
    rw [LinearEquiv.symm_apply_eq]; exact funext fun y => by rw [show e (b x) y = _ from b.equivFun_self x y, Pi.single_apply]; simp only [eq_comm]
  have hproj : ∀ g x y, σ g (Pi.single x 1) y ≠ 0 → torusWeightProj I hT.isTorus (χ y) (Ad (ptHom ψ g) (b x)) ≠ 0 := fun g x y hne h0 => by
    have h5 : Ad (ptHom ψ g) (b x) = ∑ z, σ g (Pi.single x 1) z • b z := by
      have h6 := b.sum_equivFun (Ad (ptHom ψ g) (b x))
      rw [← h6, hσ, hsingle]; rfl
    rw [h5, map_sum] at h0
    have h7 : ∑ z, (if χ z = χ y then σ g (Pi.single x 1) z else 0) • b z = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul]
      split_ifs with h8
      · rw [(mem_pdWeightSpace_iff I hT.isTorus _ _).1 (h8 ▸ hb z)]
      · rw [torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => h8 h.symm) (hb z), smul_zero, zero_smul]
    have h8 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h7 y
    rw [ite_eq_left rfl] at h8
    exact hne h8
  refine ⟨ι, hι, χ, σ, E, fun t z x => ?_, fun f v => ?_, fun f v => ?_, h1, h2, h3, fun g x y hne => ?_, fun g θ hθ hg x y hne => le_of_proj_ne_zero (hT := hT) hθ hg (hb x) (hproj g x y hne)⟩
  · have h5 : e.symm z = ∑ x, z x • b x := b.equivFun_symm_apply z
    have h6 : mat (adAct ψ) (tor t) (e.symm z) = ∑ x, (((t ^ cocharLatticeOf I γ hγI (χ x) : kˣ) : k) * z x) • b x := by
      change Ad (ptHom ψ (tor t)) _ = _
      rw [h5, hγ, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hγI t (hb x), smul_smul, Units.val_zpow_eq_zpow_val, mul_comm]
    rw [hσ, h6, ← b.equivFun_symm_apply fun x => ((t ^ cocharLatticeOf I γ hγI (χ x) : kˣ) : k) * z x]
    exact congrFun (e.apply_symm_apply _) x
  · exact hx (f ∘ₗ e.toLinearMap) (e.symm v)
  · exact hy (f ∘ₗ e.toLinearMap) (e.symm v)
  · by_contra hC
    obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hC
    have h5 : Ad (ptHom ψ g) (Ad (cocharEval (k := k) c t) (b x)) = Ad (cocharEval (k := k) c t) (Ad (ptHom ψ g) (b x)) := by
      have h6 := (mem_leviSubgroup_iff_commute c _).1 (hψ ⟨SLHopf.pt g, rfl⟩) t
      have hA : ∀ x y : WithConv (A →ₐ[k] k), ∀ w, Ad (x * y) w = Ad x (Ad y w) := fun x y w => LinearMap.congr_fun (map_mul (AdRep k A) x y) w
      rw [← hA, ← hA]
      exact congrArg (fun u => Ad u (b x)) (show ptHom ψ g * cocharEval (k := k) c t = cocharEval (k := k) c t * ptHom ψ g from h6.symm.eq)
    have h6 := congrArg (torusWeightProj I hT.isTorus (χ y)) h5
    rw [Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hc t (hb x), map_smul, map_smul, proj_Ad I hT hc,
      Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hc t (torusWeightProj_mem_pdWeightSpace I hT.isTorus _ _)] at h6
    exact ht (smul_left_injective k (hproj g x y hne) h6.symm)

section Relations
variable {p : ℕ} [Fact p.Prime] [CharP k p] {r : ℕ} {b : (reductiveRootDatum I hred hT).Base} {a : Fin r → rootSet I hT.isTorus} {D : Dat}
  {c γ : Cocharacter k (Spec[k] A)} {hc : CocharFactorsThrough I c} {hγI : CocharFactorsThrough I γ} {ψ : A →ₐc[k] SLHopf k (Fin 2)}

/-- **Parity.** The image of `ψ` commutes with `ψ(-1) = γ(-1)` and with the values of `c`. Hence `ψ(x(1))` is a product of root elements for roots `α` with `⟨α, c⟩ = 0` such that `⟨α, γ⟩`
is positive and even, and it is contained in `P_η` if `η ≥ 0` on these roots. -/
theorem upper_mem_parSubgroup_of_even (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (hodd : Odd p) (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {η : Cocharacter k (Spec[k] A)} (hη : CocharFactorsThrough I η)
    (h : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc β = 0 → 0 < cocharLatticeOf I γ hγI β → Even (cocharLatticeOf I γ hγI β) → 0 ≤ cocharLatticeOf I η hη β) :
    ptHom ψ (upper 1) ∈ parSubgroup k k η := by
  set u := ptHom ψ (upper 1) with hu
  have huni : u ∈ uniSubgroup k k γ := upper_mem_uniSubgroup (c := c) (N := 0) hγ (fun x => hψ ⟨x, rfl⟩) (fun t => by rw [pow_zero, cocharEval_one, one_mul]) 1
  let S := {β : rootSet I hT.isTorus // 0 < cocharLatticeOf I γ hγI β.1}
  have : Fintype S := Fintype.ofFinite S
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hpos : IsPosRootFamily hT γ hγI (fun s => (e s).1.1) := fun s => ⟨(e s).1.2, (e s).2⟩
  obtain ⟨z, hz, huniq⟩ := existsUnique_prodPt_eq I hred hT γ hγI (fun s => (e s).1.1) hpos (Subtype.val_injective.comp (Subtype.val_injective.comp e.injective))
    (fun β hβ hpos => ⟨e.symm ⟨⟨β, hβ⟩, hpos⟩, by simp⟩) u ((killsIdeal_unipotent_iff k u).2 huni)
  -- a torus element which commutes with `u`
  have key : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), t * u = u * t → ∀ s, torusPtChar I t ht (Multiplicative.ofAdd (e s).1.1) * z s = z s := fun t ht hcomm s => by
    refine congrFun (huniq (fun s => torusPtChar I t ht (Multiplicative.ofAdd (e s).1.1) * z s) ?_) s
    have h1 : t * u * t⁻¹ = u := by rw [hcomm, mul_inv_cancel_right]
    refine Eq.trans ?_ h1
    conv_rhs => rw [← hz]
    change _ = MulAut.conj t _
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun s => ?_))
    exact (torusPt_mul_rootPt_mul_inv I hred hT (e s).1.2 t ht (z s)).symm
  rw [← hz]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  change rootPt I hred hT (e s).1.2 (z s) ∈ _
  by_cases hzs : z s = 0
  · rw [hzs, rootPt_zero]; exact Subgroup.one_mem _
  have hC : cocharLatticeOf I c hc (e s).1.1 = 0 := by
    by_contra hC
    obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hC
    have h1 := key (cocharEval (k := k) c t) (cocharEval_kills I c hc t) ((mem_leviSubgroup_iff_commute c _).1 (hψ ⟨_, rfl⟩) t) s
    rw [torusPtChar_cocharEval I c hc] at h1
    exact ht ((mul_right_cancel₀ hzs (h1.trans (one_mul _).symm)).trans (zpow_zero _).symm)
  have hev : Even (cocharLatticeOf I γ hγI (e s).1.1) := by
    have h1 := key (cocharEval (k := k) γ (-1)) (cocharEval_kills I γ hγI (-1)) (by
      rw [← hγ, hu, ← map_mul, ← map_mul]
      congr 1
      apply ext_fin <;> simp only [mul_fin] <;> simp [tor, upper]) s
    rw [torusPtChar_cocharEval I γ hγI] at h1
    have h3 := mul_right_cancel₀ hzs (h1.trans (one_mul _).symm)
    by_contra h4
    rw [Int.not_even_iff_odd] at h4
    rw [Units.val_neg, Units.val_one, h4.neg_one_zpow] at h3
    have h5 : ((2 : ℕ) : k) = 0 := by push_cast; linear_combination -h3
    have h6 := (CharP.cast_eq_zero_iff k p 2).1 h5
    have h7 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h6
    rw [h7] at hodd; exact absurd hodd (by decide)
  rcases (h _ (e s).1.2 hC (e s).2 hev).eq_or_lt with h2 | h2
  · exact leviSubgroup_le_parSubgroup η k (rootPt_mem_leviSubgroup_of_eq_zero I hred hT _ hη h2.symm _)
  · exact rootPt_mem_parSubgroup_of_pos I hred hT _ hη h2 _

/-- **The next weight in a level.** The next root is not larger with respect to a cocharacter `η` which is nonnegative on the roots `α` of `L_c` with `⟨α, γ⟩` positive and even. -/
theorem exists_root_below (hred : IsReductive k (Spec[k] A)) (hodd : Odd p) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {i m s : ℕ} (hs : s < p ^ i)
    (hm : ¬ p ∣ m) {β : rootSet I hT.isTorus} (hβ : cocharLatticeOf I γ hγI β.1 = (m * p ^ i + s : ℕ)) (hne : cocharLatticeOf I γ hγI β.1 ≠ 2 * (p ^ i : ℕ))
    (h : ∀ β' : rootSet I hT.isTorus, cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 → ∀ n : ℕ, 0 < n → n ≤ p ^ i →
      cocharLatticeOf I γ hγI β'.1 ≠ cocharLatticeOf I γ hγI β.1 + 2 * n) :
    ∃ β' : rootSet I hT.isTorus, cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 ∧ cocharLatticeOf I γ hγI β.1 = cocharLatticeOf I γ hγI β'.1 + 2 * (p ^ i : ℕ) ∧
      ∀ (η : Cocharacter k (Spec[k] A)) (hη : CocharFactorsThrough I η), (∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc β = 0 → 0 < cocharLatticeOf I γ hγI β →
        Even (cocharLatticeOf I γ hγI β) → 0 ≤ cocharLatticeOf I η hη β) → cocharLatticeOf I η hη β'.1 ≤ cocharLatticeOf I η hη β.1 := by
  obtain ⟨ι, _, χ, σ, E, hd, hx, hy, h1, h2, h3, h4, h10⟩ := exists_total hred hT hc hγI hγ hψ
  obtain ⟨x, hx1⟩ := h3 β.1 β.2
  obtain ⟨y, h5, h6⟩ := exists_below (p := p) (x := x) hd hx hy hs hm (by rw [hx1, hβ]) fun z n hn hn' h7 h8 => by
    have h9 : χ z ≠ 0 := fun h0 => by rw [h0, map_zero, hx1, hβ] at h8; omega
    exact h ⟨χ z, h1 z h9⟩ ((h4 _ _ _ h7).trans (by rw [hx1])) n hn hn' (by rw [← hx1]; exact h8)
  have h9 : χ y ≠ 0 := fun h0 => by rw [h0, map_zero, hx1, zero_add] at h5; exact hne h5
  exact ⟨⟨χ y, h1 y h9⟩, by rw [← hx1]; exact (h4 _ _ _ h6).symm, by rw [← hx1]; exact h5, fun η hη h11 => by
    rw [← hx1]; exact h10 _ η hη (upper_mem_parSubgroup_of_even hred hT hodd hc hγI hγ hψ hη h11) _ _ h6⟩

/-- **The next weight in a level, multiplicity two.** -/
theorem exists_two_roots_below (hred : IsReductive k (Spec[k] A)) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {i m s : ℕ} (hs : s < p ^ i)
    (hm : ¬ p ∣ m) {β β₁ : rootSet I hT.isTorus} (hββ : β ≠ β₁) (hβc : cocharLatticeOf I c hc β₁.1 = cocharLatticeOf I c hc β.1)
    (hβ : cocharLatticeOf I γ hγI β.1 = (m * p ^ i + s : ℕ)) (hβ₁ : cocharLatticeOf I γ hγI β₁.1 = (m * p ^ i + s : ℕ)) (hne : cocharLatticeOf I γ hγI β.1 ≠ 2 * (p ^ i : ℕ))
    (h : ∀ β' : rootSet I hT.isTorus, cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 → ∀ n : ℕ, 0 < n → n ≤ p ^ i →
      cocharLatticeOf I γ hγI β'.1 ≠ cocharLatticeOf I γ hγI β.1 + 2 * n) :
    ∃ β' β₁' : rootSet I hT.isTorus, β' ≠ β₁' ∧ cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 ∧ cocharLatticeOf I c hc β₁'.1 = cocharLatticeOf I c hc β.1 ∧
      cocharLatticeOf I γ hγI β.1 = cocharLatticeOf I γ hγI β'.1 + 2 * (p ^ i : ℕ) ∧ cocharLatticeOf I γ hγI β.1 = cocharLatticeOf I γ hγI β₁'.1 + 2 * (p ^ i : ℕ) := by
  obtain ⟨ι, _, χ, σ, E, hd, hx, hy, h1, h2, h3, h4, -⟩ := exists_total hred hT hc hγI hγ hψ
  obtain ⟨x, hx1⟩ := h3 β.1 β.2
  obtain ⟨x₁, hx2⟩ := h3 β₁.1 β₁.2
  have key : ∀ z x', cocharLatticeOf I γ hγI (χ x') = (m * p ^ i + s : ℕ) → cocharLatticeOf I c hc (χ x') = cocharLatticeOf I c hc β.1 → ∀ n : ℕ, 0 < n → n ≤ p ^ i → ent σ z x' ≠ 0 →
      cocharLatticeOf I γ hγI (χ z) ≠ cocharLatticeOf I γ hγI (χ x') + 2 * n := fun z x' hw hC n hn hn' h7 h8 => by
    have h9 : χ z ≠ 0 := fun h0 => by rw [h0, map_zero, hw] at h8; omega
    exact h ⟨χ z, h1 z h9⟩ ((h4 _ _ _ h7).trans hC) n hn hn' (by rw [hβ, ← hw]; exact h8)
  have hw1 : cocharLatticeOf I γ hγI (χ x) = (m * p ^ i + s : ℕ) := by rw [hx1, hβ]
  have hw2 : cocharLatticeOf I γ hγI (χ x₁) = (m * p ^ i + s : ℕ) := by rw [hx2, hβ₁]
  obtain ⟨y, y₁, h5, h6, h7, h8, h9⟩ := exists_two_below (p := p) (x := x) (x' := x₁) hd hx hy hs hm (fun h => hββ (Subtype.ext (by rw [← hx1, ← hx2, h]))) hw1 hw2
    (fun z => key z x hw1 (by rw [hx1])) (fun z => key z x₁ hw2 (by rw [hx2, hβc]))
  have hz : ∀ z, cocharLatticeOf I γ hγI (χ x) = cocharLatticeOf I γ hγI (χ z) + 2 * (p ^ i : ℕ) → χ z ≠ 0 := fun z hz h0 => by
    rw [h0, map_zero, hx1, zero_add] at hz; exact hne hz
  have hC : ∀ z, ent σ x z ≠ 0 ∨ ent σ x₁ z ≠ 0 → cocharLatticeOf I c hc (χ z) = cocharLatticeOf I c hc β.1 := fun z hz => by
    rcases hz with hz | hz
    · rw [← hx1]; exact (h4 _ _ _ hz).symm
    · rw [← hβc, ← hx2]; exact (h4 _ _ _ hz).symm
  exact ⟨⟨χ y, h1 y (hz y h6)⟩, ⟨χ y₁, h1 y₁ (hz y₁ h7)⟩, fun h => h5 (h2 _ _ (hz y h6) (congrArg Subtype.val h)), hC y h8, hC y₁ h9, by rw [← hx1]; exact h6, by rw [← hx1]; exact h7⟩

/-- **The trace on a part of a level.** -/
theorem dvd_sum_level (hodd : Odd p) (h : IsLabelled b a D) (hD : D.Valid r) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) (hCa : ∀ j, 0 ≤ cocharLatticeOf I c hc (a j).1)
    (hΓa : ∀ j, cocharLatticeOf I c hc (a j).1 = 0 → 0 ≤ cocharLatticeOf I γ hγI (a j).1)
    (hpar : ∀ (j : Fin r) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), cocharLatticeOf I θ hθ = cw hred hT a D j → ptHom ψ (upper 1) ∈ parSubgroup k k θ)
    {i : ℕ} {g : Fin r} (hg : cocharLatticeOf I c hc (a g).1 = 0) (hg' : 2 * ((p ^ i : ℕ) : ℤ) < cocharLatticeOf I γ hγI (a g).1) {n : ℤ} (hn : n ≠ 0) (m : ℤ)
    {f : rootSet I hT.isTorus → ℤ} (hf : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → mc hred hT a D β g = m → cocharLatticeOf I γ hγI β.1 = f β * (p ^ i : ℕ)) :
    (p : ℤ) ∣ ∑ β : rootSet I hT.isTorus with cocharLatticeOf I c hc β.1 = n ∧ mc hred hT a D β g = m, f β := by
  obtain ⟨ι, _, χ, σ, E, hd, hx, hy, h1, h2, h3, h4, h5⟩ := exists_total hred hT hc hγI hγ hψ
  have hne : ∀ x, cocharLatticeOf I c hc (χ x) = n → χ x ≠ 0 := fun x hx h0 => hn (by rw [← hx, h0, map_zero])
  choose e he using fun β : rootSet I hT.isTorus => h3 β.1 β.2
  have heinj : Function.Injective e := fun β β' h => Subtype.ext (by rw [← he, ← he, h])
  -- a step does not change the coefficient of `α_g`
  have hup : ∀ (β β' : rootSet I hT.isTorus) (N : ℕ), N ≤ p ^ i → ent σ (e β') (e β) ≠ 0 → cocharLatticeOf I γ hγI β'.1 = cocharLatticeOf I γ hγI β.1 + 2 * N →
      cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 ∧ mc hred hT a D β g = mc hred hT a D β' g := fun β β' N hN h6 h7 => by
    have h8 : Up hred hT a D (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) N β β' := by
      refine ⟨by have := h4 _ _ _ h6; rwa [he, he] at this, h7, fun j => ?_⟩
      obtain ⟨θ, hθ, hθj⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a D j)
      have := h5 _ θ hθ (hpar j θ hθ hθj) _ _ h6
      rwa [he, he, hθj] at this
    refine ⟨h8.1, (h8.coeffs h hD hCa hΓa).2.2.1 g hg (lt_of_le_of_lt ?_ hg')⟩
    exact_mod_cast Nat.mul_le_mul_left 2 hN
  let S : Finset (rootSet I hT.isTorus) := Finset.univ.filter fun β => cocharLatticeOf I c hc β.1 = n ∧ mc hred hT a D β g = m
  have hSm : ∀ β, β ∈ S ↔ cocharLatticeOf I c hc β.1 = n ∧ mc hred hT a D β g = m := fun β => by simp [S]
  let f' : ι → ℤ := Function.extend e f 0
  have hf' : ∀ β, f' (e β) = f β := fun β => heinj.extend_apply _ _ _
  -- neighbours of the elements of `S`
  have hR : ∀ β ∈ S, ∀ y, ∀ N : ℕ, N ≤ p ^ i → ent σ y (e β) ≠ 0 → cocharLatticeOf I γ hγI (χ y) = cocharLatticeOf I γ hγI (χ (e β)) + 2 * N → ∃ β' ∈ S, e β' = y :=
    fun β hβ y N hN h6 h7 => by
      have h8 : cocharLatticeOf I c hc (χ y) = n := by rw [h4 _ _ _ h6, he]; exact ((hSm β).1 hβ).1
      let β' : rootSet I hT.isTorus := ⟨χ y, h1 y (hne y h8)⟩
      have h9 : e β' = y := (h2 y (e β') (hne y h8) (he β').symm).symm
      refine ⟨β', (hSm β').2 ⟨h8, ?_⟩, h9⟩
      rw [← (hup β β' N hN (by rwa [h9]) (by rw [he] at h7; exact h7)).2]; exact ((hSm β).1 hβ).2
  have hL : ∀ β ∈ S, ∀ y, ∀ N : ℕ, N ≤ p ^ i → ent σ (e β) y ≠ 0 → cocharLatticeOf I γ hγI (χ (e β)) = cocharLatticeOf I γ hγI (χ y) + 2 * N → ∃ β' ∈ S, e β' = y :=
    fun β hβ y N hN h6 h7 => by
      have h8 : cocharLatticeOf I c hc (χ y) = n := by rw [← h4 _ _ _ h6, he]; exact ((hSm β).1 hβ).1
      let β' : rootSet I hT.isTorus := ⟨χ y, h1 y (hne y h8)⟩
      have h9 : e β' = y := (h2 y (e β') (hne y h8) (he β').symm).symm
      refine ⟨β', (hSm β').2 ⟨h8, ?_⟩, h9⟩
      rw [(hup β' β N hN (by rwa [h9]) (by rw [he] at h7; exact h7)).2]; exact ((hSm β).1 hβ).2
  have hsmall : ∀ β ∈ S, ∀ β' ∈ S, ∀ N : ℕ, 0 < N → N < p ^ i → cocharLatticeOf I γ hγI (χ (e β)) ≠ cocharLatticeOf I γ hγI (χ (e β')) + 2 * N := fun β hβ β' hβ' N h6 h7 h8 => by
    rw [he, he, hf β ((hSm β).1 hβ).1 ((hSm β).1 hβ).2, hf β' ((hSm β').1 hβ').1 ((hSm β').1 hβ').2] at h8
    have h9 : ((p ^ i : ℕ) : ℤ) ∣ 2 * N := ⟨f β - f β', by linear_combination -h8⟩
    have h10 : p ^ i ∣ 2 * N := by exact_mod_cast h9
    have h11 := (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_left i (Nat.coprime_two_right.2 hodd))).1 h10
    exact absurd (Nat.le_of_dvd h6 h11) (by omega)
  have key := trace_dvd (p := p) (i := i) (S := S.image e) (a := f') hd hx hy (fun x hx => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
      rw [hf', he]; exact hf β ((hSm β).1 hβ).1 ((hSm β).1 hβ).2) (fun x hx y h6 h7 => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨β', hβ', rfl⟩ := hR β hβ y _ le_rfl h6 h7
      exact Finset.mem_image_of_mem _ hβ') (fun x hx y h6 h7 => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨β', hβ', rfl⟩ := hL β hβ y _ le_rfl h6 h7
      exact Finset.mem_image_of_mem _ hβ') (fun x hx y N h6 h7 h8 h9 => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨β', hβ', rfl⟩ := hR β hβ y N h7.le h8 h9
      exact hsmall β' hβ' β hβ N h6 h7 h9) (fun x hx y N h6 h7 h8 h9 => by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨β', hβ', rfl⟩ := hL β hβ y N h7.le h8 h9
      exact hsmall β hβ β' hβ' N h6 h7 h9)
  rw [Finset.sum_image fun β _ β' _ h => heinj h] at key
  rwa [Finset.sum_congr rfl fun β _ => hf' β] at key

/-- **A level with seven roots in characteristic `5`.** -/
theorem no_level_seven [CharP k 5] (hred : IsReductive k (Spec[k] A)) (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {i : ℕ} {n : ℤ} (hn : n ≠ 0)
    (hval : ∀ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → cocharLatticeOf I γ hγI β.1 = 10 * (5 ^ i : ℕ) ∨ cocharLatticeOf I γ hγI β.1 = 4 * (5 ^ i : ℕ) ∨
      cocharLatticeOf I γ hγI β.1 = 2 * (5 ^ i : ℕ) ∨ cocharLatticeOf I γ hγI β.1 = 0 ∨ cocharLatticeOf I γ hγI β.1 = -(2 * (5 ^ i : ℕ)) ∨
      cocharLatticeOf I γ hγI β.1 = -(4 * (5 ^ i : ℕ)) ∨ cocharLatticeOf I γ hγI β.1 = -(10 * (5 ^ i : ℕ)))
    (hinj : ∀ β β' : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n → cocharLatticeOf I c hc β'.1 = n → cocharLatticeOf I γ hγI β.1 = cocharLatticeOf I γ hγI β'.1 → β = β')
    {βa βb βc βd : rootSet I hT.isTorus} (hCa : cocharLatticeOf I c hc βa.1 = n) (hCb : cocharLatticeOf I c hc βb.1 = n) (hCc : cocharLatticeOf I c hc βc.1 = n)
    (hCd : cocharLatticeOf I c hc βd.1 = n) (ha : cocharLatticeOf I γ hγI βa.1 = 10 * (5 ^ i : ℕ)) (hb : cocharLatticeOf I γ hγI βb.1 = 4 * (5 ^ i : ℕ))
    (hc' : cocharLatticeOf I γ hγI βc.1 = 2 * (5 ^ i : ℕ)) (hd' : cocharLatticeOf I γ hγI βd.1 = 0) : False := by
  obtain ⟨ι, _, χ, σ, E, hd, hx, hy, h1, h2, h3, h4, -⟩ := exists_total hred hT hc hγI hγ hψ
  have hne : ∀ x, cocharLatticeOf I c hc (χ x) = n → χ x ≠ 0 := fun x hx h0 => hn (by rw [← hx, h0, map_zero])
  obtain ⟨xa, hxa⟩ := h3 βa.1 βa.2
  obtain ⟨xb, hxb⟩ := h3 βb.1 βb.2
  obtain ⟨xc, hxc⟩ := h3 βc.1 βc.2
  obtain ⟨xd, hxd⟩ := h3 βd.1 βd.2
  have huniq : ∀ (β : rootSet I hT.isTorus) (x : ι), cocharLatticeOf I c hc β.1 = n → χ x = β.1 → ∀ y ∈ {y | cocharLatticeOf I c hc (χ y) = n},
      cocharLatticeOf I γ hγI (χ y) = cocharLatticeOf I γ hγI (χ x) → y = x := fun β x hβ hx y hy hyx => by
    have h5 := hinj ⟨χ y, h1 y (hne y hy)⟩ β hy hβ (by rw [← hx]; exact hyx)
    exact h2 y x (hne y hy) ((congrArg Subtype.val h5).trans hx.symm)
  exact no_seven (i := i) (S := {y | cocharLatticeOf I c hc (χ y) = n}) (xa := xa) (xb := xb) (xc := xc) (xd := xd) hd hx hy (fun x hx y hxy => by
      rw [Set.mem_ofPred_eq] at hx ⊢
      rcases hxy with h | h | h | h
      · exact (h4 _ _ _ h).trans hx
      · exact (h4 _ _ _ h).symm.trans hx
      · exact (h4 _ _ _ h).trans hx
      · exact (h4 _ _ _ h).symm.trans hx) (fun y hy => hval ⟨χ y, h1 y (hne y hy)⟩ hy) (by rw [Set.mem_ofPred_eq, hxa, hCa]) (by rw [Set.mem_ofPred_eq, hxb, hCb])
    (by rw [Set.mem_ofPred_eq, hxc, hCc]) (by rw [hxa, ha]) (by rw [hxb, hb]) (by rw [hxc, hc']) (by rw [hxd, hd']) (huniq βc xc hCc hxc) (huniq βd xd hCd hxd) (huniq βa xa hCa hxa)

end Relations

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
