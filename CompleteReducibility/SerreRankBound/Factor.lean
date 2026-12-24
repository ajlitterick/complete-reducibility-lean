/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Support.Labels
import CompleteReducibility.SerreRankBound.Support.Levels

/-!
# Homomorphisms from `SL₂` which are not completely reducible: the weights of a level

Let `H` be connected reductive in odd characteristic `p`, and let `φ : SL₂ → H` be a homomorphism whose image is not `H`-completely reducible.

* `exists_link_of_not_levelSplits`: a level with nonzero first cohomology has a composition factor `E^[i]`, `E = L(p - 2) ⊗ L(1)^[1]`, for a given cocharacter `c`.
* `exists_root_of_link`: the `2 (p - 1)` weights `±2 (j + 1) p^i`, `j < p - 1`, of this composition factor are values of roots of this level.
* `sum_level_eq_zero`: the sum of the weights of a level is zero, since `SL₂` has no characters.
* `exists_generic_level`: **a composition factor of a level of a maximal parabolic subgroup.** Let `α_1, …, α_r` be the simple roots, for a suitable maximal torus and base. Then there
  are `j` and `m > 0` and a cocharacter `γ` such that the roots with `α_j`-coefficient `m` have the following two properties: the sum of their values at `γ` is zero, and the numbers
  `±2 (l + 1) p^i`, `l < p - 1`, are among these values, for some `i`. The cocharacter is the restriction to the diagonal torus of a homomorphism `ψ : SL₂ → L` which is
  `L`-irreducible for a Levi subgroup `L` contained in the Levi subgroup of this maximal parabolic subgroup; `ψ` and `L` are part of the result.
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

/-- The weights of `(L(p - 2) ⊗ L(1)^[1])^[i]`. -/
def wtE (p i : ℕ) : Fin (p - 1) ⊕ Fin (p - 1) → ℤ
  | .inl j => 2 * ((j : ℤ) + 1) * p ^ i
  | .inr j => -(2 * ((j : ℤ) + 1) * p ^ i)

theorem prod_zpow_eq {G ι : Type*} [CommGroup G] (s : G) (S : Finset ι) (f : ι → ℤ) : ∏ i ∈ S, s ^ f i = s ^ ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add]

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- `P_c = P_d` implies `R_u(P_c) = R_u(P_d)`. -/
theorem uniSubgroup_eq_of_parSubgroup_eq (hred : IsReductive k (Spec[k] A)) {c d : Cocharacter k (Spec[k] A)}
    (h : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A d) : uniSubgroup k k c = uniSubgroup k k d := by
  have h1 : dynamicUnipotentIdeal k A c = dynamicUnipotentIdeal k A d := by
    rw [← unipotentRadicalIdealOf_dynamicParabolicIdeal hred c, ← unipotentRadicalIdealOf_dynamicParabolicIdeal hred d]
    congr 1
  ext x
  rw [← killsIdeal_unipotent_iff, ← killsIdeal_unipotent_iff, h1]

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {c : Cocharacter k (Spec[k] A)} {hc : CocharFactorsThrough I c} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **A level with nonzero first cohomology**, for a given cocharacter. -/
theorem exists_link_of_not_levelSplits (h2 : Odd p) {ψ : A →ₐc[k] SLHopf k (Fin 2)} {n : ℤ} (h : ¬ LevelSplits I hred hT c hc ψ n) :
    ∃ i, HasLink p i (mat (adAct ψ)) (lev c n) := by
  have := finite_rootSet_subtype I hT
  unfold LevelSplits at h
  push Not at h
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := h
  let W : Submodule k (Lev I hT c hc n ⊕ Unit → k) := LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Lev I hT c hc n ⊕ Unit => k) (Sum.inr ()))
  have hW : ∀ v, v ∈ W ↔ v (Sum.inr ()) = 0 := fun v => Iff.rfl
  rcases exists_fixed_or_section h2 hS1 (W := W) (fun g v hv => by rw [hW, hS2]; exact hv) (fun g v => by rw [hW, Pi.sub_apply, hS2, sub_self]) (Pi.single (Sum.inr ()) 1)
    with ⟨v, h1, h3⟩ | ⟨i, h3⟩
  · rw [hW, Pi.sub_apply, Pi.single_eq_same, sub_eq_zero] at h1
    obtain ⟨g, hg⟩ := hS4 v h1
    exact absurd (h3 g) hg
  · let e : (Lev I hT c hc n ⊕ Unit → k) →ₗ[k] PointDerivation k A := levVec I hred hT c hc n ∘ₗ LinearMap.funLeft k k Sum.inl
    have he : ∀ v, e v = ∑ β, v (Sum.inl β) • rootDer I hred hT β.1.2 := fun v => rfl
    have hWe : ∀ v ∈ W, v = Sum.elim (fun β => v (Sum.inl β)) 0 := fun v hv => funext fun s => by
      rcases s with β | ⟨⟩
      · rfl
      · exact hv
    refine ⟨i, h3.map e (fun v hv h => ?_) (fun v _ => ?_) fun g v hv => ?_⟩
    · have h4 := levVec_injective (hred := hred) n (h.trans (map_zero _).symm)
      rw [hWe v hv]
      funext s
      rcases s with β | ⟨⟩
      · exact congrFun h4 β
      · rfl
    · rw [he]
      refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ fun t => ?_
      rw [Ad_of_mem_pdWeightSpace I hT.isTorus _ (cocharEval_kills I c hc t) (rootDer_mem_pdWeightSpace I hred hT β.1.2), torusPtChar_cocharEval I c hc, β.2,
        Units.val_zpow_eq_zpow_val]
    · have h4 := hS3 (SLHopf.pt g) fun β => v (Sum.inl β)
      rw [← hWe v hv] at h4
      rw [mat_apply, mat_apply]; exact h4

/-- **The weights of the composition factor** are values of roots of the level. -/
theorem exists_root_of_link {ψ : A →ₐc[k] SLHopf k (Fin 2)} {n : ℤ} (hn : n ≠ 0) {i : ℕ} (h : HasLink p i (mat (adAct ψ)) (lev c n)) {γ : Cocharacter k (Spec[k] A)}
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hγI : CocharFactorsThrough I γ) (x : Fin (p - 1) ⊕ Fin (p - 1)) :
    ∃ β : rootSet I hT.isTorus, cocharLatticeOf I c hc β.1 = n ∧ cocharLatticeOf I γ hγI β.1 = wtE p i x := by
  obtain ⟨S, S', b, h1, h3, -, -, h4, h5, h6, h7, -⟩ := h
  have hb : b x ∈ lev c n := h3 (h5 ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩))
  have hb0 : b x ≠ 0 := fun h0 => h4.ne_zero x (by rw [Function.comp_apply, h0, map_zero])
  have hw : ∀ t, Ad (cocharEval (k := k) γ t) (b x) = ((t ^ wtE p i x : kˣ) : k) • b x := fun t => by
    rw [← hγ]
    rcases x with j | j
    · have := h6 t j
      rw [mat_apply] at this; exact this
    · have := h7 t j
      rw [mat_apply] at this; exact this
  obtain ⟨β, h8, h9⟩ := exists_root I hT hc hn hb hb0 (fun _ : Unit => γ) (fun _ => hγI) (fun _ => wtE p i x) fun _ => hw
  exact ⟨β, h8, h9 ()⟩

/-- **The sum of the weights of a level is zero.** -/
theorem sum_level_eq_zero (hred : IsReductive k (Spec[k] A)) {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {n : ℤ} (hn : n ≠ 0) {γ : Cocharacter k (Spec[k] A)}
    (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hγI : CocharFactorsThrough I γ) :
    ∑ β : Lev I hT c hc n, cocharLatticeOf I γ hγI β.1.1 = 0 := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨σ, hσ, -⟩ := exists_levelRep (hred := hred) (hT := hT) (hc := hc) ψ hψ hn
  have hdiag : ∀ s : kˣ, σ (SLHopf.pt (tor s)) = (Matrix.diagonal fun β => ((s ^ cocharLatticeOf I γ hγI β.1.1 : kˣ) : k)).mulVecLin := fun s => by
    refine LinearMap.ext fun z => levVec_injective (hred := hred) n ((hσ _ z).trans ?_)
    change Ad (ptHom ψ (tor s)) _ = ∑ β, _ • rootDer I hred hT β.1.2
    rw [hγ, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, Ad_of_mem_pdWeightSpace I hT.isTorus _ (cocharEval_kills I γ hγI s) (rootDer_mem_pdWeightSpace I hred hT β.1.2), torusPtChar_cocharEval I γ hγI, smul_smul,
      Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Units.val_zpow_eq_zpow_val, mul_comm]
  have hdet : ∀ s : kˣ, LinearMap.det (σ (SLHopf.pt (tor s))) = ((s ^ ∑ β : Lev I hT c hc n, cocharLatticeOf I γ hγI β.1.1 : kˣ) : k) := fun s => by
    rw [hdiag, Matrix.det_mulVecLin, Matrix.det_diagonal, ← Units.coe_prod]
    congr 1
    exact prod_zpow_eq s _ _
  have hinv : ∀ s : kˣ, LinearMap.det (σ (SLHopf.pt (tor s))) = LinearMap.det (σ (SLHopf.pt (tor s⁻¹))) := fun s => by
    have hm : ∀ x y : Matrix.SpecialLinearGroup (Fin 2) k, σ (SLHopf.pt (x * y)) = σ (SLHopf.pt x) * σ (SLHopf.pt y) := fun x y => by
      rw [← map_mul]; exact congrArg σ (map_mul (SLHopf.pointsEquiv k k (Fin 2)).symm x y)
    have h1 := congrArg LinearMap.det ((hm _ _).symm.trans ((congrArg (fun x => σ (SLHopf.pt x)) (tor_wy s)).trans (hm _ _)))
    rw [map_mul, map_mul, mul_comm] at h1
    have h3 : LinearMap.det (σ (SLHopf.pt (wy k))) ≠ 0 := by
      have h4 := congrArg LinearMap.det (hm (wy k) (wy k)⁻¹)
      rw [mul_inv_cancel, map_mul] at h4
      have h5 : σ (SLHopf.pt (1 : Matrix.SpecialLinearGroup (Fin 2) k)) = 1 := (congrArg σ (map_one (SLHopf.pointsEquiv k k (Fin 2)).symm)).trans (map_one σ)
      rw [h5, map_one] at h4
      exact left_ne_zero_of_mul (h4 ▸ one_ne_zero)
    exact mul_left_cancel₀ h3 h1
  set N := ∑ β : Lev I hT c hc n, cocharLatticeOf I γ hγI β.1.1
  by_contra h0
  obtain ⟨s, hs⟩ := exists_unit_zpow_ne k (show N ≠ -N by omega)
  refine hs ?_
  have := hinv s
  rwa [hdet, hdet, inv_zpow, ← _root_.zpow_neg] at this

set_option maxHeartbeats 1000000 in
/-- **A composition factor of a level of a maximal parabolic subgroup.** Let `φ : SL₂ → H` be a homomorphism whose image is not completely reducible, with `H` semisimple of type `t`.
Then there are a maximal torus `T`, a base `α_1, …, α_r`, a cocharacter `c` of `T` and an `L_c`-irreducible homomorphism `ψ : SL₂ → L_c` which maps the diagonal torus into `T` by the
cocharacter `γ`, such that, for some `j` and `m > 0`: the roots `β` with `d · (α_j-coefficient) = m` are a union of levels of `c`, the sum of their values `⟨β, γ⟩` is zero, and the
numbers `±2 (l + 1) p^i`, `l < p - 1`, are among these values. -/
theorem exists_generic_level {t : SimpleDynkinType} {D : Dat} (hC : ∀ i j, t.cartanMatrix i j = D.cart t.rank i j) (hD : D.Valid t.rank) {L : List (List ℤ)} {N : ℕ}
    (hL : RootList D t.rank L N) (hss : IsSemisimpleGroup I hred hT) (hty : IsOfDynkinType I hred hT t) (h2 : Odd p) (φ : A →ₐc[k] SLHopf k (Fin 2))
    (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)) (hJ : IsMaxTorusIdeal k A J) (b : (reductiveRootDatum J hred hJ).Base) (a : Fin t.rank → rootSet J hJ.isTorus)
      (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c) (ψ : A →ₐc[k] SLHopf k (Fin 2)) (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough J γ),
      IsLabelled b a D ∧ LIrr c (kPointsPullHom (k := k) ψ).range ∧ (∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) ∧
      ∃ (j : Fin t.rank) (m : ℤ) (i : ℕ), 0 < m ∧
        (∀ β β' : rootSet J hJ.isTorus, cw hred hJ a D j β.1 = m → cocharLatticeOf J c hc β'.1 = cocharLatticeOf J c hc β.1 → cw hred hJ a D j β'.1 = m) ∧
        ∑ β : rootSet J hJ.isTorus with cw hred hJ a D j β.1 = m, cocharLatticeOf J γ hγ β.1 = 0 ∧
        ∀ x : Fin (p - 1) ⊕ Fin (p - 1), ∃ β : rootSet J hJ.isTorus, cw hred hJ a D j β.1 = m ∧ cocharLatticeOf J γ hγ β.1 = wtE p i x := by
  have := SLHopf.isDomain (k := k) (n := 2) (by norm_num)
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  -- a minimal parabolic subgroup, the Levi projection `ψ`, and a maximal torus which contains `c₀` and the diagonal torus of `ψ`
  obtain ⟨c₀, hmin₀⟩ := exists_minimal (kPointsPullHom (k := k) φ).range
  have hφ₀ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k c₀ := fun x => hmin₀.1 ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_limHom c₀ φ hφ₀
  have hψL : ∀ x, kPointsPullHom (k := k) ψ x ∈ leviSubgroup k k c₀ := fun x => by rw [hψ]; exact limitMapPoints_mem_leviSubgroup c₀ _
  obtain ⟨γ, hγ⟩ := exists_cochar ψ
  obtain ⟨J, hJ, hc₀, hγJ⟩ := exists_maxTorus_pair c₀ γ fun s s' => by rw [← hγ]; exact (mem_leviSubgroup_iff_commute c₀ _).1 (hψL _) s
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hssJ := isSemisimpleGroup_of_maxTorus hred hT hJ hss
  obtain ⟨b₀, e₀, he₀⟩ := isOfDynkinType_of_isMaxTorus hJ hty
  obtain ⟨b, ε, he, hya⟩ := exists_dominant b₀ e₀ (cocharLatticeOf J c₀ hc₀)
  let a : Fin t.rank → rootSet J hJ.isTorus := fun i => (ε i).1
  have h : IsLabelled b a D := isLabelled_of_cartanMatrix (he.trans he₀) hC
  -- a generic cocharacter `c` with the same parabolic subgroup
  let y := cocharLatticeOf J c₀ hc₀
  let W := cw hred hJ a D
  have hsign : ∀ β : rootSet J hJ.isTorus, ((∀ j, 0 ≤ W j β.1) ∧ 0 < ∑ j, W j β.1) ∨ ((∀ j, W j β.1 ≤ 0) ∧ ∑ j, W j β.1 < 0) := fun β => by
    simp only [W, cw_eq]; exact hL.sign _ (mem_rootList h hL β)
  let e : Fin t.rank → ℤ := fun j => if 0 < y (a j).1 then 100 ^ (j : ℕ) else 0
  have he : ∀ j, 0 ≤ e j := fun j => by simp only [e]; split_ifs <;> positivity
  let z : CharLattice k J →+ ℤ := ∑ j, e j • W j
  have hz : ∀ x, z x = ∑ j, e j * W j x := fun x => by rw [AddMonoidHom.finsetSum_apply]; rfl
  obtain ⟨c, hc, hzc⟩ := exists_cocharLatticeOf_eq J hJ.isTorus z
  have hiff : ∀ β : rootSet J hJ.isTorus, (0 ≤ y β.1 ↔ 0 ≤ z β.1) := fun β => by
    have h3 := d_mul_apply h hD y β
    rcases hsign β with ⟨h1, h2⟩ | ⟨h1, -⟩
    · refine iff_of_true (nonneg_of_mul_nonneg_right (a := (D.d : ℤ)) (h3 ▸ Finset.sum_nonneg fun j _ => mul_nonneg (h1 j) (hya j)) hd) ?_
      rw [hz]; exact Finset.sum_nonneg fun j _ => mul_nonneg (he j) (h1 j)
    · have h4 : ∀ j ∈ Finset.univ, W j β * y (a j).1 ≤ 0 := fun j _ => mul_nonpos_of_nonpos_of_nonneg (h1 j) (hya j)
      have h5 : ∀ j ∈ Finset.univ, e j * W j β ≤ 0 := fun j _ => mul_nonpos_of_nonneg_of_nonpos (he j) (h1 j)
      constructor
      · intro h6
        have h7 : ∑ j, W j β * y (a j).1 = 0 := le_antisymm (Finset.sum_nonpos h4) (by rw [← h3]; exact mul_nonneg hd.le h6)
        have h8 := (Finset.sum_eq_zero_iff_of_nonpos h4).1 h7
        rw [hz]
        refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_).symm
        simp only [e]
        split_ifs with h9
        · rw [(mul_eq_zero.1 (h8 j hj)).resolve_right h9.ne', mul_zero]
        · rw [zero_mul]
      · intro h6
        rw [hz] at h6
        have h8 := (Finset.sum_eq_zero_iff_of_nonpos h5).1 (le_antisymm (Finset.sum_nonpos h5) h6)
        have h7 : (D.d : ℤ) * y β = 0 := h3.trans (Finset.sum_eq_zero fun j hj => by
          by_cases h9 : 0 < y (a j).1
          · have h10 := h8 j hj
            simp only [e, ite_eq_left h9] at h10
            have h11 : W j β = 0 := (mul_eq_zero.1 h10).resolve_left (by positivity)
            change W j β * _ = 0
            rw [h11, zero_mul]
          · rw [le_antisymm (not_lt.1 h9) (hya j), mul_zero])
        exact ((mul_eq_zero.1 h7).resolve_left hd.ne').ge
  have hiff0 : ∀ β : rootSet J hJ.isTorus, (y β.1 = 0 ↔ z β.1 = 0) := fun β => by
    have h1 := hiff β
    have h3 := hiff ⟨-β.1, neg_mem_rootSet J hred hJ β.2⟩
    simp only [map_neg] at h3
    omega
  have hPI : dynamicParabolicIdeal k A c₀ = dynamicParabolicIdeal k A c := by
    refine le_antisymm ?_ ?_
    · exact (dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff J hJ.isTorus c₀ c hc₀ hc).2 fun β hβ h0 => (hiff ⟨β, hβ⟩).2 (by rwa [hzc] at h0)
    · exact (dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff J hJ.isTorus c c₀ hc hc₀).2 fun β hβ h0 => by rw [hzc]; exact (hiff ⟨β, hβ⟩).1 h0
  have hLI : dynamicLeviIdeal k A c₀ = dynamicLeviIdeal k A c := by
    refine le_antisymm ?_ ?_
    · exact (dynamicLeviIdeal_le_dynamicLeviIdeal_iff J hJ.isTorus c₀ c hc₀ hc).2 fun β hβ h0 => (hiff0 ⟨β, hβ⟩).2 (by rwa [hzc] at h0)
    · exact (dynamicLeviIdeal_le_dynamicLeviIdeal_iff J hJ.isTorus c c₀ hc hc₀).2 fun β hβ h0 => by rw [hzc]; exact (hiff0 ⟨β, hβ⟩).1 h0
  have hP : parSubgroup k k c₀ = parSubgroup k k c := by
    ext x; rw [← killsIdeal_parabolic_iff, ← killsIdeal_parabolic_iff, hPI]
  have hLe : leviSubgroup k k c₀ = leviSubgroup k k c := by
    ext x; rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, hLI]
  have hU := uniSubgroup_eq_of_parSubgroup_eq hred hPI
  have hmin := hmin₀.congr hP
  have hψL' : ∀ x, kPointsPullHom (k := k) ψ x ∈ leviSubgroup k k c := fun x => hLe ▸ hψL x
  have hψc : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints c ⟨kPointsPullHom (k := k) φ x, hmin.1 ⟨x, rfl⟩⟩ := fun x => by
    have h1 := limitMapPoints_inv_mul_mem_uniSubgroup c₀ (hφ₀ x)
    rw [← hψ, hU] at h1
    have h3 : (⟨kPointsPullHom (k := k) φ x, hmin.1 ⟨x, rfl⟩⟩ : parSubgroup k k c) =
        ⟨_, leviSubgroup_le_parSubgroup c k (hψL' x)⟩ * ⟨_, mem_parSubgroup_of_mem_uniSubgroup h1⟩ := Subtype.ext (mul_inv_cancel_left _ _).symm
    rw [h3, map_mul, limitMapPoints_uni c h1, mul_one, limitMapPoints_eq_self c (hψL' x)]
  have hirr : LIrr c (kPointsPullHom (k := k) ψ).range := by
    have h1 := hmin.lirr
    rwa [show limitImage c (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range from by
      ext y
      rw [mem_limitImage_iff c hmin.1]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, hψc x⟩
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, (hψc x).symm⟩] at h1
  -- the level
  obtain ⟨n, hn0, hns⟩ : ∃ n : ℤ, 0 < n ∧ ¬ LevelSplits J hred hJ c hc ψ n := by
    by_contra! hcon
    exact hn (gcr_of_levelSplits hred J hJ φ c hc hmin ψ hψc hcon)
  obtain ⟨i, hlink⟩ := exists_link_of_not_levelSplits (p := p) h2 hns
  have hw := exists_root_of_link (hT := hJ) (hc := hc) hn0.ne' hlink hγ hγJ
  -- roots with the same value at `c` have the same `α_j`-coefficient
  have hbd : ∀ (β : rootSet J hJ.isTorus) i, |W i β.1| < 10 := fun β i => by
    simp only [W, cw_eq]; exact hL.bound _ (mem_rootList h hL β) i
  have hsame : ∀ j, 0 < y (a j).1 → ∀ β β' : rootSet J hJ.isTorus, z β.1 = z β'.1 → W j β.1 = W j β'.1 := fun j hj β β' h1 => by
    have h2 := digits_eq_zero t.rank (fun i => if 0 < y (a i).1 then W i β.1 - W i β'.1 else 0) (fun i => by
      have h3 := abs_lt.1 (hbd β i)
      have h4 := abs_lt.1 (hbd β' i)
      split_ifs
      · rw [abs_lt]; constructor <;> omega
      · norm_num) (by
      refine Eq.trans ?_ (sub_eq_zero.2 h1)
      rw [hz, hz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e]
      by_cases h9 : 0 < y (a i).1
      · rw [ite_eq_left h9, ite_eq_left h9]; ring
      · rw [ite_eq_right h9, ite_eq_right h9]; ring) j
    rw [ite_eq_left hj] at h2
    omega
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨β₀, hβ₀, -⟩ := hw (.inl ⟨0, by omega⟩)
  rw [hzc] at hβ₀ hw
  obtain ⟨j, hj, hj0⟩ : ∃ j, 0 < y (a j).1 ∧ 0 < W j β₀.1 := by
    by_contra! hcon
    have h1 : z β₀.1 ≤ 0 := by
      rw [hz]
      refine Finset.sum_nonpos fun j _ => ?_
      simp only [e]
      split_ifs with h9
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcon j h9)
      · rw [zero_mul]
    omega
  refine ⟨J, inferInstance, inferInstance, hJ, b, a, c, hc, ψ, γ, hγJ, h, hirr, hγ, j, W j β₀.1, i, hj0, fun β β' h1 h3 => ?_, ?_, fun x => ?_⟩
  · rw [hzc] at h3
    rw [← h1]; exact hsame j hj _ _ h3
  · -- the sum over a union of levels
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun β : rootSet J hJ.isTorus => W j β.1 = W j β₀.1)
      (t := (Finset.univ.filter fun β : rootSet J hJ.isTorus => W j β.1 = W j β₀.1).image fun β => z β.1) (g := fun β => z β.1) fun β hβ => Finset.mem_image_of_mem _ hβ]
    refine Finset.sum_eq_zero fun n' hn' => ?_
    obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_image.1 hn'
    have hβ₁' : W j β₁.1 = W j β₀.1 := (Finset.mem_filter.1 hβ₁).2
    have hz1 : z β₁.1 ≠ 0 := fun h0 => by
      have h1 : W j β₁.1 = 0 := by
        have := hsame j hj β₁ ⟨-β₁.1, neg_mem_rootSet J hred hJ β₁.2⟩ (by rw [map_neg, h0, neg_zero])
        rw [map_neg] at this; omega
      omega
    have h1 := sum_level_eq_zero (hT := hJ) (hc := hc) hred (ψ := ψ) (fun x hx => by obtain ⟨x, rfl⟩ := hx; exact hψL' x) hz1 hγ hγJ
    rw [← h1, Finset.filter_filter]
    refine Finset.sum_bij' (fun β hβ => ⟨β, by rw [hzc]; exact (Finset.mem_filter.1 hβ).2.2⟩) (fun β _ => β.1) (fun _ _ => Finset.mem_univ _) (fun β _ => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl) fun _ _ => rfl
    have h3 : z β.1.1 = z β₁.1 := (DFunLike.congr_fun hzc _).symm.trans β.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsame j hj _ _ h3).trans hβ₁', h3⟩
  · obtain ⟨β, h1, h3⟩ := hw x
    exact ⟨β, hsame j hj _ _ (h1.trans hβ₀.symm), h3⟩

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
