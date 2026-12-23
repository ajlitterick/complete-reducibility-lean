import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.LevelsIrreducible
import AlgGroups.Structure.LeviNormalizer
import AlgGroups.Structure.Lie.SubgroupRootHomogeneous
import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.SimpleFactors.Generation
import AlgGroups.Structure.SimpleFactors.Classification
import AlgGroups.Structure.SimpleFactors.ProjectionFixed
import CompleteReducibility.CitedSeparability

/-!
# Reductive pairs from closed root subsystems

Let `G = Spec A` be connected reductive over `k = k̄` with maximal torus `T = Spec (A ⧸ I)`.

* `exists_nsmul_of_torusWeightProj_Ad_rootPt_ne_zero`: for roots `β` and `v ∈ 𝔤_α`, the weights of `T` in `Ad(x_β(s)) v` are of the form `α + i β`, `i ≥ 0`.
* `mem_of_eq_add_nsmul`: a set `Ψ` of roots, closed under those sums of two elements which are roots, contains the root `α` if it contains `±β` and
  `α + i β`.
* `reductivePairOfClosedSubsystem`: the proposition `ReductivePairOfClosedSubsystem k A` holds: if `H ≥ T` is a reductive subgroup, possibly
  disconnected, whose roots are closed in this sense, then `(G, H)` is a reductive pair (Bate–Martin–Röhrle–Tange, *Complete reducibility and
  separability*, Trans. Amer. Math. Soc. 362 (2010), Lemma 3.9). The complement of `Lie H` is the sum of the root spaces `𝔤_α`, `α` not a root of `H`.
-/

universe u

set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry WithConv RootPairing
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient isHopfIdeal_comap_mk

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

omit [IsDomain (A ⧸ I)] in
/-- The projection to a weight space of `T` commutes with `Ad(t)`, `t ∈ T(k)`, up to the scalar. -/
lemma torusWeightProj_Ad_torus (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0)
    (χ : CharLattice k I) (D : PointDerivation k A) :
    torusWeightProj I hT χ (Ad t D) = torusPtChar I t ht (Multiplicative.ofAdd χ) • torusWeightProj I hT χ D := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT (A := A)
  have h1 : ∀ α, torusWeightProj I hT χ (Ad t (torusWeightProj I hT α D)) =
      torusPtChar I t ht (Multiplicative.ofAdd χ) • torusWeightProj I hT χ (torusWeightProj I hT α D) := fun α => by
    rw [Ad_of_mem_pdWeightSpace I hT t ht (torusWeightProj_mem_pdWeightSpace I hT α D), map_smul]
    by_cases h : χ = α
    · rw [h]
    · rw [torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT h (torusWeightProj_mem_pdWeightSpace I hT α D), smul_zero, smul_zero]
  conv_lhs => rw [← torusWeightProj_sum I hT hS D]
  conv_rhs => rw [← torusWeightProj_sum I hT hS D]
  rw [map_sum, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => h1 α

/-- **Weights in `Ad(x_β(s)) v`.** For a root `β` and `v ∈ 𝔤_α`, every weight of `T` in `Ad(x_β(s)) v` is `α + i β` for some `i ≥ 0`. -/
theorem exists_nsmul_of_torusWeightProj_Ad_rootPt_ne_zero {α β χ : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) {v : PointDerivation k A}
    (hv : v ∈ pdWeightSpace I hT.isTorus α) {s : k} (h : torusWeightProj I hT.isTorus χ (Ad (rootPt I hred hT hβ s) v) ≠ 0) :
    ∃ i : ℕ, χ = α + i • β := by
  classical
  have _ : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (PointDerivation k A), f (torusWeightProj I hT.isTorus χ (Ad (rootPt I hred hT hβ s) v)) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact h ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
  obtain ⟨a, ha⟩ := isRationalRep_Ad (f ∘ₗ torusWeightProj I hT.isTorus χ) v
  simp only [AdRep_apply, LinearMap.comp_apply] at ha
  let q : Polynomial k := (rootPtGen I hred hT hβ (Polynomial.X : Polynomial k)).ofConv a
  have hq : ∀ x : k, (rootPt I hred hT hβ x).ofConv a = q.eval x := fun x => by
    have h1 := convPost_rootPtGen I hred hT hβ (Polynomial.aeval x) (Polynomial.X : Polynomial k)
    rw [rootPtGen_eq_rootPt, Polynomial.aeval_X] at h1
    rw [← h1, convPost_ofConv_apply, Polynomial.coe_aeval_eq_eval]
  -- equivariance under `T(k)`
  have heq : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (x : k),
      torusPtChar I t ht (Multiplicative.ofAdd α) * q.eval (torusPtChar I t ht (Multiplicative.ofAdd β) * x) =
        torusPtChar I t ht (Multiplicative.ofAdd χ) * q.eval x := by
    intro t ht x
    have h1 : t * rootPt I hred hT hβ x * t⁻¹ = rootPt I hred hT hβ (torusPtChar I t ht (Multiplicative.ofAdd β) * x) := by
      have h2 := torusConv_mul_rootPtGen_mul_inv I hred hT hβ t ht x
      have h3 : convPost k A (Algebra.ofId k k) t = t := by
        apply WithConv.ofConv_injective; ext b; simp [convPost_ofConv_apply]
      rwa [h3, rootPtGen_eq_rootPt, rootPtGen_eq_rootPt, smul_eq_mul] at h2
    have h4 : Ad (rootPt I hred hT hβ (torusPtChar I t ht (Multiplicative.ofAdd β) * x)) (Ad t v) = Ad t (Ad (rootPt I hred hT hβ x) v) := by
      rw [← h1, ← Ad_mul_apply', ← Ad_mul_apply', inv_mul_cancel_right]
    rw [Ad_of_mem_pdWeightSpace I hT.isTorus t ht hv, map_smul] at h4
    have h5 := congrArg (fun D => f (torusWeightProj I hT.isTorus χ D)) h4
    simp only [map_smul, torusWeightProj_Ad_torus I hT.isTorus t ht, ha, hq, smul_eq_mul] at h5
    exact h5
  have hq0 : q ≠ 0 := by
    intro h0
    rw [ha, hq, h0] at hf
    simp at hf
  obtain ⟨i, hi⟩ : ∃ i, q.coeff i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hq0 (Polynomial.leadingCoeff_eq_zero.1 (h0 _))
  refine ⟨i, ?_⟩
  by_contra hne
  obtain ⟨t, ht, htne⟩ := exists_torusPtChar_ne I hT.isTorus hne
  apply htne
  have h1 : Polynomial.C (torusPtChar I t ht (Multiplicative.ofAdd α)) * q.comp (Polynomial.C (torusPtChar I t ht (Multiplicative.ofAdd β)) * Polynomial.X) =
      Polynomial.C (torusPtChar I t ht (Multiplicative.ofAdd χ)) * q := Polynomial.funext fun x => by simpa using heq t ht x
  have h2 := congrArg (fun p => p.coeff i) h1
  simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at h2
  rw [ofAdd_add, map_mul, ofAdd_nsmul, map_pow]
  refine mul_left_cancel₀ hi ?_
  linear_combination -h2

/-! ### Closed sets of roots -/

include hred in
/-- **Root strings and closed sets of roots.** Let `Ψ` be a set of roots containing `α + β` whenever it contains `α`, `β` and `α + β` is a root. If `Ψ`
contains `β`, `-β` and `α + i β` for some `i ≥ 0`, and `α` is a root, then `α ∈ Ψ`. -/
theorem mem_of_eq_add_nsmul {Ψ : Set (CharLattice k I)} (hΨ : Ψ ⊆ rootSet I hT.isTorus)
    (hcl : ∀ α ∈ Ψ, ∀ β ∈ Ψ, α + β ∈ rootSet I hT.isTorus → α + β ∈ Ψ) {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ Ψ) (hβ' : -β ∈ Ψ) {i : ℕ} (hχ : α + i • β ∈ Ψ) : α ∈ Ψ := by
  have hfin : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have hR := isReduced_reductiveRootDatum I hred hT
  have hC := isCrystallographic_reductiveRootDatum I hred hT
  let P := reductiveRootDatum I hred hT
  let b : rootSet I hT.isTorus := ⟨β, hΨ hβ⟩
  let c : rootSet I hT.isTorus := ⟨α + i • β, hΨ hχ⟩
  have hrange : ∀ x, x ∈ Set.range P.root ↔ x ∈ rootSet I hT.isTorus := fun x =>
    ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  by_cases hli : LinearIndependent ℤ ![P.root b, P.root c]
  · have hsub : ∀ n : ℕ, n ≤ i → (α + i • β) - n • β ∈ rootSet I hT.isTorus := by
      intro n hn
      have h0 : P.root c - i • P.root b ∈ Set.range P.root := (hrange _).2 (by
        change (α + i • β) - i • β ∈ _
        rwa [add_sub_cancel_right])
      exact (hrange _).1 ((P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).2
        (hn.trans ((P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).1 h0)))
    have hmem : ∀ n : ℕ, n ≤ i → (α + i • β) - n • β ∈ Ψ := by
      intro n
      induction n with
      | zero => intro _; simpa using hχ
      | succ n ih =>
        intro hn
        have e : (α + i • β) - (n + 1) • β = ((α + i • β) - n • β) + -β := by rw [succ_nsmul]; abel
        rw [e]
        exact hcl _ (ih (by omega)) _ hβ' (e ▸ hsub _ hn)
    simpa using hmem i le_rfl
  · have h1 : β = α + i • β ∨ β = -(α + i • β) := RootPairing.IsReduced.eq_or_eq_neg (P := P) b c hli
    have h2 : ∃ n : ℤ, (1 : ℤ) • α = n • β := by
      rcases h1 with h1 | h1
      · refine ⟨1 - i, ?_⟩
        rw [one_smul, sub_smul, one_smul, natCast_zsmul]
        exact eq_sub_of_add_eq h1.symm
      · refine ⟨-1 - i, ?_⟩
        rw [one_smul, sub_smul, neg_smul, one_smul, natCast_zsmul]
        nth_rw 1 [h1]; abel
    obtain ⟨n, hn⟩ := h2
    rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT (hΨ hβ) hα one_ne_zero hn with h | h
    · rwa [h]
    · rwa [h]

/-! ### The stabiliser of a subspace of `Lie G` -/

lemma Ad_one_apply' (D : PointDerivation k A) : Ad (1 : WithConv (A →ₐ[k] k)) D = D := by
  apply (Ad (1 : WithConv (A →ₐ[k] k))).injective
  rw [← Ad_mul_apply', one_mul]

/-- The elements `g ∈ G(k)` such that `g` and `g⁻¹` map the subspace `V` of `Lie G` into itself. -/
def adStabiliser (V : Submodule k (PointDerivation k A)) : Subgroup (WithConv (A →ₐ[k] k)) where
  carrier := {g | (∀ D ∈ V, Ad g D ∈ V) ∧ ∀ D ∈ V, Ad g⁻¹ D ∈ V}
  mul_mem' {g h} hg hh := ⟨fun D hD => by rw [Ad_mul_apply']; exact hg.1 _ (hh.1 D hD),
    fun D hD => by rw [mul_inv_rev, Ad_mul_apply']; exact hh.2 _ (hg.2 D hD)⟩
  one_mem' := by
    exact ⟨fun D hD => by rwa [Ad_one_apply'], fun D hD => by rwa [inv_one, Ad_one_apply']⟩
  inv_mem' {g} hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

/-! ### The complement of `Lie H` -/

section Pair

variable (I_H : Ideal A) [I_H.IsHopfIdeal k] (hHI : I_H ≤ I)

/-- The sum of the root spaces `𝔤_α`, for the roots `α` of `G` which are not roots of `H`. -/
noncomputable def rootComplement (hT' : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) : Submodule k (PointDerivation k A) :=
  ⨆ α, ⨆ (_ : α ∈ rootSet I hT' ∧ α ∉ subgroupRootSet k A I hT' I_H), pdWeightSpace I hT' α

omit [IsDomain (A ⧸ I)] [I_H.IsHopfIdeal k] in
lemma subgroupRootSet_subset (hT' : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) : subgroupRootSet k A I hT' I_H ⊆ rootSet I hT' :=
  fun _ hα => ⟨hα.1, fun h0 => hα.2 (by rw [h0, bot_inf_eq])⟩

include hred in
omit [I_H.IsHopfIdeal k] in
/-- The root spaces for the roots of `H` lie in `Lie H`. -/
lemma pdWeightSpace_le_of_mem_subgroupRootSet {α : CharLattice k I} (hα : α ∈ subgroupRootSet k A I hT.isTorus I_H) :
    pdWeightSpace I hT.isTorus α ≤ pointDerivationKill (k := k) I_H := by
  have hα' := subgroupRootSet_subset I I_H hT.isTorus hα
  have hfr : Module.finrank k (pdWeightSpace I hT.isTorus α) = 1 := by
    rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hα']
    exact finrank_pointDerivationKill_rootSubgroupIdeal I hred hT hα'
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hspan : Submodule.span k {x} = pdWeightSpace I hT.isTorus α :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hx.1) (by rw [finrank_span_singleton hx0, hfr])
  rw [← hspan, Submodule.span_singleton_le_iff_mem]
  exact hx.2

include hred hHI in
/-- `Lie G = V ⊕ Lie H` for `V = rootComplement`. -/
theorem isCompl_rootComplement : IsCompl (rootComplement I I_H hT.isTorus) (pointDerivationKill (k := k) I_H) := by
  classical
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro D ⟨hD, hDH⟩
    have h1 := (mem_iSup_pdWeightSpace_iff I hT.isTorus _ D).1 hD
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus (A := A)
    rw [Submodule.mem_bot, ← torusWeightProj_sum I hT.isTorus hS D]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hα : α ∈ rootSet I hT.isTorus ∧ α ∉ subgroupRootSet k A I hT.isTorus I_H
    · by_contra hne
      exact hα.2 ⟨hα.1.1, fun h0 => hne ((Submodule.eq_bot_iff _).1 h0 _
        ⟨torusWeightProj_mem_pdWeightSpace I hT.isTorus α D, torusWeightProj_mem_pointDerivationKill I hT.isTorus I_H hHI hDH α⟩)⟩
    · exact h1 α hα
  · rw [codisjoint_iff, eq_top_iff, ← iSup_pdWeightSpace I hT.isTorus]
    refine iSup_le fun α => ?_
    by_cases h0 : α = 0
    · refine le_sup_of_le_right ?_
      rw [h0, pdWeightSpace_zero_of_isReductive I hred hT]
      exact fun D hD a ha => hD a (hHI ha)
    · by_cases hα : α ∈ subgroupRootSet k A I hT.isTorus I_H
      · exact le_sup_of_le_right (pdWeightSpace_le_of_mem_subgroupRootSet I hred hT I_H hα)
      · by_cases hαr : α ∈ rootSet I hT.isTorus
        · exact le_sup_of_le_left (le_iSup₂_of_le α ⟨hαr, hα⟩ le_rfl)
        · have : pdWeightSpace I hT.isTorus α = ⊥ := by
            by_contra hne; exact hαr ⟨h0, hne⟩
          rw [this]; exact bot_le

omit [IsDomain (A ⧸ I)] [I_H.IsHopfIdeal k] in
/-- A linear map preserves `rootComplement` if it maps each of its root spaces into it. -/
lemma map_mem_rootComplement (hT' : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (g : WithConv (A →ₐ[k] k))
    (h : ∀ α ∈ rootSet I hT', α ∉ subgroupRootSet k A I hT' I_H → ∀ D ∈ pdWeightSpace I hT' α, Ad g D ∈ rootComplement I I_H hT') :
    ∀ D ∈ rootComplement I I_H hT', Ad g D ∈ rootComplement I I_H hT' := by
  have : rootComplement I I_H hT' ≤ (rootComplement I I_H hT').comap (Ad g).toLinearMap :=
    iSup₂_le fun α hα D hD => h α hα.1 hα.2 D hD
  exact this

omit [IsDomain (A ⧸ I)] [I_H.IsHopfIdeal k] in
lemma torus_mem_adStabiliser (hT' : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    killSubgroup (k := k) I ≤ adStabiliser (rootComplement I I_H hT') := by
  have key : ∀ t ∈ killSubgroup (k := k) I, ∀ D ∈ rootComplement I I_H hT', Ad t D ∈ rootComplement I I_H hT' := fun t ht =>
    map_mem_rootComplement I I_H hT' t fun α h1 h2 D hD => by
      rw [Ad_of_mem_pdWeightSpace I hT' t ((mem_killSubgroup_iff _ t).1 ht) hD]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem ⟨h1, h2⟩ hD))
  exact fun t ht => ⟨key t ht, key t⁻¹ (inv_mem ht)⟩

include hred in
/-- The root group `U_β` stabilises the complement if `±β` are roots of `H` and the roots of `H` are closed. -/
theorem rootPt_mem_adStabiliser
    (hcl : ∀ α ∈ subgroupRootSet k A I hT.isTorus I_H, ∀ β ∈ subgroupRootSet k A I hT.isTorus I_H,
      α + β ∈ rootSet I hT.isTorus → α + β ∈ subgroupRootSet k A I hT.isTorus I_H) {β : CharLattice k I} (hβr : β ∈ rootSet I hT.isTorus)
    (hβ : β ∈ subgroupRootSet k A I hT.isTorus I_H) (hβ' : -β ∈ subgroupRootSet k A I hT.isTorus I_H) (s : k) :
    rootPt I hred hT hβr s ∈ adStabiliser (rootComplement I I_H hT.isTorus) := by
  have hsub := subgroupRootSet_subset I I_H hT.isTorus
  have key : ∀ s, ∀ D ∈ rootComplement I I_H hT.isTorus, Ad (rootPt I hred hT hβr s) D ∈ rootComplement I I_H hT.isTorus := fun s =>
    map_mem_rootComplement I I_H hT.isTorus _ fun α h1 h2 D hD => by
      refine (mem_iSup_pdWeightSpace_iff I hT.isTorus _ _).2 fun χ hχ => ?_
      by_contra hne
      obtain ⟨i, rfl⟩ := exists_nsmul_of_torusWeightProj_Ad_rootPt_ne_zero I hred hT hβr hD hne
      refine hχ ⟨⟨fun h0 => h2 ?_, fun h0 => hne ?_⟩, fun h => h2 (mem_of_eq_add_nsmul I hred hT hsub hcl h1 hβ hβ' h)⟩
      · have h3 : (1 : ℤ) • α = (-i : ℤ) • β := by
          rw [one_smul, neg_smul, natCast_zsmul]; exact eq_neg_of_add_eq_zero_left h0
        rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hβr h1 one_ne_zero h3 with h | h
        · rwa [h]
        · rwa [h]
      · have := torusWeightProj_mem_pdWeightSpace I hT.isTorus (α + i • β) (Ad (rootPt I hred hT hβr s) D)
        rwa [h0, Submodule.mem_bot] at this
  exact ⟨key s, by rw [← rootPt_neg]; exact key (-s)⟩

/-- `Ad(h)` preserves `Lie H` for `h ∈ H(k)`. -/
lemma Ad_mem_pointDerivationKill_of_mem [_root_.IsReduced (A ⧸ I_H)] {h : WithConv (A →ₐ[k] k)} (hh : h ∈ killSubgroup (k := k) I_H) {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) I_H) : Ad h D ∈ pointDerivationKill (k := k) I_H := by
  intro a ha
  rw [Ad_apply]
  refine hD _ (mem_of_forall_killsIdeal (k := k) _ fun g hg => ?_)
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv g h) a
  change g.ofConv (conjAlgEquiv h a) = (h * g * h⁻¹).ofConv a at h1
  rw [h1]
  exact (mem_killSubgroup_iff _ _).1 (mul_mem (mul_mem hh ((mem_killSubgroup_iff _ g).2 hg)) (inv_mem hh)) a ha

include hred in
/-- `N_H(T)` stabilises the complement. -/
theorem normalizerPoints_mem_adStabiliser [_root_.IsReduced (A ⧸ I_H)] {n : WithConv (A →ₐ[k] k)} (hn : n ∈ normalizerPoints k I) (hnH : n ∈ killSubgroup (k := k) I_H) :
    n ∈ adStabiliser (rootComplement I I_H hT.isTorus) := by
  have key : ∀ n ∈ normalizerPoints k I, n ∈ killSubgroup (k := k) I_H → ∀ D ∈ rootComplement I I_H hT.isTorus,
      Ad n D ∈ rootComplement I I_H hT.isTorus := fun n hn hnH =>
    map_mem_rootComplement I I_H hT.isTorus _ fun α h1 h2 D hD => by
      have h3 := map_Ad_pdWeightSpace_smul I hred hT h1 ⟨n, hn⟩
      have h4 := smul_mem_rootSet I hT.isTorus (QuotientGroup.mk (⟨n, hn⟩ : normalizerPoints k I) : WeylGroup k I) h1
      refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨h4, fun h5 => h2 ⟨h1.1, fun h0 => ?_⟩⟩ (h3 ▸ Submodule.mem_map_of_mem hD))
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h5.2
      obtain ⟨x, hx, rfl⟩ : y ∈ (pdWeightSpace I hT.isTorus α).map (Ad n).toLinearMap := h3 ▸ hy.1
      have h6 : x ∈ pointDerivationKill (k := k) I_H := by
        have := Ad_mem_pointDerivationKill_of_mem I_H (inv_mem hnH) hy.2
        have e : Ad n⁻¹ (Ad n x) = x := by
          rw [← Ad_mul_apply', inv_mul_cancel]
          exact Ad_one_apply' x
        rwa [show Ad n⁻¹ ((Ad n).toLinearMap x) = x from e] at this
      have h7 := (Submodule.eq_bot_iff _).1 h0 x ⟨hx, h6⟩
      exact hy0 (by rw [h7, map_zero])
  exact ⟨key n hn hnH, key n⁻¹ (inv_mem hn) (inv_mem hnH)⟩

end Pair

/-- **Lie algebras of closed subgroups containing `T`.** Let `J ≤ I`, with `Spec (A ⧸ J)` connected reductive. For every root `γ` of `(Spec (A ⧸ J), T)` there
is a root `δ` of `(G, T)` which restricts to `γ` and lies in `subgroupRootSet`. -/
lemma exists_mem_subgroupRootSet (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJI : J ≤ I) [(I.map (Ideal.Quotient.mk J)).IsHopfIdeal k]
    (hS : IsMaxTorusIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J))) {γ : CharLattice k (I.map (Ideal.Quotient.mk J))}
    (hγ : γ ∈ rootSet (I.map (Ideal.Quotient.mk J)) hS.isTorus) :
    ∃ δ ∈ subgroupRootSet k A I hT.isTorus J, charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I (I.map (Ideal.Quotient.mk J))
      (le_comap_mkBialgHom_map I I J le_rfl) δ = γ := by
  let e := subgroupCharEquiv k J I (I.map (Ideal.Quotient.mk J)) (comap_map_mk_of_le hJI)
  obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ.2
  refine ⟨e.symm γ, ⟨fun h0 => hγ.1 (by simpa using congrArg e h0), fun h0 => hD0 ?_⟩, e.apply_symm_apply γ⟩
  have h1 : subgroupLieMap k J D ∈ pdWeightSpace I hT.isTorus (e.symm γ) :=
    (subgroupLieMap_mem_pdWeightSpace_iff J I _ (comap_map_mk_of_le hJI) hT.isTorus hS.isTorus _ D).2 (by
      change D ∈ pdWeightSpace _ _ (e (e.symm γ))
      rwa [e.apply_symm_apply])
  have h2 : subgroupLieMap k J D ∈ pointDerivationKill (k := k) J := by
    rw [← range_subgroupLieMap]; exact ⟨D, rfl⟩
  exact subgroupLieMap_injective J (((Submodule.eq_bot_iff _).1 h0 _ ⟨h1, h2⟩).trans (map_zero _).symm)

variable (k A) in
/-- **Regular reductive subgroups with closed root systems form reductive pairs**: the proposition `ReductivePairOfClosedSubsystem k A` holds. -/
theorem reductivePairOfClosedSubsystem : ReductivePairOfClosedSubsystem k A := by
  intro hred I _ _ hT I_H _ hle hH hcl
  have _ := isReduced_of_isReductive hH
  refine ⟨rootComplement I I_H hT.isTorus, isCompl_rootComplement I hred hT I_H hle, fun h hh => ?_⟩
  suffices hS : killSubgroup (k := k) I_H ≤ adStabiliser (rootComplement I I_H hT.isTorus) from (hS ((mem_killSubgroup_iff _ h).2 hh)).1
  -- the identity component `Spec (A ⧸ J)` of `H`
  let K := identityComponentIdeal k (A ⧸ I_H)
  let J : Ideal A := K.comap (Ideal.Quotient.mk I_H)
  have hJp : J.IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I_H)
  have hJd : IsDomain (A ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).2 hJp
  have hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance
  have hJI : J ≤ I := comap_identityComponentIdeal_le I_H I hle (killsIdeal_one I)
  have hHJ : I_H ≤ J := fun a ha => by
    change Ideal.Quotient.mk I_H a ∈ K
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact K.zero_mem
  have hJred : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
    (isReductive_iff_of_bialgEquiv (quotComapBialgEquiv (k := k) I_H K)).2 (isReductive_quotient_identityComponentIdeal hH)
  have hM := hT.map_mk J hJI
  have _ := hM.isHopfIdeal
  have _ := hM.isDomain
  have hrootsJ : subgroupRootSet k A I hT.isTorus J ⊆ subgroupRootSet k A I hT.isTorus I_H := fun α hα =>
    ⟨hα.1, fun h0 => hα.2 (eq_bot_iff.2 (h0 ▸ inf_le_inf_left _ fun D hD a ha => hD a (hHJ ha)))⟩
  have hinj : Function.Injective (charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) J) I (I.map (Ideal.Quotient.mk J))
      (le_comap_mkBialgHom_map I I J le_rfl)) := (subgroupCharEquiv k J I (I.map (Ideal.Quotient.mk J)) (comap_map_mk_of_le hJI)).injective
  -- `H°(k)` is generated by `T(k)` and root groups
  have hJS : killSubgroup (k := k) J ≤ adStabiliser (rootComplement I I_H hT.isTorus) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq J ((mem_killSubgroup_iff _ x).1 hx)
    have h1 : (⊤ : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k))) ≤
        (adStabiliser (rootComplement I I_H hT.isTorus)).comap (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) := by
      rw [← closure_killSubgroup_union_rootPtSet_eq_top (I.map (Ideal.Quotient.mk J)) hJred hM, Subgroup.closure_le]
      rintro y (hy | ⟨γ, hγ, s, rfl⟩)
      · refine torus_mem_adStabiliser I I_H hT.isTorus ((mem_killSubgroup_iff _ _).2 fun a ha => ?_)
        exact (mem_killSubgroup_iff _ y).1 hy _ (Ideal.mem_map_of_mem _ ha)
      · refine ((Subgroup.closure_le (adStabiliser (rootComplement I I_H hT.isTorus))).2 ?_ :) (rootPt_subgroup_mem_closure I I J le_rfl hred hT hJred hM hγ s)
        rintro _ ⟨δ, hδ, m, hm, hres, -, x, rfl⟩
        obtain ⟨δ', hδ', hres'⟩ := exists_mem_subgroupRootSet I hT J hJI hM hγ
        obtain ⟨ε, hε, hresε⟩ := exists_mem_subgroupRootSet I hT J hJI hM (neg_mem_rootSet _ hJred hM hγ)
        have hεδ : ε = -δ' := hinj (by rw [hresε, map_neg, hres'])
        have hδm : δ = (m : ℤ) • δ' := hinj (by rw [hres, map_zsmul, hres'])
        have h1 := hrootsJ hδ'
        have h2 := hrootsJ (hεδ ▸ hε)
        rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT (subgroupRootSet_subset I I_H hT.isTorus h1) hδ one_ne_zero
          (by rw [one_smul]; exact hδm : (1 : ℤ) • δ = (m : ℤ) • δ') with h | h
        · subst h; exact rootPt_mem_adStabiliser I hred hT I_H hcl hδ h1 h2 x
        · subst h; exact rootPt_mem_adStabiliser I hred hT I_H hcl hδ h2 (by rwa [neg_neg]) x
    exact h1 trivial
  -- `H = H° N_H(T)`
  intro g hg
  have hconj : ∀ g ∈ killSubgroup (k := k) I_H, ∀ x, KillsIdeal k A J x → KillsIdeal k A J (g * x * g⁻¹) := by
    intro g hg x hx
    obtain ⟨g', rfl⟩ := exists_kPointsPullHom_mk_eq I_H ((mem_killSubgroup_iff _ g).1 hg)
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_H (fun a ha => hx a (hHJ ha))
    have h1 : KillsIdeal k (A ⧸ I_H) K x' := fun b hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact hx a hb
    rw [← map_inv, ← map_mul, ← map_mul]
    exact fun a ha => killsIdeal_identityComponentIdeal_conj g' h1 _ ha
  obtain ⟨b, hb, hbg⟩ := exists_killSubgroup_mul_mem_normalizerPoints I hT J hJI g ((mem_leviNormalizer_iff_points J g).2 fun x =>
    ⟨fun hx => by simpa using hconj g⁻¹ (inv_mem hg) x hx, fun hx => by
      have := hconj g hg _ hx
      rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this⟩)
  have hbH : b ∈ killSubgroup (k := k) I_H := (mem_killSubgroup_iff _ b).2 fun a ha => (mem_killSubgroup_iff _ b).1 hb a (hHJ ha)
  have h1 := normalizerPoints_mem_adStabiliser I hred hT I_H hbg (mul_mem hbH hg)
  have h2 := mul_mem (inv_mem (hJS hb)) h1
  rwa [inv_mul_cancel_left] at h2

end GroupScheme
end AlgebraicGeometry
