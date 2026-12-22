import AlgGroups.Structure.Lie.SubgroupRoots

/-!
# Complements from an invariant form

Let `b` be an `Ad(G(k))`-invariant bilinear form on `Lie G`, and `K` a connected reductive closed
subgroup of `G` with maximal torus `T_K`, such that `b` is not identically zero on
`Lie(U_β) × Lie(U_{-β})` for each root `β` of `K` with respect to `T_K`. Then for every cocharacter
`λ` of `K`, `Lie(Q_λ(K))` has a complement in `Lie(Q_λ)` stable under `N_G(K)(k) ∩ L_λ(k)`: the
`b`-orthogonal of `Lie(Q_{-λ}(K))` inside `Lie(Q_λ)`.

Here `Q_λ = U_G(λ)` and `Q_λ(K) = U_K(λ)`. The form need not be symmetric for this argument.

## Main results

* `bilin_eq_zero_of_mem_pdWeightSpace`: weight spaces of a torus pair to zero under `b` unless
  their weights add up to `0`.
* `exists_bilin_ne_zero_dynamicUnipotent_of_isReductive`: for a connected reductive group with the
  root-pairing hypothesis, `b` pairs `Lie U(λ)` and `Lie U(-λ)` nondegenerately, for every `λ`.
* `exists_isCompl_lie_dynamicUnipotent_of_invariantForm`: the main result.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Linear algebra -/

section LinearAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If every nonzero vector of `N` pairs nontrivially with `Q`, then `dim N ≤ dim Q`. -/
theorem finrank_le_of_forall_bilin_ne_zero [Module.Finite k V] (b : LinearMap.BilinForm k V)
    (Q N : Submodule k V) (h : ∀ y ∈ N, y ≠ 0 → ∃ x ∈ Q, b x y ≠ 0) :
    Module.finrank k N ≤ Module.finrank k Q := by
  let f : N →ₗ[k] Module.Dual k Q := Q.subtype.dualMap ∘ₗ b.flip ∘ₗ N.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨y, hy⟩ hfy
    rw [LinearMap.mem_ker] at hfy
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨x, hx, hbx⟩ := h y hy (fun h0 => hne (Subtype.ext h0))
    apply hbx
    exact LinearMap.congr_fun hfy ⟨x, hx⟩
  calc Module.finrank k N ≤ Module.finrank k (Module.Dual k Q) :=
        LinearMap.finrank_le_finrank_of_injective hf
    _ = Module.finrank k Q := Subspace.dual_finrank_eq

/-- **The orthogonal complement.** With `W = {x ∈ Q | b(x, N) = 0}`: if `QK ≤ Q`, no nonzero element
of `QK` is orthogonal to `N`, and `dim N ≤ dim QK`, then `Q = QK ⊕ W`. -/
theorem inf_eq_bot_and_sup_eq_of_bilin [Module.Finite k V] (b : LinearMap.BilinForm k V)
    (Q QK N : Submodule k V) (hle : QK ≤ Q)
    (hdim : Module.finrank k N ≤ Module.finrank k QK)
    (hnd : ∀ x ∈ QK, x ≠ 0 → ∃ y ∈ N, b x y ≠ 0) :
    let W : Submodule k V := Q ⊓ LinearMap.ker ((N.subtype).dualMap ∘ₗ b)
    W ⊓ QK = ⊥ ∧ W ⊔ QK = Q := by
  intro W
  have hmem : ∀ x, x ∈ W ↔ x ∈ Q ∧ ∀ y ∈ N, b x y = 0 := by
    intro x
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun y hy => ?_⟩
      have := LinearMap.congr_fun h2 ⟨y, hy⟩
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext ⟨y, hy⟩
      simpa using h2 y hy
  have hinf : W ⊓ QK = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, hmem] at hx
    by_contra hne
    obtain ⟨y, hy, hb⟩ := hnd x hx.2 (by simpa using hne)
    exact hb (hx.1.2 y hy)
  refine ⟨hinf, ?_⟩
  let f : Q →ₗ[k] Module.Dual k N := (N.subtype).dualMap ∘ₗ b ∘ₗ Q.subtype
  have hker : (LinearMap.ker f).map Q.subtype = W := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [W, Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨z.2, hz⟩
    · intro hx
      simp only [W, Submodule.mem_inf, LinearMap.mem_ker] at hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank k (LinearMap.range f) ≤ Module.finrank k N := by
    calc _ ≤ Module.finrank k (Module.Dual k N) := Submodule.finrank_le _
      _ = _ := Subspace.dual_finrank_eq
  have hW : Module.finrank k W = Module.finrank k (LinearMap.ker f) := by
    rw [← hker]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Q.injective_subtype _).symm
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W QK
  rw [hinf, finrank_bot] at hsup
  have hle' : W ⊔ QK ≤ Q := sup_le inf_le_left hle
  apply Submodule.eq_of_le_of_finrank_le hle'
  have : Module.finrank k Q = Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.ker f) := hrn.symm
  omega

end LinearAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, some unit has `s ^ n ≠ 1`, for `n > 0`. -/
lemma exists_units_zpow_ne_one {n : ℤ} (hn : 0 < n) :
    ∃ s : kˣ, (s : k) ^ n ≠ 1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < n.toNat by omega)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact ht.1 hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  rw [Units.val_mk0, show n = (n.toNat : ℤ) by omega, zpow_natCast, hz]
  exact ht.2

/-! ### Weights and an invariant form -/

section Torus

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
variable (b : LinearMap.BilinForm k (PointDerivation k A))
  (hb : ∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A), b (Ad g x) (Ad g y) = b x y)

include hb in
/-- **Weight orthogonality.** For an `Ad`-invariant form `b`, `b(𝔤_α, 𝔤_β) = 0` unless
`α + β = 0`. -/
theorem bilin_eq_zero_of_mem_pdWeightSpace {α β : CharLattice k I} (hαβ : α + β ≠ 0)
    {x y : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT α) (hy : y ∈ pdWeightSpace I hT β) :
    b x y = 0 := by
  obtain ⟨γ, hγ, hpos⟩ := exists_cochar_pos I hT (α + β)
  obtain ⟨s, hs⟩ := exists_units_zpow_ne_one (k := k) (hpos hαβ)
  have h := hb (cocharEval (k := k) γ s) x y
  rw [Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hx,
    Ad_cocharEval_of_mem_pdWeightSpace I hT hγ s hy, LinearMap.map_smul₂, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← zpow_add₀ (Units.ne_zero s),
    ← map_add] at h
  have h2 : ((s : k) ^ (cocharLatticeOf I γ hγ (α + β) : ℤ) - 1) * b x y = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hs
  · exact h0

include hb in
/-- Pairing with `𝔤_{-β}` only sees the `β`-component. -/
theorem bilin_eq_bilin_torusWeightProj (β : CharLattice k I) (x : PointDerivation k A)
    {y : PointDerivation k A} (hy : y ∈ pdWeightSpace I hT (-β)) :
    b x y = b (torusWeightProj I hT β x) y := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  conv_lhs => rw [← torusWeightProj_sum I hT hS x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_single β (fun α _ hne => ?_) (fun hβ => ?_)
  · exact bilin_eq_zero_of_mem_pdWeightSpace I hT b hb
      (by rwa [← sub_eq_add_neg, sub_ne_zero]) (torusWeightProj_mem_pdWeightSpace I hT α x) hy
  · rw [hS x β hβ, map_zero, LinearMap.zero_apply]

include hb in
/-- If `b` pairs the one-dimensional root spaces `𝔤_β` and `𝔤_{-β}` nontrivially, then any `x`
with nonzero `β`-component pairs nontrivially with `𝔤_{-β}`. -/
theorem exists_bilin_ne_zero_of_torusWeightProj_ne_zero {β : CharLattice k I}
    (hroot : ∃ u ∈ pdWeightSpace I hT β, ∃ v ∈ pdWeightSpace I hT (-β), b u v ≠ 0)
    (h1 : Module.finrank k (pdWeightSpace I hT β) = 1) {x : PointDerivation k A}
    (hx : torusWeightProj I hT β x ≠ 0) :
    ∃ v ∈ pdWeightSpace I hT (-β), b x v ≠ 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := hroot
  refine ⟨v, hv, ?_⟩
  rw [bilin_eq_bilin_torusWeightProj I hT b hb β x hv]
  have hp : (⟨torusWeightProj I hT β x, torusWeightProj_mem_pdWeightSpace I hT β x⟩ :
      pdWeightSpace I hT β) ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hp).mp h1 ⟨u, hu⟩
  have hc' : c • torusWeightProj I hT β x = u := congrArg Subtype.val hc
  intro h0
  apply huv
  rw [← hc', LinearMap.map_smul₂, h0, smul_zero]

omit [_root_.IsReduced A] in
/-- A nonzero vector of a sum of weight spaces `⨆_{q α} 𝔤_α` has a nonzero component of some
weight `β` with `q β`; if `¬ q 0`, this `β` is a root. -/
theorem exists_torusWeightProj_ne_zero (q : CharLattice k I → Prop) (hq0 : ¬ q 0)
    {x : PointDerivation k A} (hx : x ∈ ⨆ α, ⨆ (_ : q α), pdWeightSpace I hT α) (hx0 : x ≠ 0) :
    ∃ β, q β ∧ β ∈ rootSet I hT ∧ torusWeightProj I hT β x ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ S, torusWeightProj I hT β x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by rw [← torusWeightProj_sum I hT hS x]; exact Finset.sum_eq_zero h)
  rw [mem_iSup_pdWeightSpace_iff] at hx
  have hqβ : q β := by by_contra h; exact hβ (hx β h)
  refine ⟨β, hqβ, ⟨fun h0 => hq0 (h0 ▸ hqβ), fun hbot => hβ ?_⟩, hβ⟩
  have := torusWeightProj_mem_pdWeightSpace I hT β x
  rwa [hbot, Submodule.mem_bot] at this

include hb in
/-- **Nondegenerate pairing of `Lie U(λ)` and `Lie U(-λ)`, torus case.** Suppose `b` pairs
`𝔤_β` and `𝔤_{-β}` nontrivially and `𝔤_β` is one-dimensional for each root `β`, and the roots are
stable under negation. For `λ` through `T`, every nonzero `x ∈ Lie U(λ)` pairs nontrivially with
`Lie U(-λ)`, and every nonzero `y ∈ Lie U(-λ)` pairs nontrivially with `Lie U(λ)`. -/
theorem exists_bilin_ne_zero_dynamicUnipotent_of_torus
    (hneg : ∀ β ∈ rootSet I hT, -β ∈ rootSet I hT)
    (hroot : ∀ β ∈ rootSet I hT,
      ∃ u ∈ pdWeightSpace I hT β, ∃ v ∈ pdWeightSpace I hT (-β), b u v ≠ 0)
    (h1 : ∀ β ∈ rootSet I hT, Module.finrank k (pdWeightSpace I hT β) = 1)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    (∀ x ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c), x ≠ 0 →
      ∃ y ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg), b x y ≠ 0) ∧
    (∀ y ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg), y ≠ 0 →
      ∃ x ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c), b x y ≠ 0) := by
  have hP := pointDerivationKill_dynamicUnipotentIdeal_eq_iSup I hT c hc
  have hN := pointDerivationKill_dynamicUnipotentIdeal_neg_eq_iSup I hT c hc
  constructor
  · intro x hx hx0
    rw [hP] at hx
    obtain ⟨β, hpos, hβ, hxβ⟩ := exists_torusWeightProj_ne_zero I hT _
      (by simp) hx hx0
    obtain ⟨v, hv, hbv⟩ :=
      exists_bilin_ne_zero_of_torusWeightProj_ne_zero I hT b hb (hroot β hβ) (h1 β hβ) hxβ
    refine ⟨v, ?_, hbv⟩
    rw [hN]
    exact Submodule.mem_iSup_of_mem (-β)
      (Submodule.mem_iSup_of_mem (by rw [map_neg]; omega) hv)
  · intro y hy hy0
    rw [hN] at hy
    obtain ⟨β, hneg', hβ, hyβ⟩ := exists_torusWeightProj_ne_zero I hT _
      (by simp) hy hy0
    have hroot' : ∃ u ∈ pdWeightSpace I hT β, ∃ v ∈ pdWeightSpace I hT (-β), b.flip u v ≠ 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := hroot (-β) (hneg β hβ)
      rw [neg_neg] at hv
      exact ⟨v, hv, u, hu, by simpa using huv⟩
    obtain ⟨u, hu, hbu⟩ := exists_bilin_ne_zero_of_torusWeightProj_ne_zero I hT b.flip
      (fun g x y => hb g y x) hroot' (h1 β hβ) hyβ
    refine ⟨u, ?_, by simpa using hbu⟩
    rw [hP]
    exact Submodule.mem_iSup_of_mem (-β)
      (Submodule.mem_iSup_of_mem (by rw [map_neg]; omega) hu)

end Torus

/-! ### Connected reductive groups -/

section Reductive

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- **Nondegenerate pairing of `Lie U(λ)` and `Lie U(-λ)`.** Let `G` be connected reductive with
maximal torus `T`, and `b` an `Ad(G(k))`-invariant bilinear form on `Lie G` that is not identically
zero on `Lie(U_β) × Lie(U_{-β})` for each root `β`. Then for every cocharacter `λ` of `G`, `b`
pairs `Lie U(λ)` and `Lie U(-λ)` nondegenerately. (The cocharacter `λ` is first conjugated
into `T`.) -/
theorem exists_bilin_ne_zero_dynamicUnipotent_of_isReductive
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (b : LinearMap.BilinForm k (PointDerivation k A))
    (hb : ∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A), b (Ad g x) (Ad g y) = b x y)
    (hroot : ∀ β ∈ rootSet I hT.isTorus,
      ∃ u ∈ pointDerivationKill (k := k) (rootSubgroupIdeal I hT β),
      ∃ v ∈ pointDerivationKill (k := k) (rootSubgroupIdeal I hT (-β)), b u v ≠ 0)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (∀ x ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c), x ≠ 0 →
      ∃ y ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg), b x y ≠ 0) ∧
    (∀ y ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg), y ≠ 0 →
      ∃ x ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c), b x y ≠ 0) := by
  have _ := hT.isDomain
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT
  have hroot' : ∀ β ∈ rootSet I hT.isTorus, ∃ u ∈ pdWeightSpace I hT.isTorus β,
      ∃ v ∈ pdWeightSpace I hT.isTorus (-β), b u v ≠ 0 := by
    intro β hβ
    rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hβ,
      ← pointDerivationKill_rootSubgroupIdeal I hred hT (neg_mem_rootSet I hred hT hβ)]
    exact hroot β hβ
  have h1 : ∀ β ∈ rootSet I hT.isTorus, Module.finrank k (pdWeightSpace I hT.isTorus β) = 1 := by
    intro β hβ
    rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hβ,
      finrank_pointDerivationKill_rootSubgroupIdeal I hred hT hβ]
  obtain ⟨hP', hN'⟩ := exists_bilin_ne_zero_dynamicUnipotent_of_torus I hT.isTorus b hb
    (fun β hβ => neg_mem_rootSet I hred hT hβ) hroot' h1 _ hg
  have hP := pointDerivationKill_dynamicUnipotentIdeal_cocharConj g c
  have hN := pointDerivationKill_dynamicUnipotentIdeal_cocharConj g c.neg
  rw [← cocharConj_neg] at hN
  constructor
  · intro x hx hx0
    obtain ⟨y', hy', hby⟩ := hP' (Ad g x) (hP ▸ Submodule.mem_map_of_mem hx)
      (by simpa using hx0)
    rw [hN] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    exact ⟨y, hy, by rwa [LinearEquiv.coe_toLinearMap, hb] at hby⟩
  · intro y hy hy0
    obtain ⟨x', hx', hbx⟩ := hN' (Ad g y) (hN ▸ Submodule.mem_map_of_mem hy)
      (by simpa using hy0)
    rw [hP] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    exact ⟨x, hx, by rwa [LinearEquiv.coe_toLinearMap, hb] at hbx⟩

end Reductive

/-! ### Complements from an invariant form -/

section Subgroup

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Complement from an invariant form**. Let `b` be an `Ad(G(k))`-invariant bilinear form on `Lie G`. Let
`K = Spec (A ⧸ IK)` be a connected reductive closed subgroup of `G` with maximal torus
`T_K = Spec ((A ⧸ IK) ⧸ TK)`, and suppose that for every root `β` of `K` with respect to `T_K`,
`b` is not identically zero on `Lie(U_β) × Lie(U_{-β})` (root subgroups of `K`, their Lie algebras
taken inside `Lie G`). Then for every cocharacter `λ` of `G` factoring through `K`, the subspace
`Lie(Q_λ(K))` has a complement `W` in `Lie(Q_λ)` stable under `Ad` of `N_G(K)(k) ∩ L_λ(k)`. -/
theorem exists_isCompl_lie_dynamicUnipotent_of_invariantForm
    (b : LinearMap.BilinForm k (PointDerivation k A))
    (hb_inv : ∀ (g : WithConv (A →ₐ[k] k)) (x y : PointDerivation k A),
      b (Ad g x) (Ad g y) = b x y)
    (IK : Ideal A) [IK.IsHopfIdeal k] [IsDomain (A ⧸ IK)]
    (hKred : IsReductive k ((Spec ↧(A ⧸ IK)).asOver (Spec ↧k)))
    (TK : Ideal (A ⧸ IK)) [TK.IsHopfIdeal k] (hT : IsMaxTorusIdeal k (A ⧸ IK) TK)
    (hroot : ∀ β ∈ rootSet TK hT.isTorus,
      ∃ x ∈ pointDerivationKill (k := k) ((rootSubgroupIdeal TK hT β).comap (Ideal.Quotient.mk IK)),
      ∃ y ∈ pointDerivationKill (k := k)
        ((rootSubgroupIdeal TK hT (-β)).comap (Ideal.Quotient.mk IK)), b x y ≠ 0)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough IK c) :
    ∃ W : Submodule k (PointDerivation k A),
      W ⊓ pointDerivationKill (k := k) ((dynamicUnipotentIdeal k (A ⧸ IK)
          (cocharRestrict IK c hc)).comap (Ideal.Quotient.mk IK)) = ⊥ ∧
      W ⊔ pointDerivationKill (k := k) ((dynamicUnipotentIdeal k (A ⧸ IK)
          (cocharRestrict IK c hc)).comap (Ideal.Quotient.mk IK)) =
        pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ∧
      ∀ g ∈ normalizerPoints k IK ⊓ leviSubgroup k k c, ∀ x ∈ W, Ad g x ∈ W := by
  have _ : Algebra.FiniteType k (A ⧸ IK) := finiteType_quotient IK
  let φ := subgroupLieMap k IK
  let π := pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) IK) k
  -- the form restricted to `Lie K`
  let b' : LinearMap.BilinForm k (PointDerivation k (A ⧸ IK)) := b.compl₁₂ φ φ
  have hb' : ∀ (g : WithConv ((A ⧸ IK) →ₐ[k] k)) (x y : PointDerivation k (A ⧸ IK)),
      b' (Ad g x) (Ad g y) = b' x y := by
    intro g x y
    simp only [b', LinearMap.compl₁₂_apply, φ, subgroupLieMap_Ad, hb_inv]
  have hroot' : ∀ β ∈ rootSet TK hT.isTorus,
      ∃ u ∈ pointDerivationKill (k := k) (rootSubgroupIdeal TK hT β),
      ∃ v ∈ pointDerivationKill (k := k) (rootSubgroupIdeal TK hT (-β)), b' u v ≠ 0 := by
    intro β hβ
    obtain ⟨x, hx, y, hy, hxy⟩ := hroot β hβ
    rw [← map_subgroupLieMap_pointDerivationKill] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u, hu, v, hv, hxy⟩
  set cK := cocharRestrict IK c hc
  obtain ⟨hK1, hK2⟩ :=
    exists_bilin_ne_zero_dynamicUnipotent_of_isReductive TK hKred hT b' hb' hroot' cK
  set Q := pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) with hQdef
  set QK := pointDerivationKill (k := k)
    ((dynamicUnipotentIdeal k (A ⧸ IK) cK).comap (Ideal.Quotient.mk IK)) with hQKdef
  -- `Lie(Q_{-λ}(K))` inside `Lie G`
  set N := pointDerivationKill (k := k)
    ((dynamicUnipotentIdeal k (A ⧸ IK) cK.neg).comap (Ideal.Quotient.mk IK)) with hNdef
  have hQKmap : QK = (pointDerivationKill (k := k) (dynamicUnipotentIdeal k (A ⧸ IK) cK)).map φ :=
    (map_subgroupLieMap_pointDerivationKill IK _).symm
  have hNmap : N = (pointDerivationKill (k := k) (dynamicUnipotentIdeal k (A ⧸ IK) cK.neg)).map φ :=
    (map_subgroupLieMap_pointDerivationKill IK _).symm
  have hle : QK ≤ Q :=
    pointDerivationKill_anti (dynamicUnipotentIdeal_le_comap_cocharRestrict IK c hc)
  have hnd : ∀ x ∈ QK, x ≠ 0 → ∃ y ∈ N, b x y ≠ 0 := by
    intro x hx hx0
    rw [hQKmap] at hx
    obtain ⟨x0, hx0', rfl⟩ := hx
    obtain ⟨y0, hy0, hb0⟩ := hK1 x0 hx0' (fun h => hx0 (by rw [h, map_zero]))
    exact ⟨φ y0, hNmap ▸ Submodule.mem_map_of_mem hy0, hb0⟩
  have hnd' : ∀ y ∈ N, y ≠ 0 → ∃ x ∈ QK, b x y ≠ 0 := by
    intro y hy hy0
    rw [hNmap] at hy
    obtain ⟨y0, hy0', rfl⟩ := hy
    obtain ⟨x0, hx0, hb0⟩ := hK2 y0 hy0' (fun h => hy0 (by rw [h, map_zero]))
    exact ⟨φ x0, hQKmap ▸ Submodule.mem_map_of_mem hx0, hb0⟩
  have hdim : Module.finrank k N ≤ Module.finrank k QK :=
    finrank_le_of_forall_bilin_ne_zero b QK N hnd'
  -- `N_G(K) ∩ L_λ` normalises `Q_{-λ}(K)`, hence preserves its Lie algebra
  have hNstab : ∀ g ∈ normalizerPoints k IK ⊓ leviSubgroup k k c, ∀ y ∈ N, Ad g y ∈ N := by
    have hN : (dynamicUnipotentIdeal k (A ⧸ IK) cK.neg).comap (Ideal.Quotient.mk IK) =
        dynamicUnipotentIdeal k A c.neg ⊔ IK := by
      rw [← cocharRestrict_neg IK c hc, ← map_mk_dynamicUnipotentIdeal IK _ (hc.neg IK),
        Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    rw [hNdef, hN, pointDerivationKill_sup]
    intro g hg y hy
    rw [Submodule.mem_inf] at hy ⊢
    refine ⟨Ad_mem_pointDerivationKill_dynamicUnipotent_neg (Subgroup.mem_inf.1 hg).2 hy.1, ?_⟩
    intro a ha
    rw [Ad_apply]
    exact hy.2 _ (conjAlgEquiv_mem_of_mem_normalizerPoints IK (Subgroup.mem_inf.1 hg).1 ha)
  obtain ⟨hinf, hsup⟩ := inf_eq_bot_and_sup_eq_of_bilin b Q QK N hle hdim hnd
  refine ⟨_, hinf, hsup, ?_⟩
  -- the complement is stable since `b` is invariant
  have hAd : ∀ (g : WithConv (A →ₐ[k] k)) (y : PointDerivation k A), Ad g (Ad g⁻¹ y) = y := by
    intro g y
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  intro g hg x hx
  simp only [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  refine ⟨Ad_mem_pointDerivationKill_dynamicUnipotent (Subgroup.mem_inf.1 hg).2 hx.1, ?_⟩
  ext ⟨y, hy⟩
  have h0 := LinearMap.congr_fun hx.2 ⟨Ad g⁻¹ y, hNstab _ (inv_mem hg) y hy⟩
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
    LinearMap.zero_apply] at h0 ⊢
  rw [← hb_inv g x (Ad g⁻¹ y), hAd] at h0
  exact h0

end Subgroup

end GroupScheme

end AlgebraicGeometry
