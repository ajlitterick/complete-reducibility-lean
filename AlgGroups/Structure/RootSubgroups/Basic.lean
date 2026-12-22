import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Structure.Radical

/-!
# Root subgroups of a connected reductive group: definition and Lie algebra

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type over `k`) and `T = Spec (A ⧸ I)` a maximal torus of `G`. For a root
`α ∈ Φ(G, T)` let `C_α = L_G(c_α)` be the Levi subgroup of `exists_cochar_forall_rootSet_eq_zero_iff`
(`Lie C_α = ⨁_{β ∈ ℚα} 𝔤_β`, so the roots of `C_α` are `± α`). For a cocharacter `λ` of `T`
with `⟨α, λ⟩ > 0`, the root subgroup is `U_α = U_{C_α}(λ) = C_α ∩ U_G(λ)`.

## Main definitions

* `rootLeviIdeal I hT α`: the ideal `J` of `C_α`.
* `rootCochar I hT α`: a chosen cocharacter through `T` with `⟨α, λ⟩ > 0` (if `α ≠ 0`).
* `rootSubgroupIdealOf I hT α c = J ⊔ I_{U_G(c)}`, the ideal of `C_α ∩ U_G(c)`.
* `rootSubgroupIdeal I hT α = rootSubgroupIdealOf I hT α (rootCochar I hT α)`, the ideal of `U_α`.

## Main statements

* (S1.a) `rootSet_zmultiples_pos_iff`, `exists_rootCochar`: for every `λ` through `T` with
  `⟨α, λ⟩ > 0`, the roots `β` of `C_α` with `⟨β, λ⟩ > 0` are exactly `α`.
* Bridge to `dynamicUnipotent`: `rootSubgroupIdealOf_eq_comap` and
  `rootSubgroupQuotEquiv : A ⧸ rootSubgroupIdealOf I hT α c ≃ₐ[k]
    (A ⧸ J) ⧸ dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c _)`,
  i.e. `k[U_α] = k[U_{C_α}(λ)]` for the Hopf algebra `A ⧸ J` and the cocharacter
  `cocharRestrict J λ _`.
* (S1.b) `isHopfIdeal_rootSubgroupIdealOf` (instance for `rootSubgroupIdeal`),
  `isDomain_rootSubgroupIdealOf`, `isReduced_rootSubgroupIdealOf`,
  `pointDerivationKill_rootSubgroupIdealOf` (`Lie U_α = 𝔤_α`),
  `finrank_pointDerivationKill_rootSubgroupIdealOf` (`= 1`), `algDim_rootSubgroupIdealOf` (`= 1`).
* (S1.c) `rootSubgroupIdealOf_eq_rootSubgroupIdeal`: the ideal does not depend on `λ`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section RootSubgroups

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- Point derivations vanishing on `J ⊔ K` are those vanishing on `J` and on `K`. -/
lemma pointDerivationKill_sup (J K : Ideal A) :
    pointDerivationKill (k := k) (J ⊔ K) =
      pointDerivationKill (k := k) J ⊓ pointDerivationKill (k := k) K := by
  ext D
  constructor
  · intro h
    exact ⟨fun x hx => h x (Ideal.mem_sup_left hx), fun x hx => h x (Ideal.mem_sup_right hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, h1 y hy, h2 z hz, add_zero]

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
/-- Some cocharacter through `T` pairs positively with a given nonzero character. -/
lemma exists_cochar_pos (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      α ≠ 0 → 0 < cocharLatticeOf I c hc α := by
  by_cases hα : α = 0
  · obtain ⟨c, hc, -⟩ := exists_cocharLatticeOf_eq I hT 0
    exact ⟨c, hc, fun h => absurd hα h⟩
  · obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT hα
    rcases lt_or_gt_of_ne hy with h | h
    · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT (-y)
      refine ⟨c, hc, fun _ => ?_⟩
      rw [hcy, AddMonoidHom.neg_apply]
      omega
    · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT y
      exact ⟨c, hc, fun _ => hcy ▸ h⟩

/-! ### The Levi subgroup `C_α` -/

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- The cocharacter `c_α` with `L_G(c_α) = C_α`, from `exists_cochar_forall_rootSet_eq_zero_iff`. -/
noncomputable def rootLeviCochar (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
  (exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α).choose

omit [IsDomain A] [IsDomain (A ⧸ I)] in
lemma rootLeviCochar_spec (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    ∃ hc : CocharFactorsThrough I (rootLeviCochar I hT α),
      cocharLatticeOf I _ hc α = 0 ∧
      (∀ β ∈ rootSet I hT.isTorus,
        cocharLatticeOf I _ hc β = 0 ↔ ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) ∧
      pointDerivationKill (k := k) (dynamicLeviIdeal k A (rootLeviCochar I hT α)) =
        ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β :=
  (exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α).choose_spec

/-- The ideal `J` of the Levi subgroup `C_α = L_G(c_α)`, whose roots are `± α`. -/
noncomputable def rootLeviIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) : Ideal A :=
  dynamicLeviIdeal k A (rootLeviCochar I hT α)

instance (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    (rootLeviIdeal I hT α).IsHopfIdeal k := by
  unfold rootLeviIdeal; infer_instance

instance (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    IsDomain (A ⧸ rootLeviIdeal I hT α) :=
  isDomain_dynamicLevi _

omit [IsDomain A] [IsDomain (A ⧸ I)] in
lemma rootLeviIdeal_le (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    rootLeviIdeal I hT α ≤ I :=
  dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal (rootLeviCochar_spec I hT α).1

omit [IsDomain A] [IsDomain (A ⧸ I)] in
lemma pointDerivationKill_rootLeviIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    pointDerivationKill (k := k) (rootLeviIdeal I hT α) =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β :=
  (rootLeviCochar_spec I hT α).2.2.2

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- A cocharacter through `T` is a cocharacter of `C_α`. -/
lemma cocharFactorsThrough_rootLeviIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c) :
    CocharFactorsThrough (rootLeviIdeal I hT α) c :=
  fun a ha => hc a (rootLeviIdeal_le I hT α ha)

/-! ### S1.a: the positive roots of `C_α` -/

omit [IsDomain (A ⧸ I)] in
/-- **S1.a.** For a root `α` and a cocharacter `λ` through `T` with `⟨α, λ⟩ > 0`, the roots `β`
of `C_α` (those with a nonzero multiple in `ℤ α`) with `⟨β, λ⟩ > 0` are exactly `α`. -/
theorem rootSet_zmultiples_pos_iff (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) {β : CharLattice k I}
    (hβ : β ∈ rootSet I hT.isTorus) :
    ((∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) ∧ 0 < cocharLatticeOf I c hc β) ↔ β = α := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  constructor
  · rintro ⟨⟨m, n, hm, h⟩, hβpos⟩
    rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ hm h with h' | h'
    · exact h'
    · rw [h', map_neg] at hβpos; omega
  · rintro rfl
    exact ⟨⟨1, 1, one_ne_zero, rfl⟩, hpos⟩

omit [IsDomain (A ⧸ I)] in
/-- **S1.a (existence).** For a root `α` there is a cocharacter `λ` through `T` (hence through
`C_α`) with `⟨α, λ⟩ > 0`, and the roots of `C_α` positive on `λ` are exactly `α`. -/
theorem exists_rootCochar (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c),
      0 < cocharLatticeOf I c hc α ∧ CocharFactorsThrough (rootLeviIdeal I hT α) c ∧
      ∀ β ∈ rootSet I hT.isTorus,
        ((∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) ∧ 0 < cocharLatticeOf I c hc β) ↔ β = α := by
  obtain ⟨c, hc, hpos⟩ := exists_cochar_pos I hT.isTorus α
  exact ⟨c, hc, hpos hα.1, cocharFactorsThrough_rootLeviIdeal I hT α hc,
    fun β hβ => rootSet_zmultiples_pos_iff I hred hT hα c hc (hpos hα.1) hβ⟩

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- The chosen cocharacter `λ_α` through `T`, with `⟨α, λ_α⟩ > 0` when `α ≠ 0`. -/
noncomputable def rootCochar (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) :=
  (exists_cochar_pos I hT.isTorus α).choose

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma rootCochar_factors (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    CocharFactorsThrough I (rootCochar I hT α) :=
  (exists_cochar_pos I hT.isTorus α).choose_spec.choose

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
lemma rootCochar_pos (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ≠ 0) :
    0 < cocharLatticeOf I (rootCochar I hT α) (rootCochar_factors I hT α) α :=
  (exists_cochar_pos I hT.isTorus α).choose_spec.choose_spec hα

/-! ### The ideal of `U_α` and the bridge to `dynamicUnipotentIdeal` -/

/-- The ideal of `C_α ∩ U_G(c)`, i.e. of `U_{C_α}(c)` when `c` factors through `C_α`. -/
noncomputable def rootSubgroupIdealOf (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Ideal A :=
  rootLeviIdeal I hT α ⊔ dynamicUnipotentIdeal k A c

/-- **The root subgroup `U_α`**, as an ideal of `A`: `U_α = U_{C_α}(λ_α)`. -/
noncomputable def rootSubgroupIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    Ideal A :=
  rootSubgroupIdealOf I hT α (rootCochar I hT α)

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- **Bridge (ideal form).** `I_{U_α} = π⁻¹(I_{U_{C_α}(c)})` for `π : A → A ⧸ J = k[C_α]`. -/
theorem rootSubgroupIdealOf_eq_comap (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) :
    rootSubgroupIdealOf I hT α c =
      Ideal.comap (Ideal.Quotient.mk (rootLeviIdeal I hT α))
        (dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α)
          (cocharRestrict (rootLeviIdeal I hT α) c hc)) := by
  rw [← map_mk_dynamicUnipotentIdeal _ c hc,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]
  rfl

omit [IsDomain A] [IsDomain (A ⧸ I)] in
lemma isHopfIdeal_rootSubgroupIdealOf (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) :
    (rootSubgroupIdealOf I hT α c).IsHopfIdeal k := by
  rw [rootSubgroupIdealOf_eq_comap I hT α c hc]
  exact isHopfIdeal_comap_mk _ _

omit [IsDomain (A ⧸ I)] in
instance (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    (rootSubgroupIdeal I hT α).IsHopfIdeal k :=
  isHopfIdeal_rootSubgroupIdealOf I hT α _
    (cocharFactorsThrough_rootLeviIdeal I hT α (rootCochar_factors I hT α))

omit [IsDomain (A ⧸ I)] in
/-- **Bridge (algebra form).** `k[U_α] ≅ k[U_{C_α}(c)]`, where `U_{C_α}(c)` is the
`dynamicUnipotent` of the Hopf algebra `A ⧸ J = k[C_α]` and the cocharacter
`cocharRestrict J c hc`. On representatives it is `a ↦ a`. -/
noncomputable def rootSubgroupQuotEquiv (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) :
    (A ⧸ rootSubgroupIdealOf I hT α c) ≃ₐ[k]
      (A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α)
        (cocharRestrict (rootLeviIdeal I hT α) c hc) :=
  (DoubleQuot.quotQuotEquivQuotSupₐ k (rootLeviIdeal I hT α)
      (dynamicUnipotentIdeal k A c)).symm.trans
    (Ideal.quotientEquivAlgOfEq k (map_mk_dynamicUnipotentIdeal _ c hc))

omit [IsDomain A] [IsDomain (A ⧸ I)] in
lemma rootSubgroupQuotEquiv_mk (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) (a : A) :
    rootSubgroupQuotEquiv I hT α c hc (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (rootLeviIdeal I hT α) a) :=
  rfl

/-! ### S1.b: `U_α` is connected, reduced, with Lie algebra `𝔤_α` -/

omit [IsDomain A] [IsDomain (A ⧸ I)] in
private lemma finiteType_rootLevi (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    Algebra.FiniteType k (A ⧸ rootLeviIdeal I hT α) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective

omit [IsDomain (A ⧸ I)] in
theorem isDomain_rootSubgroupIdealOf (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) :
    IsDomain (A ⧸ rootSubgroupIdealOf I hT α c) := by
  have _ := finiteType_rootLevi I hT α
  have _ : _root_.IsReduced (A ⧸ rootLeviIdeal I hT α) := inferInstance
  have _ : IsDomain ((A ⧸ rootLeviIdeal I hT α) ⧸ dynamicUnipotentIdeal k (A ⧸ rootLeviIdeal I hT α)
      (cocharRestrict (rootLeviIdeal I hT α) c hc)) :=
    isDomain_dynamicUnipotent (k := k) (A := A ⧸ rootLeviIdeal I hT α) _
  exact MulEquiv.isDomain _ (rootSubgroupQuotEquiv I hT α c hc).toRingEquiv.toMulEquiv

omit [IsDomain (A ⧸ I)] in
theorem isReduced_rootSubgroupIdealOf (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough (rootLeviIdeal I hT α) c) :
    _root_.IsReduced (A ⧸ rootSubgroupIdealOf I hT α c) := by
  have _ := isDomain_rootSubgroupIdealOf I hT α c hc
  infer_instance

omit [IsDomain (A ⧸ I)] in
/-- **Lie U_α = 𝔤_α**, for any `λ` through `T` with `⟨α, λ⟩ > 0`. -/
theorem pointDerivationKill_rootSubgroupIdealOf
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) :
    pointDerivationKill (k := k) (rootSubgroupIdealOf I hT α c) = pdWeightSpace I hT.isTorus α := by
  rw [rootSubgroupIdealOf, pointDerivationKill_sup, pointDerivationKill_rootLeviIdeal,
    pointDerivationKill_dynamicUnipotentIdeal_eq_iSup I hT.isTorus c hc]
  have hαeq : pdWeightSpace I hT.isTorus α =
      ⨆ β, ⨆ (_ : β = α), pdWeightSpace I hT.isTorus β := by
    rw [iSup_iSup_eq_left]
  rw [hαeq]
  ext D
  rw [Submodule.mem_inf, mem_iSup_pdWeightSpace_iff, mem_iSup_pdWeightSpace_iff,
    mem_iSup_pdWeightSpace_iff]
  constructor
  · rintro ⟨h1, h2⟩ β hne
    by_cases hq1 : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α
    · by_cases hq2 : 0 < cocharLatticeOf I c hc β
      · by_cases hb : pdWeightSpace I hT.isTorus β = ⊥
        · have := torusWeightProj_mem_pdWeightSpace I hT.isTorus β D
          rw [hb] at this
          exact (Submodule.mem_bot k).mp this
        · have hβ0 : β ≠ 0 := by rintro rfl; rw [map_zero] at hq2; exact lt_irrefl _ hq2
          exact absurd ((rootSet_zmultiples_pos_iff I hred hT hα c hc hpos
            ⟨hβ0, hb⟩).mp ⟨hq1, hq2⟩) hne
      · exact h2 β hq2
    · exact h1 β hq1
  · intro h
    refine ⟨fun β hq => h β fun e => hq ?_, fun β hq => h β fun e => hq ?_⟩
    · subst e; exact ⟨1, 1, one_ne_zero, rfl⟩
    · subst e; exact hpos

omit [IsDomain (A ⧸ I)] in
/-- `dim Lie U_α = 1`. -/
theorem finrank_pointDerivationKill_rootSubgroupIdealOf
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) :
    Module.finrank k (pointDerivationKill (k := k) (rootSubgroupIdealOf I hT α c)) = 1 := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  rw [pointDerivationKill_rootSubgroupIdealOf I hred hT hα c hc hpos]
  exact finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α hα

omit [IsDomain (A ⧸ I)] in
/-- `dim U_α = 1`. -/
theorem algDim_rootSubgroupIdealOf
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) :
    algDim (A ⧸ rootSubgroupIdealOf I hT α c) = 1 := by
  have hcJ := cocharFactorsThrough_rootLeviIdeal I hT α hc
  rw [rootSubgroupIdealOf, algDim_sup_dynamicUnipotentIdeal_eq_finrank _ c hcJ,
    ← pointDerivationKill_sup]
  exact finrank_pointDerivationKill_rootSubgroupIdealOf I hred hT hα c hc hpos

/-! ### S1.c: independence of the cocharacter -/

omit [IsDomain (A ⧸ I)] in
/-- `C_α ∩ P_G(c) ≤ C_α ∩ P_G(c')` (as ideals: `J ⊔ I_{P(c')} ≤ J ⊔ I_{P(c)}`) whenever
`⟨α, c⟩ > 0` and `⟨α, c'⟩ > 0`. -/
private lemma sup_dynamicParabolicIdeal_le
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c')
    (hpos : 0 < cocharLatticeOf I c hc α) (hpos' : 0 < cocharLatticeOf I c' hc' α) :
    rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A c ≤
      rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A c' := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  set J := rootLeviIdeal I hT α
  set K := J ⊔ dynamicParabolicIdeal k A c'
  have hc'J := cocharFactorsThrough_rootLeviIdeal I hT α hc'
  have _ := finiteType_rootLevi I hT α
  have hK : K = Ideal.comap (Ideal.Quotient.mk J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c' hc'J)) := by
    rw [← map_mk_dynamicParabolicIdeal _ c' hc'J,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]
  have _ : K.IsHopfIdeal k := by rw [hK]; exact isHopfIdeal_comap_mk _ _
  have _ : IsDomain (A ⧸ K) := by
    have _ : IsDomain ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c' hc'J)) :=
      isDomain_dynamicParabolic (k := k) (A := A ⧸ J) _
    have e : (A ⧸ K) ≃ₐ[k] (A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c' hc'J) :=
      (DoubleQuot.quotQuotEquivQuotSupₐ k J (dynamicParabolicIdeal k A c')).symm.trans
        (Ideal.quotientEquivAlgOfEq k (map_mk_dynamicParabolicIdeal _ c' hc'J))
    exact MulEquiv.isDomain _ e.toRingEquiv.toMulEquiv
  have hKI : K ≤ I := sup_le (rootLeviIdeal_le I hT α)
    ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A c').trans
      (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc'))
  have hcK : CocharFactorsThrough K c := fun a ha => hc a (hKI ha)
  refine sup_le le_sup_left (dynamicParabolicIdeal_le_of_pointDerivationKill_le K c hcK ?_)
  rw [pointDerivationKill_sup, pointDerivationKill_rootLeviIdeal,
    pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT.isTorus c' hc',
    pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT.isTorus c hc]
  rintro D ⟨h1, h2⟩
  rw [SetLike.mem_coe, mem_iSup_pdWeightSpace_iff] at h1 h2
  rw [mem_iSup_pdWeightSpace_iff]
  intro β hβc
  by_cases hq1 : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α
  · by_cases hq2 : 0 ≤ cocharLatticeOf I c' hc' β
    · by_cases hb : pdWeightSpace I hT.isTorus β = ⊥
      · have := torusWeightProj_mem_pdWeightSpace I hT.isTorus β D
        rw [hb] at this
        exact (Submodule.mem_bot k).mp this
      · have hβ0 : β ≠ 0 := by rintro rfl; rw [map_zero] at hβc; exact hβc le_rfl
        obtain ⟨m, n, hm, h⟩ := hq1
        rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα ⟨hβ0, hb⟩ hm h with
          h' | h'
        · rw [h'] at hβc; exact absurd hpos.le hβc
        · rw [h', map_neg] at hq2; omega
    · exact h2 β hq2
  · exact h1 β hq1

omit [IsDomain (A ⧸ I)] in
/-- **S1.c.** `C_α ∩ U_G(c)` does not depend on the cocharacter `c` through `T` with
`⟨α, c⟩ > 0`. -/
theorem rootSubgroupIdealOf_eq_of_pos
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c')
    (hpos : 0 < cocharLatticeOf I c hc α) (hpos' : 0 < cocharLatticeOf I c' hc' α) :
    rootSubgroupIdealOf I hT α c = rootSubgroupIdealOf I hT α c' := by
  set J := rootLeviIdeal I hT α
  have hcJ := cocharFactorsThrough_rootLeviIdeal I hT α hc
  have hc'J := cocharFactorsThrough_rootLeviIdeal I hT α hc'
  have hsup := le_antisymm (sup_dynamicParabolicIdeal_le I hred hT hα c c' hc hc' hpos hpos')
    (sup_dynamicParabolicIdeal_le I hred hT hα c' c hc' hc hpos' hpos)
  have hP : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) =
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c' hc'J) := by
    rw [← map_mk_dynamicParabolicIdeal _ c hcJ, ← map_mk_dynamicParabolicIdeal _ c' hc'J]
    have h := congrArg (Ideal.map (Ideal.Quotient.mk J)) hsup
    rwa [Ideal.map_sup, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, bot_sup_eq] at h
  have hredJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
    (isReductive_dynamicLevi hred (rootLeviCochar I hT α)).2
  have hU : dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hcJ) =
      dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c' hc'J) := by
    rw [← unipotentRadicalIdealOf_dynamicParabolicIdeal hredJ,
      ← unipotentRadicalIdealOf_dynamicParabolicIdeal hredJ]
    congr 1
  rw [rootSubgroupIdealOf_eq_comap I hT α c hcJ, rootSubgroupIdealOf_eq_comap I hT α c' hc'J, hU]

omit [IsDomain (A ⧸ I)] in
/-- **S1.c.** Any cocharacter through `T` with `⟨α, c⟩ > 0` gives `U_α`. -/
theorem rootSubgroupIdealOf_eq_rootSubgroupIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hpos : 0 < cocharLatticeOf I c hc α) :
    rootSubgroupIdealOf I hT α c = rootSubgroupIdeal I hT α :=
  rootSubgroupIdealOf_eq_of_pos I hred hT hα c _ hc (rootCochar_factors I hT α) hpos
    (rootCochar_pos I hT hα.1)

/-! ### Specialisations to `rootSubgroupIdeal` -/

omit [IsDomain (A ⧸ I)] in
theorem isDomain_rootSubgroupIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    IsDomain (A ⧸ rootSubgroupIdeal I hT α) :=
  isDomain_rootSubgroupIdealOf I hT α _
    (cocharFactorsThrough_rootLeviIdeal I hT α (rootCochar_factors I hT α))

omit [IsDomain (A ⧸ I)] in
theorem isReduced_rootSubgroupIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    _root_.IsReduced (A ⧸ rootSubgroupIdeal I hT α) :=
  isReduced_rootSubgroupIdealOf I hT α _
    (cocharFactorsThrough_rootLeviIdeal I hT α (rootCochar_factors I hT α))

omit [IsDomain (A ⧸ I)] in
/-- **Lie U_α = 𝔤_α.** -/
theorem pointDerivationKill_rootSubgroupIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    pointDerivationKill (k := k) (rootSubgroupIdeal I hT α) = pdWeightSpace I hT.isTorus α :=
  pointDerivationKill_rootSubgroupIdealOf I hred hT hα _ _ (rootCochar_pos I hT hα.1)

omit [IsDomain (A ⧸ I)] in
theorem finrank_pointDerivationKill_rootSubgroupIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    Module.finrank k (pointDerivationKill (k := k) (rootSubgroupIdeal I hT α)) = 1 :=
  finrank_pointDerivationKill_rootSubgroupIdealOf I hred hT hα _ _ (rootCochar_pos I hT hα.1)

omit [IsDomain (A ⧸ I)] in
theorem algDim_rootSubgroupIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    algDim (A ⧸ rootSubgroupIdeal I hT α) = 1 :=
  algDim_rootSubgroupIdealOf I hred hT hα _ _ (rootCochar_pos I hT hα.1)

end RootSubgroups

end GroupScheme

end AlgebraicGeometry
