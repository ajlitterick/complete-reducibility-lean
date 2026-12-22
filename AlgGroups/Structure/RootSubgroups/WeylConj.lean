import AlgGroups.Structure.RootSubgroups.Weyl
import AlgGroups.Structure.UnipotentRadicalRelative
import AlgGroups.Structure.LeviConjugacy
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic

/-!
# A Weyl element of `C_α` conjugates `U_α` onto `U_{-α}`

`k` is an algebraically closed field, `G = Spec A` a connected reductive group and
`T = Spec (A ⧸ I)` a maximal torus. For a root `α`, `C_α = Spec (A ⧸ J)` is the Levi subgroup
with roots `± α`, `U_α = Spec (A ⧸ rootSubgroupIdeal I hT α)` the root subgroup and
`x_α = rootPt` its root homomorphism. Let `n ∈ N_G(T)(k) ∩ C_α(k)` with `n α = -α` (such an `n`
exists by `exists_weyl_rootLevi`).

## Main results

* `unipotentRadicalIdealOf_comap_conjAlgEquiv`: `R_u(g H g⁻¹) = g R_u(H) g⁻¹`.
* `sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf`: for `K = Spec (A ⧸ J)` reductive and
  `c` through `K`, `K ∩ U_G(c) = R_u(K ∩ P_G(c))`.
* `rootLeviIdeal_neg`: `C_{-α} = C_α`.
* `comap_conjAlgEquiv_rootSubgroupIdeal`: **`n U_α n⁻¹ = U_{-α}`** as closed subgroups.
* `exists_conj_rootPt_eq`: **`n x_α(u) n⁻¹ = x_{-α}(c u)`** for a fixed `c ∈ kˣ` and all `u ∈ k`.
* `exists_weyl_rootPt`: the package: `n ∈ N_G(T)(k) ∩ C_α(k)` representing the reflection `s_α`
  of `rootDatum`, with `n x_α(u) n⁻¹ = x_{-α}(c u)`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Conjugating ideals -/

section ConjIdeals

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- `x ∈ g H g⁻¹` iff `g⁻¹ x g ∈ H`, for the ideal `comap conj_g K` of `g H g⁻¹`. -/
lemma killsIdeal_comap_conjAlgEquiv_iff (g x : WithConv (A →ₐ[k] k)) (K : Ideal A) :
    KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom K) x ↔
      KillsIdeal k A K (g⁻¹ * x * g) := by
  have hcomp := comp_conjAlgEquiv_symm x g
  constructor
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp a
    change x.ofConv ((conjAlgEquiv g).symm a) = (g⁻¹ * x * g).ofConv a at h1
    rw [← h1]
    exact hx _ (by
      change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ K
      rwa [AlgEquiv.apply_symm_apply])
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp (conjAlgEquiv g a)
    change x.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) =
      (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) at h1
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [h1]
    exact hx _ ha

omit [IsAlgClosed k] in
/-- `x ∈ g⁻¹ H g` iff `g x g⁻¹ ∈ H`, for the ideal `comap conj_g⁻¹ K` of `g⁻¹ H g`. -/
lemma killsIdeal_comap_conjAlgEquiv_symm_iff (g x : WithConv (A →ₐ[k] k)) (K : Ideal A) :
    KillsIdeal k A (Ideal.comap (conjAlgEquiv g).symm.toRingHom K) x ↔
      KillsIdeal k A K (g * x * g⁻¹) := by
  have hcomp := comp_conjAlgEquiv x g
  constructor
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp a
    change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h1
    rw [← h1]
    exact hx _ (by
      change (conjAlgEquiv g).symm (conjAlgEquiv g a) ∈ K
      rwa [AlgEquiv.symm_apply_apply])
  · intro hx a ha
    have h1 := AlgHom.congr_fun hcomp ((conjAlgEquiv g).symm a)
    change x.ofConv (conjAlgEquiv g ((conjAlgEquiv g).symm a)) =
      (g * x * g⁻¹).ofConv ((conjAlgEquiv g).symm a) at h1
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [h1]
    exact hx _ ha

omit [IsAlgClosed k] in
/-- The preimage of a Hopf ideal `K` under a bialgebra automorphism `τ` is a Hopf ideal, and
`A ⧸ τ⁻¹(K) ≅ A ⧸ K` as bialgebras. -/
lemma exists_comap_bialgEquiv (τ : A ≃ₐc[k] A) (f : A →+* A) (hf : ∀ a, f a = τ a)
    (K : Ideal A) [K.IsHopfIdeal k] :
    ∃ _ : (Ideal.comap f K).IsHopfIdeal k, Nonempty ((A ⧸ Ideal.comap f K) ≃ₐc[k] (A ⧸ K)) := by
  let φ : A →ₐc[k] (A ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp τ.toBialgHom
  have hφ : ∀ a, φ a = 0 ↔ a ∈ Ideal.comap f K := fun a => by
    rw [Ideal.mem_comap, hf]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker : RingHom.ker φ.toAlgHom.toRingHom = Ideal.comap f K := by
    ext a; exact hφ a
  have hH : (Ideal.comap f K).IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom φ
  exact ⟨hH, ⟨quotBialgEquivOfSurjective _ φ
    (Ideal.Quotient.mk_surjective.comp τ.surjective) hφ⟩⟩

omit [IsAlgClosed k] in
/-- Preimages under a ring automorphism commute with `⊔`. -/
lemma comap_conjAlgEquiv_sup (g : WithConv (A →ₐ[k] k)) (X Y : Ideal A) :
    Ideal.comap (conjAlgEquiv g).toRingHom (X ⊔ Y) =
      Ideal.comap (conjAlgEquiv g).toRingHom X ⊔ Ideal.comap (conjAlgEquiv g).toRingHom Y := by
  have h : ∀ Z : Ideal A, Ideal.comap (conjAlgEquiv g).toRingHom Z =
      Ideal.map ((conjAlgEquiv g).toRingEquiv.symm : A →+* A) Z :=
    fun Z => (Ideal.map_symm (conjAlgEquiv g).toRingEquiv).symm
  rw [h, h, h, Ideal.map_sup]

end ConjIdeals

/-! ### Unipotent radicals of conjugate subgroups -/

section UnipotentRadical

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

lemma conjBialgEquiv_apply' (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjBialgEquiv g a = conjAlgEquiv g a := rfl

lemma conjBialgEquiv_symm_apply' (g : WithConv (A →ₐ[k] k)) (a : A) :
    (conjBialgEquiv g).symm a = (conjAlgEquiv g).symm a := rfl

omit [_root_.IsReduced A] [Algebra.FiniteType k A] in
/-- `unipotentRadicalIdealOf` depends only on the ideal. -/
lemma unipotentRadicalIdealOf_congr {S₁ S₂ : Ideal A} [S₁.IsHopfIdeal k] [S₂.IsHopfIdeal k]
    (h : S₁ = S₂) :
    unipotentRadicalIdealOf (k := k) S₁ = unipotentRadicalIdealOf (k := k) S₂ := by
  subst h; rfl

/-- **`R_u(g H g⁻¹) = g R_u(H) g⁻¹`**: the unipotent radical of the conjugate
`Spec (A ⧸ comap conj_g S)` of `H = Spec (A ⧸ S)` is the conjugate of `R_u(H)`. -/
theorem unipotentRadicalIdealOf_comap_conjAlgEquiv (g : WithConv (A →ₐ[k] k)) (S : Ideal A)
    [S.IsHopfIdeal k] [_root_.IsReduced (A ⧸ S)]
    [(Ideal.comap (conjAlgEquiv g).toRingHom S).IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv g).toRingHom S)] :
    unipotentRadicalIdealOf (k := k) (Ideal.comap (conjAlgEquiv g).toRingHom S) =
      Ideal.comap (conjAlgEquiv g).toRingHom (unipotentRadicalIdealOf (k := k) S) := by
  set σ := conjAlgEquiv g with hσ
  set S' := Ideal.comap σ.toRingHom S with hS'
  set R := unipotentRadicalIdealOf (k := k) S with hR
  have _ : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf S
  apply le_antisymm
  · obtain ⟨hH, ⟨e⟩⟩ := exists_comap_bialgEquiv (conjBialgEquiv g) σ.toRingHom
      (fun a => (conjBialgEquiv_apply' g a).symm) R
    have _ : IsDomain (A ⧸ Ideal.comap σ.toRingHom R) := isDomain_of_bialgEquiv e
    refine unipotentRadicalIdealOf_le (Ideal.comap_mono (le_unipotentRadicalIdealOf S))
      (isUnipotent_of_bialgEquiv e (isUnipotent_unipotentRadicalIdealOf S)) ?_
    intro h x hh hx
    rw [killsIdeal_comap_conjAlgEquiv_iff] at hh hx ⊢
    have := killsIdeal_unipotentRadicalIdealOf_conj S hh hx
    have e1 : g⁻¹ * (h * x * h⁻¹) * g = g⁻¹ * h * g * (g⁻¹ * x * g) * (g⁻¹ * h * g)⁻¹ := by group
    rwa [e1]
  · set R' := unipotentRadicalIdealOf (k := k) S'
    have _ : IsDomain (A ⧸ R') := isDomain_quotient_unipotentRadicalIdealOf S'
    obtain ⟨hH, ⟨e⟩⟩ := exists_comap_bialgEquiv (conjBialgEquiv g).symm σ.symm.toRingHom
      (fun a => (conjBialgEquiv_symm_apply' g a).symm) R'
    have _ : IsDomain (A ⧸ Ideal.comap σ.symm.toRingHom R') := isDomain_of_bialgEquiv e
    have hST : S ≤ Ideal.comap σ.symm.toRingHom R' := fun a ha =>
      le_unipotentRadicalIdealOf S' (by
        change σ (σ.symm a) ∈ S
        rwa [AlgEquiv.apply_symm_apply])
    have hU : IsUnipotent k ((Spec ↧(A ⧸ Ideal.comap σ.symm.toRingHom R')).asOver (Spec ↧k)) :=
      isUnipotent_of_bialgEquiv e (isUnipotent_unipotentRadicalIdealOf S')
    have hN : ∀ h x : WithConv (A →ₐ[k] k), KillsIdeal k A S h →
        KillsIdeal k A (Ideal.comap σ.symm.toRingHom R') x →
        KillsIdeal k A (Ideal.comap σ.symm.toRingHom R') (h * x * h⁻¹) := by
        intro h x hh hx
        rw [killsIdeal_comap_conjAlgEquiv_symm_iff] at hx ⊢
        have hh' : KillsIdeal k A S' (g * h * g⁻¹) := by
          rw [hS', killsIdeal_comap_conjAlgEquiv_iff]
          have e1 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
          rwa [e1]
        have := killsIdeal_unipotentRadicalIdealOf_conj S' hh' hx
        have e1 : g * (h * x * h⁻¹) * g⁻¹ = g * h * g⁻¹ * (g * x * g⁻¹) * (g * h * g⁻¹)⁻¹ := by
          group
        rwa [e1]
    have hle := unipotentRadicalIdealOf_le hST hU hN
    intro a ha
    have h1 := hle ha
    change σ.symm (σ a) ∈ R' at h1
    rwa [AlgEquiv.symm_apply_apply] at h1

end UnipotentRadical

/-! ### `K ∩ U_G(c) = R_u(K ∩ P_G(c))` -/

section Sup

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

attribute [local instance] finiteType_quotient

/-- For `K = Spec (A ⧸ J)` reductive and `c` a cocharacter through `K`: `K ∩ P_G(c)` is a
reduced closed subgroup, and `K ∩ U_G(c) = R_u(K ∩ P_G(c))`. -/
theorem sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    ∃ (_ : (J ⊔ dynamicParabolicIdeal k A c).IsHopfIdeal k)
      (_ : _root_.IsReduced (A ⧸ (J ⊔ dynamicParabolicIdeal k A c))),
      J ⊔ dynamicUnipotentIdeal k A c =
        unipotentRadicalIdealOf (k := k) (J ⊔ dynamicParabolicIdeal k A c) := by
  have _ : _root_.IsReduced (A ⧸ J) := isReduced_of_isReductive hJ
  have hSsup : Ideal.comap (Ideal.Quotient.mk J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)) =
        J ⊔ dynamicParabolicIdeal k A c := by
    rw [← map_mk_dynamicParabolicIdeal J c hc, comap_map_mk_eq_sup, sup_comm]
  have hUsup : Ideal.comap (Ideal.Quotient.mk J)
      (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc)) =
        J ⊔ dynamicUnipotentIdeal k A c := by
    rw [← map_mk_dynamicUnipotentIdeal J c hc, comap_map_mk_eq_sup, sup_comm]
  have hH : (Ideal.comap (Ideal.Quotient.mk J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc))).IsHopfIdeal k :=
    isHopfIdeal_comap_mk _ _
  have hRed := isReduced_quotient_comap_dynamicParabolicIdeal J c hc
  have key := unipotentRadicalIdealOf_comap_dynamicParabolicIdeal J hJ c hc
  have hH' : (J ⊔ dynamicParabolicIdeal k A c).IsHopfIdeal k := hSsup ▸ hH
  have hRed' : _root_.IsReduced (A ⧸ (J ⊔ dynamicParabolicIdeal k A c)) := hSsup ▸ hRed
  refine ⟨hH', hRed', ?_⟩
  rw [← hUsup, ← key]
  exact unipotentRadicalIdealOf_congr hSsup

end Sup

/-! ### `n U_α n⁻¹ = U_{-α}` -/

section RootConj

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

attribute [local instance] finiteType_quotient

omit [IsDomain (A ⧸ I)] in
/-- `C_{-α} = C_α`. -/
theorem rootLeviIdeal_neg (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I) :
    rootLeviIdeal I hT (-α) = rootLeviIdeal I hT α := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  obtain ⟨hc₁, -, hroot₁, -⟩ := rootLeviCochar_spec I hT (-α)
  obtain ⟨hc₂, -, hroot₂, -⟩ := rootLeviCochar_spec I hT α
  refine (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hT.isTorus _ _ hc₁ hc₂).mpr ?_
  intro β hβ
  rw [hroot₁ β hβ, hroot₂ β hβ]
  constructor
  · rintro ⟨m, n, hm, h⟩
    exact ⟨m, -n, hm, by rw [h]; simp only [zsmul_neg, neg_zsmul]⟩
  · rintro ⟨m, n, hm, h⟩
    exact ⟨m, -n, hm, by rw [h]; simp only [zsmul_neg, neg_zsmul, neg_neg]⟩

/-- The conjugate `n λ n⁻¹` of a cocharacter `λ` through `T` by `n ∈ N_G(T)(k)` with class `w`
goes through `T`, with class `w • [λ]`. -/
theorem exists_cocharConj_cocharLatticeOf (hT : IsMaxTorusIdeal k A I) (n : normalizerPoints k I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    ∃ hσ : CocharFactorsThrough I (cocharConj n.1 c),
      cocharLatticeOf I (cocharConj n.1 c) hσ =
        (QuotientGroup.mk n : WeylGroup k I) • cocharLatticeOf I c hc := by
  obtain ⟨c', hc', hc'eq⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((QuotientGroup.mk n : WeylGroup k I) • cocharLatticeOf I c hc)
  obtain ⟨hσ, hσeq⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I c' c'
    (cocharConj n.1 c) hc' hc' 0 fun t => by
      rw [pow_zero, one_mul, cocharEval_cocharConj,
        cocharEval_eq_conj_of_cocharLatticeOf_eq_smul I hT.isTorus n c c' hc hc' hc'eq]
  refine ⟨hσ, ?_⟩
  rw [hσeq, zero_smul, zero_add, hc'eq]

/-- **`n U_α n⁻¹ = U_{-α}`.** Let `n ∈ N_G(T)(k)` lie in `C_α(k)` and act on `X(T)`
with `n α = -α`. Then conjugation by `n` maps the root subgroup `U_α` onto `U_{-α}`:
`comap conj_n I_{U_α} = I_{U_{-α}}`. -/
theorem comap_conjAlgEquiv_rootSubgroupIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : normalizerPoints k I) (hnJ : KillsIdeal k A (rootLeviIdeal I hT α) n.1)
    (hw : (QuotientGroup.mk n : WeylGroup k I) • α = -α) :
    Ideal.comap (conjAlgEquiv n.1).toRingHom (rootSubgroupIdeal I hT α) =
      rootSubgroupIdeal I hT (-α) := by
  set J := rootLeviIdeal I hT α with hJ
  have hJred : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
    (isReductive_dynamicLevi hred (rootLeviCochar I hT α)).2
  set lam := rootCochar I hT α
  have hlam := rootCochar_factors I hT α
  have hlamJ := cocharFactorsThrough_rootLeviIdeal I hT α hlam
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT n lam hlam
  set σl := cocharConj n.1 lam
  have hσJ := cocharFactorsThrough_rootLeviIdeal I hT α hσ
  -- `n` normalises `C_α`
  have hnN : n.1 ∈ normalizerPoints k J := by
    rw [mem_normalizerPoints_iff]
    intro h hh
    have hn' : n.1 ∈ killSubgroup (k := k) J := (mem_killSubgroup_iff _ _).mpr hnJ
    have hh' : h ∈ killSubgroup (k := k) J := (mem_killSubgroup_iff _ _).mpr hh
    exact ⟨(mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem hn' hh') (inv_mem hn')),
      (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem (inv_mem hn') hh') hn')⟩
  have hJJ : Ideal.comap (conjAlgEquiv n.1).toRingHom J = J :=
    comap_conjAlgEquiv_eq_of_mem_normalizerPoints J hnN
  have hcomap : Ideal.comap (conjAlgEquiv n.1).toRingHom (J ⊔ dynamicParabolicIdeal k A lam) =
      J ⊔ dynamicParabolicIdeal k A σl := by
    rw [comap_conjAlgEquiv_sup, hJJ, dynamicParabolicIdeal_cocharConj]
  obtain ⟨hH₁, hR₁, e₁⟩ := sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf J hJred lam hlamJ
  obtain ⟨hH₂, hR₂, e₂⟩ := sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf J hJred σl hσJ
  have hH₃ : (Ideal.comap (conjAlgEquiv n.1).toRingHom
      (J ⊔ dynamicParabolicIdeal k A lam)).IsHopfIdeal k := hcomap ▸ hH₂
  have hR₃ : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv n.1).toRingHom
      (J ⊔ dynamicParabolicIdeal k A lam)) := hcomap ▸ hR₂
  -- `⟨-α, n λ n⁻¹⟩ = ⟨α, λ⟩ > 0`
  have hpos : 0 < cocharLatticeOf I σl hσ (-α) := by
    rw [hσeq, weylGroup_smul_cocharLattice_apply, ← hw, inv_smul_smul]
    exact rootCochar_pos I hT hα.1
  have hα' : -α ∈ rootSet I hT.isTorus := neg_mem_rootSet I hred hT hα
  calc Ideal.comap (conjAlgEquiv n.1).toRingHom (rootSubgroupIdeal I hT α)
      = Ideal.comap (conjAlgEquiv n.1).toRingHom
          (unipotentRadicalIdealOf (k := k) (J ⊔ dynamicParabolicIdeal k A lam)) := by
        rw [← e₁]; rfl
    _ = unipotentRadicalIdealOf (k := k) (Ideal.comap (conjAlgEquiv n.1).toRingHom
          (J ⊔ dynamicParabolicIdeal k A lam)) :=
        (unipotentRadicalIdealOf_comap_conjAlgEquiv n.1 _).symm
    _ = unipotentRadicalIdealOf (k := k) (J ⊔ dynamicParabolicIdeal k A σl) :=
        unipotentRadicalIdealOf_congr hcomap
    _ = rootLeviIdeal I hT (-α) ⊔ dynamicUnipotentIdeal k A σl := by
        rw [← e₂, rootLeviIdeal_neg]
    _ = rootSubgroupIdeal I hT (-α) :=
        rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα' σl hσ hpos

/-- Points version of `comap_conjAlgEquiv_rootSubgroupIdeal`: `n U_α(k) n⁻¹ ⊆ U_{-α}(k)`. -/
theorem killsIdeal_conj_rootSubgroupIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : normalizerPoints k I) (hnJ : KillsIdeal k A (rootLeviIdeal I hT α) n.1)
    (hw : (QuotientGroup.mk n : WeylGroup k I) • α = -α) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (rootSubgroupIdeal I hT α) x) :
    KillsIdeal k A (rootSubgroupIdeal I hT (-α)) (n.1 * x * n.1⁻¹) := by
  rw [← comap_conjAlgEquiv_rootSubgroupIdeal I hred hT hα n hnJ hw,
    killsIdeal_comap_conjAlgEquiv_iff]
  have e : n.1⁻¹ * (n.1 * x * n.1⁻¹) * n.1 = x := by group
  rwa [e]

/-- **`n x_α(u) n⁻¹ = x_{-α}(c u)`.** For `n` as in
`comap_conjAlgEquiv_rootSubgroupIdeal` there is `c ∈ k`, `c ≠ 0`, with
`n x_α(u) n⁻¹ = x_{-α}(c u)` for all `u ∈ k`. (The map `u ↦ x_{-α}⁻¹(n x_α(u) n⁻¹)` commutes
with the scalings by `α(λ(r)) = r^⟨α,λ⟩` coming from `λ(r) ∈ T(k)` and `n λ(r) n⁻¹`.) -/
theorem exists_conj_rootPt_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : normalizerPoints k I) (hnJ : KillsIdeal k A (rootLeviIdeal I hT α) n.1)
    (hw : (QuotientGroup.mk n : WeylGroup k I) • α = -α) :
    ∃ c : k, c ≠ 0 ∧ ∀ u : k, n.1 * rootPt I hred hT hα u * n.1⁻¹ =
      rootPt I hred hT (neg_mem_rootSet I hred hT hα) (c * u) := by
  have hα' : -α ∈ rootSet I hT.isTorus := neg_mem_rootSet I hred hT hα
  set lam := rootCochar I hT α
  have hlam := rootCochar_factors I hT α
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT n lam hlam
  set σl := cocharConj n.1 lam
  set m := cocharLatticeOf I lam hlam α with hm
  have hmpos : 0 < m := rootCochar_pos I hT hα.1
  have hm' : cocharLatticeOf I σl hσ (-α) = m := by
    rw [hσeq, weylGroup_smul_cocharLattice_apply, ← hw, inv_smul_smul]
  have hU : ∀ u : k, KillsIdeal k A (rootSubgroupIdeal I hT (-α))
      (n.1 * rootPt I hred hT hα u * n.1⁻¹) := fun u =>
    killsIdeal_conj_rootSubgroupIdeal I hred hT hα n hnJ hw (killsIdeal_rootPt I hred hT hα u)
  choose f hf using fun u => exists_rootPt_eq_of_killsIdeal I hred hT hα' (hU u)
  have hhom : ∀ (r : kˣ) (u : k), f ((r : k) ^ m * u) = (r : k) ^ m * f u := by
    intro r u
    apply rootPt_injective I hred hT hα'
    have e1 : rootPt I hred hT hα ((r : k) ^ m * u) =
        cocharEval (k := k) lam r * rootPt I hred hT hα u * (cocharEval (k := k) lam r)⁻¹ := by
      rw [torusPt_mul_rootPt_mul_inv I hred hT hα _ (cocharEval_kills I lam hlam r),
        torusPtChar_cocharEval I lam hlam r α]
    have e2 : cocharEval (k := k) σl r * rootPt I hred hT hα' (f u) *
        (cocharEval (k := k) σl r)⁻¹ = rootPt I hred hT hα' ((r : k) ^ m * f u) := by
      rw [torusPt_mul_rootPt_mul_inv I hred hT hα' _ (cocharEval_kills I σl hσ r),
        torusPtChar_cocharEval I σl hσ r (-α), hm']
    have e3 : cocharEval (k := k) σl r = n.1 * cocharEval (k := k) lam r * n.1⁻¹ :=
      cocharEval_cocharConj _ _ _
    rw [← hf, ← e2, e3, ← hf, e1]
    group
  have hf0 : f 0 = 0 := by
    apply rootPt_injective I hred hT hα'
    rw [← hf, rootPt_zero, rootPt_zero, mul_one, mul_inv_cancel]
  have hf1 : f 1 ≠ 0 := by
    intro h0
    have h1 := hf 1
    rw [h0, rootPt_zero] at h1
    have h2 : rootPt I hred hT hα 1 = rootPt I hred hT hα 0 := by
      rw [rootPt_zero]
      calc rootPt I hred hT hα 1 = n.1⁻¹ * (n.1 * rootPt I hred hT hα 1 * n.1⁻¹) * n.1 := by
            group
        _ = 1 := by rw [h1]; group
    exact one_ne_zero (rootPt_injective I hred hT hα h2)
  refine ⟨f 1, hf1, fun u => ?_⟩
  rw [hf]
  congr 1
  by_cases hu : u = 0
  · rw [hu, hf0, mul_zero]
  · obtain ⟨r, hr⟩ := exists_units_zpow_eq hmpos (Units.mk0 u hu)
    have h := hhom r 1
    rw [hr, Units.val_mk0, mul_one] at h
    rw [h, mul_comm]

/-- **A Weyl element of `C_α` and the root homomorphisms.** For a root `α` there are
`n ∈ N_G(T)(k) ∩ C_α(k)`, representing the reflection `s_α` of `rootDatum` (acting on `X(T)` by
`x ↦ x - ⟨x, α^∨⟩ α`, so `s_α α = -α`), and `c ∈ kˣ` such that `n U_α n⁻¹ = U_{-α}` and
`n x_α(u) n⁻¹ = x_{-α}(c u)` for all `u ∈ k`. -/
theorem exists_weyl_rootPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ n : normalizerPoints k I, KillsIdeal k A (rootLeviIdeal I hT α) n.1 ∧
      (QuotientGroup.mk n : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      (∀ x : CharLattice k I, (QuotientGroup.mk n : WeylGroup k I) • x =
        x - (rootDatum I hred hT (hasReflections I hred hT)).coroot α x • α) ∧
      (QuotientGroup.mk n : WeylGroup k I) • α = -α ∧
      Ideal.comap (conjAlgEquiv n.1).toRingHom (rootSubgroupIdeal I hT α) =
        rootSubgroupIdeal I hT (-α) ∧
      ∃ c : k, c ≠ 0 ∧ ∀ u : k, n.1 * rootPt I hred hT hα u * n.1⁻¹ =
        rootPt I hred hT (neg_mem_rootSet I hred hT hα) (c * u) := by
  obtain ⟨n, hnJ, hs, hsx, hw⟩ := exists_weyl_rootLevi I hred hT hα
  exact ⟨n, hnJ, hs, hsx, hw, comap_conjAlgEquiv_rootSubgroupIdeal I hred hT hα n hnJ hw,
    exists_conj_rootPt_eq I hred hT hα n hnJ hw⟩

end RootConj

end GroupScheme

end AlgebraicGeometry
