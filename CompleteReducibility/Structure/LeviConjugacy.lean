import CompleteReducibility.Structure.Reflections
import CompleteReducibility.Structure.CentralizerE
import CompleteReducibility.Structure.ParabolicsReduced
import CompleteReducibility.RelativeCR

/-!
# Conjugacy of R-Levi subgroups

Let `G = Spec A` be a (possibly non-connected) reductive group over an algebraically closed field
`k`, and `K` any closed subgroup scheme of `G` (not assumed reductive, smooth or connected).

## Main results

* `leviConjugacy_of_isReductive`: `LeviConjugacy k A K` holds. That is, if `λ, ν ∈ Y(K)` and
  `P_λ(k) = P_ν(k)` then there is `u ∈ K(k) ∩ U_λ(k)` with `L_{u·λ} = L_ν`. In the literature
  this is the combination of Bate–Martin–Röhrle, *A geometric approach to complete reducibility*,
  Invent. Math. 161 (2005), Corollary 6.7 (R-Levi subgroups of an R-parabolic subgroup are
  `R_u`-conjugate, applied to `K`), and Bate–Martin–Röhrle–Tange, *Complete reducibility and
  conjugacy classes of tuples in algebraic groups and Lie algebras*, Math. Z. 269 (2011),
  Lemma 3.3(i). **The proof here differs** and does not use either of them (see below).
* `lemma26iiStatement`: Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle is a theorem
  (`Lemma26iiStatement k A K` holds for all `K`).
* `isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive`: the equivalence
  of Lemma 2.6(ii) without the `LeviConjugacy` hypothesis.
* `exists_dynamicUnipotent_dynamicLevi_conj_eq`: the case `K = G`: if `P_λ = P_ν` then some
  `u ∈ U_λ(k)` has `L_{u·λ} = L_ν`.
* `finiteType_of_isReductive`, `isReduced_of_isReductive`: a reductive `Spec A` has `A` of finite
  type and reduced, so these need not be assumed.

## Proof outline

Write `P_λ`, `L_λ`, `U_λ` for the dynamic subgroups of `G` and `J` for the ideal of the identity
component `K°` of (the reduced subgroup of) `K`.

* **S0** (`cocharFactorsThrough_identityComponentIdeal`): every cocharacter of `K` factors through
  `K°`, since `𝔾ₘ` is connected and its image lies in `K`.
* **S1** (`dynamicLeviIdeal_eq_of_dynamicParabolicIdeal_eq`): in a connected reductive group, if
  `μ, ν` are cocharacters through a maximal torus `S` with `P_μ = P_ν`, then `L_μ = L_ν`. By the
  root-sign criteria for `P` and `L` and `Φ = -Φ` (`neg_mem_rootSet`), the roots vanishing on `μ`
  are those non-negative on both `μ` and `-μ`, and so are determined by `P`.
* **S2/S3** (`killsIdeal_levi_of_parabolic_eq`): the same for a reductive group `G` that is not
  connected, and cocharacters through a torus `T`. Here `T ≤ G°`, `G°` is reductive
  (`isReductive_quotient_identityComponentIdeal`, via the stability of `R_u(G°)` under conjugation
  by `G(k)`), so S1 gives `L_μ ∩ G° = L_ν ∩ G°`. Then for `g ∈ L_μ` write `g = l v` with `l ∈ L_ν`,
  `v ∈ U_ν` (`P_ν = L_ν U_ν`). Both `g` and `l` normalise `M = L_μ ∩ G° = L_ν ∩ G°`, hence so does
  `v`; for `m ∈ M` the commutator `[v, m]` lies in `M ∩ U_ν = 1`, so `v` centralises `M`, which
  contains `ν(𝔾ₘ)`, so `v ∈ L_ν ∩ U_ν = 1` (`levi_le_of_commutator`). (No connectedness of `U_ν`
  is needed in this argument.)
* **S4, connected case** (`exists_unipotent_conj_levi_le_maxTorus`): in a connected group `B`,
  `P_{c₁} = P_{c₂}`. Maximal tori `T₁ ≤ L_{c₁}`, `T₂ ≤ L_{c₂}` of `B` are maximal tori of the
  connected group `P_{c₁}`, hence conjugate by some `q ∈ P_{c₁}(k)`. Write `q = u l` with
  `u ∈ U_{c₁}`, `l ∈ L_{c₁}`. Then `L_{u c₁ u⁻¹} = u L_{c₁} u⁻¹ ⊇ u l T₁ l⁻¹ u⁻¹ = T₂`.
* **S4** (`exists_unipotent_conj_levi_eq`): apply this in `B = A ⧸ J = K°` (not reductive), pull
  `u` back to `G`, observe that `u c₁ u⁻¹` and `c₂` then factor through a common torus of `G`
  (`cocharEval_cocharConj`), and conclude with S3.
* `leviConjugacy_of_isReductive` assembles this for `K`, using `K° ≤ K` to produce the point of
  `K` and `K.cocharacter` to translate between `Y(K)` and `Y(G)`.

Reductivity of `G` is essential: for `G = 𝔾ₘ ⋉ 𝔾ₐ`, `K = 𝔾ₘ`, `λ = id`, `ν = 0` one has
`P_λ = P_ν = G` but `L_{u·λ} ≠ L_ν` for every `u ∈ U_λ ∩ K = 1`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Points

variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

lemma killsIdeal_parabolic_iff_mem (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicParabolicIdeal k A c) g ↔
      Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈ dynamicParabolic k A c := by
  rw [killsIdeal_parabolic_iff, mem_dynamicParabolic_mapMulEquiv_iff]

lemma killsIdeal_levi_iff_mem (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicLeviIdeal k A c) g ↔
      Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈ dynamicLevi k A c := by
  rw [killsIdeal_levi_iff, mem_dynamicLevi_mapMulEquiv_iff]

lemma killsIdeal_unipotent_iff_mem (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicUnipotentIdeal k A c) g ↔
      Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈ dynamicUnipotent k A c := by
  rw [killsIdeal_unipotent_iff, mem_dynamicUnipotent_mapMulEquiv_iff]

lemma killsIdeal_levi_of_unipotent_inf {g : WithConv (A →ₐ[k] k)}
    (hl : KillsIdeal k A (dynamicLeviIdeal k A c) g)
    (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) : g = 1 := by
  rw [killsIdeal_levi_iff_mem] at hl
  rw [killsIdeal_unipotent_iff_mem] at hu
  have h := dynamicLevi_inf_dynamicUnipotent k A c
  have : Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈ (⊥ : Subgroup _) := h ▸ ⟨hl, hu⟩
  rw [Subgroup.mem_bot] at this
  exact (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective (this.trans (map_one _).symm)

lemma killsIdeal_unipotent_conj {p u : WithConv (A →ₐ[k] k)}
    (hp : KillsIdeal k A (dynamicParabolicIdeal k A c) p)
    (hu : KillsIdeal k A (dynamicUnipotentIdeal k A c) u) :
    KillsIdeal k A (dynamicUnipotentIdeal k A c) (p * u * p⁻¹) := by
  rw [killsIdeal_parabolic_iff_mem] at hp
  rw [killsIdeal_unipotent_iff_mem] at hu ⊢
  rw [map_mul, map_mul, map_inv]
  exact dynamicUnipotent_normal_in_parabolic k A c hp hu

lemma killsIdeal_parabolic_of_levi {g : WithConv (A →ₐ[k] k)}
    (h : KillsIdeal k A (dynamicLeviIdeal k A c) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  rw [killsIdeal_levi_iff_mem] at h
  rw [killsIdeal_parabolic_iff_mem]
  exact dynamicLevi_le_dynamicParabolic k A c h

lemma killsIdeal_parabolic_of_unipotent {g : WithConv (A →ₐ[k] k)}
    (h : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  rw [killsIdeal_unipotent_iff_mem] at h
  rw [killsIdeal_parabolic_iff_mem]
  exact dynamicUnipotent_le_dynamicParabolic k A c h

/-- `P_G(c)(k) = L_G(c)(k) · U_G(c)(k)`. -/
lemma exists_levi_mul_unipotent {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (dynamicParabolicIdeal k A c) g) :
    ∃ l v : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) l ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c) v ∧ g = l * v := by
  have hg' := (killsIdeal_parabolic_iff_mem c g).mp hg
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  let p : dynamicParabolic k A c := ⟨e g, hg'⟩
  let l₀ := limitRetract k A c p
  refine ⟨e.symm l₀.1, e.symm (l₀.1⁻¹ * e g), ?_, ?_, ?_⟩
  · rw [killsIdeal_levi_iff_mem, MulEquiv.apply_symm_apply]; exact l₀.2
  · rw [killsIdeal_unipotent_iff_mem, MulEquiv.apply_symm_apply, mem_dynamicUnipotent_iff]
    have hl : l₀.1 ∈ dynamicParabolic k A c := dynamicLevi_le_dynamicParabolic k A c l₀.2
    refine ⟨mul_mem (inv_mem hl) hg', ?_⟩
    have h1 : (⟨l₀.1⁻¹ * e g, mul_mem (inv_mem hl) hg'⟩ : dynamicParabolic k A c) =
        (⟨l₀.1, hl⟩ : dynamicParabolic k A c)⁻¹ * p := rfl
    rw [h1, map_mul, map_inv]
    have h2 := congrArg Subtype.val (limitRetract_of_mem_levi k A c l₀)
    change limitMap k A c ⟨l₀.1, _⟩ = l₀.1 at h2
    have h3 : limitMap k A c p = l₀.1 := rfl
    rw [h2, h3, inv_mul_cancel]
  · apply e.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, mul_inv_cancel_left]

end Points


/-- The commutator argument of Step S3, in an abstract group. -/
lemma levi_le_of_commutator {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    (Lμ Lν Uν P : Subgroup Γ) (Z : Set Γ)
    (hLνP : Lν ≤ P)
    (hUnorm : ∀ p ∈ P, ∀ u ∈ Uν, p * u * p⁻¹ ∈ Uν)
    (hLU : ∀ x ∈ Lν, x ∈ Uν → x = 1)
    (hdec : ∀ g ∈ P, ∃ l ∈ Lν, ∃ v ∈ Uν, g = l * v)
    (hLμP : Lμ ≤ P)
    (hM : ∀ x, x ∈ Lμ → x ∈ N → x ∈ Lν) (hM' : ∀ x, x ∈ Lν → x ∈ N → x ∈ Lμ)
    (hZL : Z ⊆ Lν) (hZN : Z ⊆ N)
    (hcent : ∀ v : Γ, (∀ z ∈ Z, v * z = z * v) → v ∈ Lν) :
    Lμ ≤ Lν := by
  intro g hg
  obtain ⟨l, hl, v, hv, rfl⟩ := hdec g (hLμP hg)
  have hvLν : v ∈ Lν := by
    -- `v` normalises `M = Lν ⊓ N`
    have hnorm : ∀ m, m ∈ Lν → m ∈ N → v * m * v⁻¹ ∈ Lν ∧ v * m * v⁻¹ ∈ N := by
      intro m hmL hmN
      have h1 : (l * v) * m * (l * v)⁻¹ ∈ Lμ := by
        refine mul_mem (mul_mem hg (hM' m hmL hmN)) (inv_mem hg)
      have h2 : (l * v) * m * (l * v)⁻¹ ∈ N := Subgroup.Normal.conj_mem m hmN _
      have h3 := hM _ h1 h2
      have h4 : v * m * v⁻¹ = l⁻¹ * ((l * v) * m * (l * v)⁻¹) * l := by group
      rw [h4]
      have h5 : l⁻¹ * ((l * v) * m * (l * v)⁻¹) * l ∈ N := by
        have := Subgroup.Normal.conj_mem _ h2 l⁻¹
        simpa using this
      exact ⟨mul_mem (mul_mem (inv_mem hl) h3) hl, h5⟩
    refine hcent v fun z hz => ?_
    obtain ⟨hmL, hmN⟩ := hnorm z (hZL hz) (hZN hz)
    have hU : v * z * v⁻¹ * z⁻¹ ∈ Uν := by
      have : v * z * v⁻¹ * z⁻¹ = v * (z * v⁻¹ * z⁻¹) := by group
      rw [this]
      exact mul_mem hv (hUnorm z (hLνP (hZL hz)) v⁻¹ (inv_mem hv))
    have hM1 : v * z * v⁻¹ * z⁻¹ ∈ Lν := mul_mem hmL (inv_mem (hZL hz))
    have := hLU _ hM1 hU
    calc v * z = (v * z * v⁻¹ * z⁻¹) * z * v := by group
      _ = z * v := by rw [this]; group
  have := hLU v hvLν hv
  rw [this, mul_one]; exact hl


section Roots

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Step S1.** -/
theorem dynamicLeviIdeal_eq_of_dynamicParabolicIdeal_eq
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (c c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hc' : CocharFactorsThrough I c')
    (hP : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A c') :
    dynamicLeviIdeal k A c = dynamicLeviIdeal k A c' := by
  have := hT.isHopfIdeal
  have := hT.isDomain
  rw [dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hT.isTorus c c' hc hc']
  have h := (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I hT.isTorus c c' hc hc').mp hP
  intro α hα
  have h1 := h α hα
  have h2 := h (-α) (neg_mem_rootSet I hred hT hα)
  rw [map_neg, map_neg] at h2
  constructor
  · intro h0
    have a1 : 0 ≤ cocharLatticeOf I c hc α := h0.symm.le
    have a2 : 0 ≤ -cocharLatticeOf I c hc α := by rw [h0]; simp
    have b1 := h1.mp a1
    have b2 := h2.mp a2
    omega
  · intro h0
    have a1 : 0 ≤ cocharLatticeOf I c' hc' α := h0.symm.le
    have a2 : 0 ≤ -cocharLatticeOf I c' hc' α := by rw [h0]; simp
    have b1 := h1.mpr a1
    have b2 := h2.mpr a2
    omega

end Roots

section IdentityComponentReductive

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

/-- **The identity component of a reductive group is reductive.** -/
theorem isReductive_quotient_identityComponentIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧(A ⧸ identityComponentIdeal k A)).asOver (Spec ↧k)) := by
  set J₀ := identityComponentIdeal k A with hJ₀
  rw [isReductive_iff_unipotentRadical_trivial] at hred ⊢
  obtain ⟨hdom, hnorm, hunip, -⟩ := unipotentRadical_spec (k := k) (A := A ⧸ J₀)
  obtain ⟨-, -, -, hmax⟩ := unipotentRadical_spec (k := k) (A := A)
  set R := unipotentRadicalIdeal k (A ⧸ J₀) with hR
  obtain ⟨hhopf, e, he⟩ := comap_mk_hopfIdeal_properties (k := k) J₀ R
  have hdomI : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk J₀) R) :=
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
  have hV_unip' : IsUnipotent k ((Spec ↧((A ⧸ J₀) ⧸ R)).asOver (Spec ↧k)) := hunip
  have hunipI : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A
      (Ideal.comap (Ideal.Quotient.mk J₀) R)).carrier := by
    have : IsClosedImmersion (ofBialgHom e.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ e.symm.surjective
    have hW : IsUnipotent k ((Spec ↧(A ⧸ Ideal.comap (Ideal.Quotient.mk J₀) R)).asOver
        (Spec ↧k)) := isUnipotent_of_closedImmersion (ofBialgHom e.symm.toBialgHom) hV_unip'
    exact hW
  have hJR : J₀ ≤ Ideal.comap (Ideal.Quotient.mk J₀) R := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact R.zero_mem
  have hnormI : (ClosedSubgroupScheme.ofHopfIdeal k A
      (Ideal.comap (Ideal.Quotient.mk J₀) R)).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    have hxJ : KillsIdeal k A J₀ x := fun a ha => hx a (hJR ha)
    obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq J₀ hxJ
    have hx₀ : KillsIdeal k (A ⧸ J₀) R x₀ := by
      intro r hr
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact hx a (by rwa [Ideal.mem_comap])
    let φ : A →ₐc[k] (A ⧸ J₀) :=
      (Bialgebra.Quotient.mkBialgHom (R := k) J₀).comp (conjBialgEquiv g : A →ₐc[k] A)
    have hφs : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp (conjBialgEquiv g).surjective
    have hker : RingHom.ker φ.toAlgHom.toRingHom = J₀ := by
      ext a
      change Ideal.Quotient.mk J₀ (conjAlgEquiv g a) = 0 ↔ a ∈ J₀
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact SetLike.ext_iff.mp (comap_conjAlgEquiv_identityComponentIdeal k A g) a
    let ε := quotBialgEquivOfKerEq φ hφs J₀ hker
    have h1 := killsIdeal_unipotentRadicalIdeal_pullPts ε hx₀
    intro a ha
    have h2 := h1 (Ideal.Quotient.mk J₀ a) (by rwa [Ideal.mem_comap] at ha)
    have h3 : (pullPts (ε : (A ⧸ J₀) →ₐc[k] (A ⧸ J₀)) k x₀).ofConv (Ideal.Quotient.mk J₀ a) =
        (g * kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J₀) x₀ * g⁻¹).ofConv a := by
      have h4 := AlgHom.congr_fun (comp_conjAlgEquiv
        (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J₀) x₀) g) a
      rw [← h4]
      rfl
    rw [← h3]; exact h2
  have hle := hmax _ hdomI hnormI hunipI
  have h5 := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp hle
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one R a ha
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ unipotentRadicalIdeal k A := by
      rw [hred]
      change Coalgebra.counit (R := k) a = 0
      exact hz
    exact h5 ha

end IdentityComponentReductive

/-! ### Identity component: auxiliary lemmas -/

section IdentityComponentAux

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- A prime Hopf ideal contains the ideal of the identity component. -/
lemma identityComponentIdeal_le_of_isPrime (p : Ideal A) [p.IsPrime] [p.IsHopfIdeal k] :
    identityComponentIdeal k A ≤ p := by
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ p)
  have hqk : q ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := fun a ha =>
    killsIdeal_one p a (hqp ha)
  rw [← eq_identityComponentIdeal_of_mem_minimalPrimes k A hq hqk]
  exact hqp

/-- The `k`-points of `G°` form a normal subgroup of `G(k)`. -/
lemma killsIdeal_identityComponentIdeal_conj (g : WithConv (A →ₐ[k] k))
    {x : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A (identityComponentIdeal k A) x) :
    KillsIdeal k A (identityComponentIdeal k A) (g * x * g⁻¹) := by
  intro a ha
  have h := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
  change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h
  rw [← h]
  apply hx
  have := SetLike.ext_iff.mp (comap_conjAlgEquiv_identityComponentIdeal k A g) a
  exact this.mpr ha

/-- `G°(k)` as a normal subgroup of `G(k)`. -/
noncomputable def identityPoints : Subgroup (WithConv (A →ₐ[k] k)) :=
  killSubgroup (k := k) (identityComponentIdeal k A)

instance normal_identityPoints : (identityPoints (k := k) (A := A)).Normal where
  conj_mem x hx g := by
    rw [identityPoints, mem_killSubgroup_iff] at hx ⊢
    exact killsIdeal_identityComponentIdeal_conj g hx

lemma mem_identityPoints_iff (g : WithConv (A →ₐ[k] k)) :
    g ∈ identityPoints (k := k) (A := A) ↔ KillsIdeal k A (identityComponentIdeal k A) g :=
  mem_killSubgroup_iff _ g

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma killsIdeal_map_mk_iff_pull (J K : Ideal A) [J.IsHopfIdeal k]
    (x₀ : WithConv ((A ⧸ J) →ₐ[k] k)) :
    KillsIdeal k (A ⧸ J) (K.map (Ideal.Quotient.mk J)) x₀ ↔
      KillsIdeal k A K (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x₀) := by
  constructor
  · intro h a ha
    exact h _ (Ideal.mem_map_of_mem _ ha)
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    exact h a ha

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `P_H(c) = H ∩ P_G(c)` as schemes, for a cocharacter `c` of the closed subgroup
`H = Spec (A ⧸ J)`. -/
lemma map_mk_dynamicParabolicIdeal (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    Ideal.map (Ideal.Quotient.mk J) (dynamicParabolicIdeal k A c) =
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc) := by
  unfold dynamicParabolicIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, n, hn, rfl⟩, rfl⟩
    exact ⟨Ideal.Quotient.mk J a, n, hn, (dynCoeff_cocharRestrict J c hc n a).symm⟩
  · rintro ⟨y, n, hn, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, ⟨a, n, hn, rfl⟩, (dynCoeff_cocharRestrict J c hc n a).symm⟩

end IdentityComponentAux


/-! ### Step S3: equality of R-Levi subgroups in a common torus -/

section S3

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
lemma cocharFactorsThrough_cocharRestrict {J I : Ideal A} [J.IsHopfIdeal k]
    (S : Ideal (A ⧸ J)) (hSI : ∀ a : A, Ideal.Quotient.mk J a ∈ S → a ∈ I)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c)
    (hcJ : CocharFactorsThrough J c) :
    CocharFactorsThrough (k := k) (A := A ⧸ J) S (cocharRestrict J c hcJ) := by
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (cocharAlg_cocharRestrict J c hcJ a).trans (hc a (hSI a hz))

/-- **Step S3.** Let `G = Spec A` be reductive (not necessarily connected), `T` a torus of `G`,
and `c₁, c₂` cocharacters factoring through `T` with `P_c₁(k) = P_c₂(k)`. Then `L_c₁(k) ≤ L_c₂(k)`. -/
theorem killsIdeal_levi_of_parabolic_eq
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsTorusIdeal k A I)
    (c₁ c₂ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc₁ : CocharFactorsThrough I c₁) (hc₂ : CocharFactorsThrough I c₂)
    (hP : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A c₁) g ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c₂) g) :
    ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c₁) g →
      KillsIdeal k A (dynamicLeviIdeal k A c₂) g := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hIprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hT.isDomain
  set J₀ := identityComponentIdeal k A with hJ₀
  have hJ₀I : J₀ ≤ I := identityComponentIdeal_le_of_isPrime I
  have hredB := isReductive_quotient_identityComponentIdeal hred
  have hI' : IsTorusIdeal k (A ⧸ J₀) (I.map (Ideal.Quotient.mk J₀)) := hT.map_mk J₀ hJ₀I
  have _ := hI'.isHopfIdeal
  have _ := hI'.isDomain
  obtain ⟨S, hSh, hSd, hSt, hSle, hSmax⟩ := exists_maximalTorus_le _ hI'.isTorus
  have hS : IsMaxTorusIdeal k (A ⧸ J₀) S := (isMaxTorusIdeal_iff S).mpr ⟨hSt, hSmax⟩
  have hSI : ∀ a : A, Ideal.Quotient.mk J₀ a ∈ S → a ∈ I := fun a ha => by
    have h1 := comap_map_mk_of_le hJ₀I
    rw [← h1]
    exact hSle ha
  have hc₁J : CocharFactorsThrough J₀ c₁ := fun a ha => hc₁ a (hJ₀I ha)
  have hc₂J : CocharFactorsThrough J₀ c₂ := fun a ha => hc₂ a (hJ₀I ha)
  have hc₁S := cocharFactorsThrough_cocharRestrict S hSI hc₁ hc₁J
  have hc₂S := cocharFactorsThrough_cocharRestrict S hSI hc₂ hc₂J
  -- parabolic ideals agree in `G°`
  have hPkey : ∀ y, KillsIdeal k (A ⧸ J₀) (dynamicParabolicIdeal k (A ⧸ J₀) (cocharRestrict J₀ c₁ hc₁J)) y ↔
      KillsIdeal k (A ⧸ J₀) (dynamicParabolicIdeal k (A ⧸ J₀) (cocharRestrict J₀ c₂ hc₂J)) y := fun y => by
    rw [← map_mk_dynamicParabolicIdeal J₀ c₁ hc₁J, ← map_mk_dynamicParabolicIdeal J₀ c₂ hc₂J,
      killsIdeal_map_mk_iff_pull, killsIdeal_map_mk_iff_pull]
    exact hP _
  have _ : _root_.IsReduced (A ⧸ J₀) := inferInstance
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J₀) (cocharRestrict J₀ c₁ hc₁J)
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J₀) (cocharRestrict J₀ c₂ hc₂J)
  have hPB : dynamicParabolicIdeal k (A ⧸ J₀) (cocharRestrict J₀ c₁ hc₁J) =
      dynamicParabolicIdeal k (A ⧸ J₀) (cocharRestrict J₀ c₂ hc₂J) :=
    le_antisymm
      (le_of_forall_killsIdeal (k := k) _ _ fun y hy => (hPkey y).mpr hy)
      (le_of_forall_killsIdeal (k := k) _ _ fun y hy => (hPkey y).mp hy)
  have hLB := dynamicLeviIdeal_eq_of_dynamicParabolicIdeal_eq hredB hS _ _ hc₁S hc₂S hPB
  -- Levi points agree in `G°`
  have hLkey : ∀ x, KillsIdeal k A J₀ x → (KillsIdeal k A (dynamicLeviIdeal k A c₁) x ↔
      KillsIdeal k A (dynamicLeviIdeal k A c₂) x) := fun x hx => by
    obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq J₀ hx
    rw [← killsIdeal_map_mk_iff_pull, ← killsIdeal_map_mk_iff_pull,
      map_mk_dynamicLeviIdeal J₀ c₁ hc₁J, map_mk_dynamicLeviIdeal J₀ c₂ hc₂J, hLB]
  -- the commutator argument
  have hcomm := levi_le_of_commutator (identityPoints (k := k) (A := A))
    (killSubgroup (k := k) (dynamicLeviIdeal k A c₁))
    (killSubgroup (k := k) (dynamicLeviIdeal k A c₂))
    (killSubgroup (k := k) (dynamicUnipotentIdeal k A c₂))
    (killSubgroup (k := k) (dynamicParabolicIdeal k A c₂))
    (Set.range (cocharEval (k := k) c₂))
    (fun x hx => by
      rw [mem_killSubgroup_iff] at hx ⊢; exact killsIdeal_parabolic_of_levi c₂ hx)
    (fun p hp u hu => by
      rw [mem_killSubgroup_iff] at hp hu ⊢; exact killsIdeal_unipotent_conj c₂ hp hu)
    (fun x hx hu => by
      rw [mem_killSubgroup_iff] at hx hu; exact killsIdeal_levi_of_unipotent_inf c₂ hx hu)
    (fun g hg => by
      rw [mem_killSubgroup_iff] at hg
      obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent c₂ hg
      exact ⟨l, (mem_killSubgroup_iff _ _).mpr hl, v, (mem_killSubgroup_iff _ _).mpr hv, rfl⟩)
    (fun x hx => by
      rw [mem_killSubgroup_iff] at hx ⊢
      exact (hP x).mp (killsIdeal_parabolic_of_levi c₁ hx))
    (fun x hx hxN => by
      rw [mem_killSubgroup_iff] at hx ⊢
      rw [mem_identityPoints_iff] at hxN
      exact (hLkey x hxN).mp hx)
    (fun x hx hxN => by
      rw [mem_killSubgroup_iff] at hx ⊢
      rw [mem_identityPoints_iff] at hxN
      exact (hLkey x hxN).mpr hx)
    (by
      rintro _ ⟨lam, rfl⟩
      rw [SetLike.mem_coe, mem_killSubgroup_iff, killsIdeal_levi_iff]
      exact mem_leviSubgroup_cocharEval c₂ lam)
    (by
      rintro _ ⟨lam, rfl⟩
      rw [SetLike.mem_coe, mem_identityPoints_iff]
      exact fun a ha => ((cocharFactorsThrough_iff_forall_cocharEval I c₂).mp hc₂ lam) a (hJ₀I ha))
    (fun v hv => by
      rw [mem_killSubgroup_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
      intro lam
      exact (hv _ ⟨lam, rfl⟩).symm)
  intro g hg
  exact (mem_killSubgroup_iff _ g).mp (hcomm ((mem_killSubgroup_iff _ g).mpr hg))

end S3


/-! ### Evaluation of conjugate cocharacters -/

section CocharEvalConj

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

lemma convPost_laurentEvalT_cocharT (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    convPost k A (laurentEvalT (k := k) k lam) (cocharT k k c) = cocharEval (k := k) c lam := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  rw [convPost_ofConv_apply]
  change laurentEvalT (k := k) k lam (laurentMap k (Algebra.ofId k k) (cocharAlg k c x)) =
    laurentEvalT (k := k) k lam (cocharAlg k c x)
  generalize cocharAlg k c x = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single n r =>
    change laurentEvalT (k := k) k lam
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k k) (AddMonoidAlgebra.single n r)) = _
    rw [AddMonoidAlgebra.mapAlgHom_single]; rfl

/-- The comorphism of the conjugate cocharacter `g c g⁻¹`. -/
lemma cocharT_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharT k k (cocharConj g c) =
      convPost k A (laurentConst k k) g * cocharT k k c *
        (convPost k A (laurentConst k k) g)⁻¹ := by
  apply (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)).injective
  have hg_proj : gmProjPointsHom k A (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) =
      CartesianMonoidalCategory.toUnit (Gm k) ≫ ((baseSpecIsoUnit k).inv ≫
        (Spec.mapMulEquiv (R := k) (S := A) (T := k) g :
          Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) := by
    ext1
    change (Gm k).hom ≫ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g).left =
      (Gm k).hom ≫ (𝟙 (Spec ↧k) ≫ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g).left)
    congr 1
  have hc_conj : (cocharConj g c).hom =
      gmProjPointsHom k A (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) * c.hom *
        (gmProjPointsHom k A (Spec.mapMulEquiv (R := k) (S := A) (T := k) g))⁻¹ := by
    change c.hom ≫ conjBy ((baseSpecIsoUnit k).inv ≫
      (Spec.mapMulEquiv (R := k) (S := A) (T := k) g :
        Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) = _
    rw [comp_conjBy, hg_proj]
  rw [cocharT_self, mapMulEquiv_cocharAlg, hc_conj, map_mul, map_mul, map_inv,
    cocharT_self, mapMulEquiv_cocharAlg, ← gmProjPointsHom_specMap']

/-- `(g c g⁻¹)(lam) = g c(lam) g⁻¹`. -/
lemma cocharEval_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    cocharEval (k := k) (cocharConj g c) lam = g * cocharEval (k := k) c lam * g⁻¹ := by
  rw [← convPost_laurentEvalT_cocharT, cocharT_cocharConj, map_mul, map_mul, map_inv,
    convPost_laurentEvalT_laurentConst, convPost_laurentEvalT_cocharT]

end CocharEvalConj


/-! ### Step S4 in a connected group: R-Levi subgroups of `P_c` lie in a common maximal torus
after conjugating by `U_c` -/

section S4

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]

attribute [local instance] finiteType_quotient

/-- **Step S4, connected case.** Let `B` be a connected group and `c₁, c₂` cocharacters with
`P_{c₁} = P_{c₂}`. Then there is `u ∈ U_{c₁}(k)` and a maximal torus `T` of `B` containing
`L_{u c₁ u⁻¹}` and `L_{c₂}`. (BMR, Cor. 6.5 and the conjugacy of maximal tori in `P_{c₁}`.) -/
theorem exists_unipotent_conj_levi_le_maxTorus
    (c₁ c₂ : Cocharacter k ((Spec ↧B).asOver (Spec ↧k)))
    (hP : dynamicParabolicIdeal k B c₁ = dynamicParabolicIdeal k B c₂) :
    ∃ u : WithConv (B →ₐ[k] k), KillsIdeal k B (dynamicUnipotentIdeal k B c₁) u ∧
      ∃ I : Ideal B, IsMaxTorusIdeal k B I ∧
        dynamicLeviIdeal k B (cocharConj u c₁) ≤ I ∧ dynamicLeviIdeal k B c₂ ≤ I := by
  obtain ⟨I₁, hI₁, hL₁⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le c₁
  obtain ⟨I₂, hI₂, hL₂⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le c₂
  set IP := dynamicParabolicIdeal k B c₁ with hIP
  have hIP₁ : IP ≤ I₁ := (dynamicParabolicIdeal_le_dynamicLeviIdeal k B c₁).trans hL₁
  have hIP₂ : IP ≤ I₂ := by
    rw [hP]; exact (dynamicParabolicIdeal_le_dynamicLeviIdeal k B c₂).trans hL₂
  have _ : IsDomain (B ⧸ IP) := isDomain_dynamicParabolic c₁
  have hT₁ := hI₁.map_mk IP hIP₁
  have hT₂ := hI₂.map_mk IP hIP₂
  have _ := hT₁.isHopfIdeal
  have _ := hT₁.isDomain
  have _ := hT₂.isHopfIdeal
  have _ := hT₂.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate _ hT₁.isTorus hT₁.forall_eq _ hT₂.isTorus hT₂.forall_eq
  -- `g x g⁻¹ ∈ T₁` for `x ∈ T₂`
  have hconj : ∀ x : WithConv ((B ⧸ IP) →ₐ[k] k),
      KillsIdeal k (B ⧸ IP) (I₂.map (Ideal.Quotient.mk IP)) x →
      KillsIdeal k (B ⧸ IP) (I₁.map (Ideal.Quotient.mk IP)) (g * x * g⁻¹) := by
    intro x hx a ha
    have h := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
    change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h
    rw [← h]
    apply hx
    rw [← hg] at ha
    exact ha
  let q : WithConv (B →ₐ[k] k) :=
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) g⁻¹
  have hqP : KillsIdeal k B IP q := killsIdeal_kPointsPullHom_mk IP _
  obtain ⟨l, v, hl, hv, hqlv⟩ := exists_levi_mul_unipotent c₁
    ((killsIdeal_parabolic_iff_mem c₁ q).mpr ((killsIdeal_parabolic_iff_mem c₁ q).mp hqP))
  refine ⟨l * v * l⁻¹, ?_, I₂, hI₂, ?_, hL₂⟩
  · exact killsIdeal_unipotent_conj c₁ (killsIdeal_parabolic_of_levi c₁ hl) hv
  · have _ : IsDomain (B ⧸ I₂) := hI₂.isDomain
    refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
    rw [killsIdeal_dynamicLeviIdeal_cocharConj_iff]
    have hxIP : KillsIdeal k B IP x := fun a ha => hx a (hIP₂ ha)
    obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq IP hxIP
    have hx₀ : KillsIdeal k (B ⧸ IP) (I₂.map (Ideal.Quotient.mk IP)) x₀ :=
      (killsIdeal_map_mk_iff_pull IP I₂ x₀).mpr hx
    have h2 := (killsIdeal_map_mk_iff_pull IP I₁ _).mp (hconj x₀ hx₀)
    have hq1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) (g * x₀ * g⁻¹) =
        q⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) x₀ * q := by
      simp only [q, map_mul, map_inv, inv_inv]
    rw [hq1] at h2
    have h3 : KillsIdeal k B (dynamicLeviIdeal k B c₁)
        (q⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) x₀ * q) :=
      fun a ha => h2 a (hL₁ ha)
    have hu : (l * v * l⁻¹)⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) x₀ *
        (l * v * l⁻¹) = l * (q⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) x₀ * q) * l⁻¹ := by
      rw [hqlv]; group
    rw [hu]
    have hl' : l ∈ killSubgroup (k := k) (dynamicLeviIdeal k B c₁) := (mem_killSubgroup_iff _ _).mpr hl
    have h4 : q⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) IP) x₀ * q ∈
        killSubgroup (k := k) (dynamicLeviIdeal k B c₁) := (mem_killSubgroup_iff _ _).mpr h3
    exact (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem hl' h4) (inv_mem hl'))

end S4


/-! ### Step S4 in a reductive group, for cocharacters of a connected closed subgroup -/

section Core

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
lemma kPointsPullHom_cocharEval_cocharRestrict (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) (lam : kˣ) :
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
      (cocharEval (k := k) (cocharRestrict J c hc) lam) = cocharEval (k := k) c lam := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentEvalT (k := k) k lam (cocharAlg k (cocharRestrict J c hc) (Ideal.Quotient.mk J a)) =
    laurentEvalT (k := k) k lam (cocharAlg k c a)
  rw [cocharAlg_cocharRestrict]

/-- **Step S4.** Let `G = Spec A` be reductive and `J` a prime Hopf ideal of `A` (so `Spec (A ⧸ J)`
is a connected closed subgroup `H` of `G`). If `c₁, c₂` are cocharacters of `G` factoring through
`H` with `P_{c₁}(k) = P_{c₂}(k)`, then there is `u ∈ U_{c₁}(k) ∩ H(k)` with
`L_{u c₁ u⁻¹}(k) = L_{c₂}(k)`. -/
theorem exists_unipotent_conj_levi_eq
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (c₁ c₂ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (h₁ : CocharFactorsThrough J c₁) (h₂ : CocharFactorsThrough J c₂)
    (hP : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A c₁) g ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c₂) g) :
    ∃ u : WithConv (A →ₐ[k] k), KillsIdeal k A J u ∧
      KillsIdeal k A (dynamicUnipotentIdeal k A c₁) u ∧
      ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A (cocharConj u c₁)) x ↔
        KillsIdeal k A (dynamicLeviIdeal k A c₂) x := by
  have _ : _root_.IsReduced (A ⧸ J) := inferInstance
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J) (cocharRestrict J c₁ h₁)
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J) (cocharRestrict J c₂ h₂)
  have hPkey : ∀ y, KillsIdeal k (A ⧸ J) (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c₁ h₁)) y ↔
      KillsIdeal k (A ⧸ J) (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c₂ h₂)) y := fun y => by
    rw [← map_mk_dynamicParabolicIdeal J c₁ h₁, ← map_mk_dynamicParabolicIdeal J c₂ h₂,
      killsIdeal_map_mk_iff_pull, killsIdeal_map_mk_iff_pull]
    exact hP _
  have hPB : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c₁ h₁) =
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c₂ h₂) :=
    le_antisymm
      (le_of_forall_killsIdeal (k := k) _ _ fun y hy => (hPkey y).mpr hy)
      (le_of_forall_killsIdeal (k := k) _ _ fun y hy => (hPkey y).mp hy)
  obtain ⟨uB, huB, I, hI, hL₁, hL₂⟩ :=
    exists_unipotent_conj_levi_le_maxTorus (k := k) (B := A ⧸ J) (cocharRestrict J c₁ h₁)
      (cocharRestrict J c₂ h₂) hPB
  have _ := hI.isHopfIdeal
  have _ := hI.isDomain
  set u : WithConv (A →ₐ[k] k) :=
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) uB with hu
  have hTA : IsTorusIdeal k A (I.comap (Ideal.Quotient.mk J)) := hI.toIsTorusIdeal.comap_mk J
  have hc₂I : CocharFactorsThrough (I.comap (Ideal.Quotient.mk J)) c₂ := fun a ha => by
    have h := cocharFactorsThrough_of_dynamicLeviIdeal_le _ hI hL₂ _ ha
    rwa [cocharAlg_cocharRestrict] at h
  have hμI : CocharFactorsThrough (I.comap (Ideal.Quotient.mk J)) (cocharConj u c₁) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro lam a ha
    have hf := (cocharFactorsThrough_iff_forall_cocharEval I _).mp
      (cocharFactorsThrough_of_dynamicLeviIdeal_le _ hI hL₁) lam
    have h2 := hf (Ideal.Quotient.mk J a) ((Ideal.mem_comap).mp ha)
    rw [cocharEval_cocharConj] at h2 ⊢
    have h3 : (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
        (uB * cocharEval (k := k) (cocharRestrict J c₁ h₁) lam * uB⁻¹)).ofConv a = 0 := h2
    rw [map_mul, map_mul, map_inv, kPointsPullHom_cocharEval_cocharRestrict] at h3
    exact h3
  have hUu : KillsIdeal k A (dynamicUnipotentIdeal k A c₁) u := by
    intro a ha
    have h := dynamicUnipotentIdeal_le_comap_cocharRestrict J c₁ h₁ ha
    exact huB _ (Ideal.mem_comap.mp h)
  have hPu : u ∈ killSubgroup (k := k) (dynamicParabolicIdeal k A c₁) :=
    (mem_killSubgroup_iff _ _).mpr (killsIdeal_parabolic_of_unipotent c₁ hUu)
  have hPμ : ∀ x, KillsIdeal k A (dynamicParabolicIdeal k A (cocharConj u c₁)) x ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c₂) x := fun x => by
    rw [killsIdeal_dynamicParabolicIdeal_cocharConj_iff, ← hP, ← mem_killSubgroup_iff,
      ← mem_killSubgroup_iff]
    constructor
    · intro h
      have := mul_mem (mul_mem hPu h) (inv_mem hPu)
      simpa [mul_assoc] using this
    · intro h
      exact mul_mem (mul_mem (inv_mem hPu) h) hPu
  refine ⟨u, killsIdeal_kPointsPullHom_mk J uB, hUu, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact killsIdeal_levi_of_parabolic_eq hred hTA (cocharConj u c₁) c₂ hμI hc₂I hPμ x hx
  · exact killsIdeal_levi_of_parabolic_eq hred hTA c₂ (cocharConj u c₁) hc₂I hμI
      (fun g => (hPμ g).symm) x hx

end Core


section Bridge

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The `k`-point `c(lam)` of `G`, for a cocharacter `c` of a closed subgroup `K`, lies in `K`. -/
lemma mapMulEquiv_cocharEval_mem (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (c : Cocharacter k K.carrier) (lam : kˣ) :
    Spec.mapMulEquiv (R := k) (S := A) (T := k)
      (cocharEval (k := k) (K.cocharacter k c) lam) ∈ K.pointsSubgroup (baseSpec k) := by
  let s : baseSpec k ⟶ Gm k :=
    Over.homMk (Spec.map (CommRingCat.ofHom (laurentEvalT (k := k) k lam).toRingHom)) (by
      change Spec.map (CommRingCat.ofHom (laurentEvalT (k := k) k lam).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (GmHopf k))) =
          Spec.map (CommRingCat.ofHom (algebraMap k k))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact (laurentEvalT (k := k) k lam).commutes r)
  have h2 : Spec.mapMulEquiv (R := k) (S := A) (T := k)
      (cocharEval (k := k) (K.cocharacter k c) lam) =
      mapPoints ((Spec ↧A).asOver (Spec ↧k)) s
        (Spec.mapMulEquiv (R := k) (S := A) (T := GmHopf k)
          (WithConv.toConv (cocharAlg k (K.cocharacter k c)))) :=
    (specMapMulEquiv_mapPoints k A (laurentEvalT (k := k) k lam) (cocharAlg k (K.cocharacter k c))).symm
  refine ⟨mapPoints K.carrier s c.hom, ?_⟩
  rw [h2, mapMulEquiv_cocharAlg]
  change (s ≫ c.hom) ≫ K.incl = s ≫ (K.cocharacter k c).hom
  rw [Category.assoc]
  rfl


section ConnComp

variable [IsAlgClosed k] [Algebra.FiniteType k A]

attribute [local instance] finiteType_quotient

/-- A cocharacter of a closed subgroup `K` factors through `K°`. -/
lemma cocharFactorsThrough_identityComponentIdeal
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (c : Cocharacter k K.carrier) :
    CocharFactorsThrough (K.identityComponentIdeal k A) (K.cocharacter k c) := by
  set Γ' : Subgroup (WithConv (A →ₐ[k] k)) := (K.pointsSubgroup (baseSpec k)).comap
    (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom with hΓ'
  set V := vanishingIdeal k A Γ' with hV
  have hVc : CocharFactorsThrough V (K.cocharacter k c) := by
    intro a ha
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => ?_
    exact (mem_vanishingIdeal_iff k A Γ' a).mp ha (cocharEval (k := k) (K.cocharacter k c) lam)
      (mapMulEquiv_cocharEval_mem K c lam)
  have _ : IsDomain (GmHopf k) := inferInstance
  let f := cocharQuot V (K.cocharacter k c) hVc
  have hp : (RingHom.ker f.toAlgHom.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hle := identityComponentIdeal_le_of_isPrime (k := k) (A := A ⧸ V)
    (RingHom.ker f.toAlgHom.toRingHom)
  intro a ha
  have h1 : Ideal.Quotient.mk V a ∈ identityComponentIdeal k (A ⧸ V) := ha
  have h2 := hle h1
  have h3 : f (Ideal.Quotient.mk V a) = 0 := h2
  rw [cocharQuot_mk] at h3
  exact h3

end ConnComp

end Bridge


/-! ### Conjugacy of R-Levi subgroups -/

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- A reductive group `Spec A` over a field is of finite type. -/
theorem finiteType_of_isReductive (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    Algebra.FiniteType k A := by
  have := hred.smooth
  exact algebraFiniteType_of_iso_spec (Iso.refl ((Spec ↧A).asOver (Spec ↧k)))

/-- A reductive group `Spec A` over an algebraically closed field is reduced. -/
theorem isReduced_of_isReductive (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    _root_.IsReduced A := by
  have := finiteType_of_isReductive hred
  exact (isSmooth_spec_iff_isReduced_of_isAlgClosed (k := k) (A := A)).mp hred.smooth

/-- **Conjugacy of R-Levi subgroups** (BMR, Cor. 6.7 together with BMRT, Lemma 3.3(i)), for a
reductive group `G` and an arbitrary closed subgroup scheme `K`. -/
theorem leviConjugacy_of_isReductive (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) : LeviConjugacy k A K := by
  have := finiteType_of_isReductive hred
  have := isReduced_of_isReductive hred
  intro c ν hPeq
  obtain ⟨u, huJ, huU, hLev⟩ := exists_unipotent_conj_levi_eq hred (K.identityComponentIdeal k A)
    (K.cocharacter k c) (K.cocharacter k ν) (cocharFactorsThrough_identityComponentIdeal K c)
    (cocharFactorsThrough_identityComponentIdeal K ν) (fun g => by
      rw [killsIdeal_parabolic_iff_mem, killsIdeal_parabolic_iff_mem, hPeq])
  have hmem : Spec.mapMulEquiv (R := k) (S := A) (T := k) u ∈ K.pointsSubgroup (baseSpec k) :=
    ClosedSubgroupScheme.pointsSubgroup_mono (K.identityComponent_le k A) (baseSpec k)
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (K.identityComponentIdeal k A) u).mpr huJ)
  obtain ⟨x, hx⟩ := hmem
  have hx' : x ≫ K.incl = Spec.mapMulEquiv (R := k) (S := A) (T := k) u := hx
  refine ⟨x, ?_, ?_⟩
  · rw [hx']
    exact (killsIdeal_unipotent_iff_mem _ u).mp huU
  · rw [hx']
    ext y
    obtain ⟨z, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
    rw [← killsIdeal_levi_iff_mem, ← killsIdeal_levi_iff_mem]
    exact hLev z

/-- **Lemma 2.6(ii)** of Attenborough–Bate–Gruchot–Litterick–Röhrle, for `G` reductive over an
algebraically closed field and any closed subgroup scheme `K` of `G`: a subgroup `H` of `G(k)` is
relatively `G`-completely reducible with respect to `K` iff for every `λ ∈ Y(K)` with
`H ≤ P_λ` there is `u ∈ U_λ ∩ K` with `H ≤ L_{u·λ}`. -/
theorem isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      UnipotentConjCondition k A (Set.range (K.cocharacter k))
        (K.pointsSubgroup (baseSpec k)) H :=
  isRelativelyGCompletelyReducible_iff_unipotentConjCondition (leviConjugacy_of_isReductive hred K)

end Main

section Statement

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `Lemma26iiStatement` holds: under `RelativeCRSetting`, Lemma 2.6(ii) is a theorem. -/
theorem lemma26iiStatement (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) :
    Lemma26iiStatement k A K := by
  intro hset H
  have := hset.isAlgClosed
  exact isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive
    hset.reductive K H

end Statement

section Levi

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **Any two R-Levi subgroups of an R-parabolic subgroup are `R_u`-conjugate** (the case `K = G`):
if `P_λ = P_ν` then some `u ∈ U_λ(k)` satisfies `L_{u·λ} = L_ν`. -/
theorem exists_dynamicUnipotent_dynamicLevi_conj_eq
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (h : dynamicParabolic k A c = dynamicParabolic k A ν) :
    ∃ u ∈ dynamicUnipotent k A c,
      dynamicLevi k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u) c) =
        dynamicLevi k A ν := by
  let G : Over (Spec ↧k) := (Spec ↧A).asOver (Spec ↧k)
  have hK := leviConjugacy_of_isReductive hred (ClosedSubgroupScheme.top G)
  let c' : Cocharacter k (ClosedSubgroupScheme.top G).carrier := c
  let ν' : Cocharacter k (ClosedSubgroupScheme.top G).carrier := ν
  have ec : (ClosedSubgroupScheme.top G).cocharacter k c' = c :=
    ClosedSubgroupScheme.top_cocharacter k c'
  have eν : (ClosedSubgroupScheme.top G).cocharacter k ν' = ν :=
    ClosedSubgroupScheme.top_cocharacter k ν'
  obtain ⟨x, hxU, hxL⟩ := hK c' ν' (by rw [ec, eν]; exact h)
  rw [ec] at hxU hxL
  rw [eν] at hxL
  exact ⟨_, hxU, hxL⟩

end Levi

end GroupScheme
end AlgebraicGeometry
