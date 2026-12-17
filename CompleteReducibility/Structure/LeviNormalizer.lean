import CompleteReducibility.Structure.LeviParabolic

/-!
# Normalisers of Levi subgroups and parabolic subgroups of the Weyl group

Throughout, `k` is an algebraically closed field, `G = Spec A` for a commutative Hopf algebra `A`
of finite type over `k` which is a domain (so `G` is connected), `hred : IsReductive k G`, and
`T = Spec (A ⧸ I)` is a maximal torus of `G` (`hT : IsMaxTorusIdeal k A I`), with Weyl group
`W = WeylGroup k I = N_G(T)(k) / T(k)`. A closed subgroup `H = Spec (A ⧸ J)` has points
`killSubgroup J`, and the conjugate `g H g⁻¹` is `Spec (A ⧸ comap (conjAlgEquiv g) J)`. A Levi
subgroup is `L = Spec (A ⧸ J)` with `IsLeviIdeal k A J` (a centraliser `L_G(c)` of a cocharacter);
it contains `T` iff `J ≤ I`, and then `W_L = leviWeyl k I J` is the image of `N_G(T)(k) ∩ L(k)`
in `W`, a parabolic subgroup of `W` (`CompleteReducibility.Structure.LeviParabolic`).

## Main definitions

* `leviNormalizer k J`: the normaliser `N_G(H)(k) = {g | comap (conjAlgEquiv g) J = J}` of the
  closed subgroup `H = Spec (A ⧸ J)` in `G(k)`, as a `Subgroup (WithConv (A →ₐ[k] k))`.
* `leviNormalizerQuotEquiv`: the isomorphism `N_G(L)(k) / L(k) ≃* N_W(W_L) / W_L`.

## Main results

* `mem_leviNormalizer_iff_points`, `killSubgroup_le_leviNormalizer`,
  `leviNormalizer_comap_conjAlgEquiv`: `g ∈ N_G(H)` iff `g H(k) g⁻¹ = H(k)`; `L(k) ≤ N_G(L)(k)`;
  `N_G(g H g⁻¹) = g N_G(H) g⁻¹`.
* `exists_killSubgroup_mul_mem_normalizerPoints`, `exists_eq_mul_of_mem_leviNormalizer`
  (Frattini argument): every `g ∈ N_G(L)(k)` is `ℓ n` with `ℓ ∈ L(k)` and
  `n ∈ N_G(T)(k) ∩ N_G(L)(k)`.
* `mem_leviNormalizer_iff_mem_normalizer` (Weyl criterion): for `n ∈ N_G(T)(k)` with class `w`,
  `n ∈ N_G(L)` iff `w ∈ N_W(W_L)`.
* `mk_mem_leviWeyl_iff`: for `n ∈ N_G(T)(k)`, the class of `n` lies in `W_L` iff `n ∈ L(k)`.
* `leviNormalizerQuotEquiv`, `finite_leviNormalizer_quotient`: `N_G(L)(k) / L(k) ≃* N_W(W_L)/W_L`,
  which is finite.
* `le_of_finite_index`, `le_of_forall_mem_leviNormalizer` (`N_G(L)° = L`): a connected closed
  subgroup `H = Spec (A ⧸ K)` all of whose points normalise the Levi subgroup `L = Spec (A ⧸ J)`
  lies in `L` (`J ≤ K`).
* `leviNormalizer_le_iff`: `N_G(L₁) ≤ N_G(L₂)` iff `W_{L₁} ≤ W_{L₂}` and
  `N_W(W_{L₁}) ≤ N_W(W_{L₂})`.
* `exists_leviNormalizer_le_conj_iff`: `N_G(L₁) ≤ g N_G(L₂) g⁻¹` for some `g ∈ G(k)` iff
  `W_{L₁} ≤ w W_{L₂} w⁻¹` and `N_W(W_{L₁}) ≤ N_W(w W_{L₂} w⁻¹)` for some `w ∈ W`
  (`leviNormalizer_le_comap_iff` is the version for a fixed `n ∈ N_G(T)(k)`).
* `exists_conj_isLeviIdeal_le`: every Levi subgroup is `G(k)`-conjugate to one containing `T`.

The proof of `N_G(L)° = L` is via the finiteness of `N_G(L)(k) / L(k)` (a connected group whose
points lie in finitely many cosets of `L(k)` is contained in `L`), not via rigidity of tori.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj
open ReflectionParabolic

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Normalizer

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

lemma comap_conjAlgEquiv_comap_conjAlgEquiv (a b : WithConv (A →ₐ[k] k)) (J : Ideal A) :
    Ideal.comap (conjAlgEquiv a).toRingHom (Ideal.comap (conjAlgEquiv b).toRingHom J) =
      Ideal.comap (conjAlgEquiv (a * b)).toRingHom J := by
  ext x
  change conjAlgEquiv b (conjAlgEquiv a x) ∈ J ↔ conjAlgEquiv (a * b) x ∈ J
  rw [conjAlgEquiv_mul]

variable (k) in
/-- The normaliser `N_G(H)(k)` of the closed subgroup `H = Spec (A ⧸ J)` in `G(k)`: the points
`g` with `g H g⁻¹ = H`, that is `comap (conjAlgEquiv g) J = J`. -/
noncomputable def leviNormalizer (J : Ideal A) : Subgroup (WithConv (A →ₐ[k] k)) where
  carrier := {g | Ideal.comap (conjAlgEquiv g).toRingHom J = J}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change Ideal.comap (conjAlgEquiv (g₁ * g₂)).toRingHom J = J
    rw [← comap_conjAlgEquiv_comap_conjAlgEquiv]
    rw [show Ideal.comap (conjAlgEquiv g₂).toRingHom J = J from h₂]
    exact h₁
  one_mem' := by
    ext x
    change conjAlgEquiv 1 x ∈ J ↔ x ∈ J
    rw [conjAlgEquiv_one]
  inv_mem' {g} hg := by
    have hg' : ∀ a, conjAlgEquiv g a ∈ J ↔ a ∈ J := fun a => SetLike.ext_iff.mp hg a
    ext x
    change conjAlgEquiv g⁻¹ x ∈ J ↔ x ∈ J
    rw [← hg' (conjAlgEquiv g⁻¹ x), conjAlgEquiv_apply_inv]

lemma mem_leviNormalizer_iff (J : Ideal A) (g : WithConv (A →ₐ[k] k)) :
    g ∈ leviNormalizer k J ↔ ∀ a, conjAlgEquiv g a ∈ J ↔ a ∈ J :=
  ⟨fun h a => SetLike.ext_iff.mp h a, fun h => Ideal.ext h⟩

lemma mem_leviNormalizer_iff_points (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (g : WithConv (A →ₐ[k] k)) :
    g ∈ leviNormalizer k J ↔
      ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A J x ↔ KillsIdeal k A J (g⁻¹ * x * g) := by
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties g J
  constructor
  · intro h x
    have h' : Ideal.comap (conjAlgEquiv g).toRingHom J = J := h
    rw [← hk x, h']
  · intro h
    change Ideal.comap (conjAlgEquiv g).toRingHom J = J
    exact le_antisymm
      (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hk x).mpr ((h x).mp hx))
      (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (h x).mpr ((hk x).mp hx))

/-- `L(k) ≤ N_G(L)(k)`. -/
lemma killSubgroup_le_leviNormalizer (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] :
    killSubgroup (k := k) J ≤ leviNormalizer k J := by
  intro g hg
  rw [mem_leviNormalizer_iff_points]
  intro x
  rw [← mem_killSubgroup_iff, ← mem_killSubgroup_iff]
  constructor
  · intro h; exact mul_mem (mul_mem (inv_mem hg) h) hg
  · intro h
    have := mul_mem (mul_mem hg h) (inv_mem hg)
    simpa [mul_assoc] using this

lemma leviNormalizer_comap_conjAlgEquiv (J : Ideal A) (g : WithConv (A →ₐ[k] k)) :
    leviNormalizer k (Ideal.comap (conjAlgEquiv g).toRingHom J) =
      (leviNormalizer k J).map (MulAut.conj g).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  change Ideal.comap (conjAlgEquiv h).toRingHom (Ideal.comap (conjAlgEquiv g).toRingHom J) =
    Ideal.comap (conjAlgEquiv g).toRingHom J ↔
    Ideal.comap (conjAlgEquiv (g⁻¹ * h * g)).toRingHom J = J
  rw [comap_conjAlgEquiv_comap_conjAlgEquiv]
  have e : h * g = g * (g⁻¹ * h * g) := by group
  rw [e, ← comap_conjAlgEquiv_comap_conjAlgEquiv]
  exact (Ideal.comap_injective_of_surjective _ (conjAlgEquiv g).surjective).eq_iff



variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- **Frattini argument for Levi subgroups.** Let `T = Spec (A ⧸ I)` be a maximal torus of the
connected group `G`, contained in the closed connected subgroup `H = Spec (A ⧸ J)`. If `g`
normalises `H`, there is `b ∈ H(k)` with `b g ∈ N_G(T)(k)`. -/
theorem exists_killSubgroup_mul_mem_normalizerPoints (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hle : J ≤ I)
    (g : WithConv (A →ₐ[k] k)) (hg : g ∈ leviNormalizer k J) :
    ∃ b ∈ killSubgroup (k := k) J, b * g ∈ normalizerPoints k I := by
  have hg' : Ideal.comap (conjAlgEquiv g).toRingHom J = J := hg
  obtain ⟨_, _, _, hT'k, _, _⟩ := conj_hopfIdeal_properties g I
  set T' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I with hT'def
  have hle'' : J ≤ T' := hg' ▸ Ideal.comap_mono hle
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hM1 := hT.map_mk J hle
  have hM2 := (hT.conj g).map_mk J hle''
  have _ := hM1.isHopfIdeal
  have _ := hM1.isDomain
  have _ := hM2.isHopfIdeal
  have _ := hM2.isDomain
  obtain ⟨u, hu⟩ := maximalTori_conjugate _ hM1.isTorus hM1.forall_eq _ hM2.isTorus
    hM2.forall_eq
  obtain ⟨_, _, _, huk, _, _⟩ := conj_hopfIdeal_properties u (Ideal.map (Ideal.Quotient.mk J) T')
  have hb : KillsIdeal k A J (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) u) :=
    killsIdeal_kPointsPullHom_mk J u
  generalize hbdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) u = b at hb
  have hmem : ∀ x, KillsIdeal k A J x ↔ x ∈ killSubgroup (k := k) J :=
    fun x => (mem_killSubgroup_iff J x).symm
  have key : ∀ x, KillsIdeal k A J x →
      (KillsIdeal k A I x ↔ KillsIdeal k A I ((b * g)⁻¹ * x * (b * g))) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq J hx
    rw [← killsIdeal_map_mk_iff J I x', ← hu, huk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hbdef, hT'k]
    have e : g⁻¹ * (b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) x' * b) * g =
        (b * g)⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) x' * (b * g) := by
      group
    rw [e]
  refine ⟨b, (hmem b).mp hb, ?_⟩
  rw [mem_normalizerPoints_iff]
  intro h hh
  constructor
  · have h1 : KillsIdeal k A J (g * h * g⁻¹) := by
      have h2 : KillsIdeal k A T' (g * h * g⁻¹) := by
        rw [hT'k]
        have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
        rwa [e]
      exact fun a ha => h2 a (hle'' ha)
    have h3 : KillsIdeal k A J (b * g * h * (b * g)⁻¹) := by
      have e : b * g * h * (b * g)⁻¹ = b * (g * h * g⁻¹) * b⁻¹ := by group
      rw [e]
      rw [hmem] at h1 hb ⊢
      exact mul_mem (mul_mem hb h1) (inv_mem hb)
    rw [key _ h3]
    have e : (b * g)⁻¹ * (b * g * h * (b * g)⁻¹) * (b * g) = h := by group
    rwa [e]
  · exact (key h (fun a ha => hh a (hle ha))).mp hh


/-- **Splitting of the normaliser of a Levi subgroup.** Every `g ∈ N_G(L)(k)` is `ℓ n` with
`ℓ ∈ L(k)` and `n ∈ N_G(T)(k) ∩ N_G(L)(k)`, for `L = Spec (A ⧸ J)` connected containing the
maximal torus `T`. -/
theorem exists_eq_mul_of_mem_leviNormalizer (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hle : J ≤ I)
    (g : WithConv (A →ₐ[k] k)) (hg : g ∈ leviNormalizer k J) :
    ∃ ℓ ∈ killSubgroup (k := k) J, ∃ n ∈ normalizerPoints k I ⊓ leviNormalizer k J, g = ℓ * n := by
  obtain ⟨b, hb, hbg⟩ := exists_killSubgroup_mul_mem_normalizerPoints I hT J hle g hg
  refine ⟨b⁻¹, inv_mem hb, b * g, ⟨hbg, mul_mem (killSubgroup_le_leviNormalizer J hb) hg⟩, ?_⟩
  group

/-! ### The Weyl criterion -/

section Levi

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- The conjugate of a Levi subgroup containing `T` by a point of `N_G(T)(k)` is a Levi subgroup
containing `T`. -/
lemma isLeviIdeal_comap_conjAlgEquiv_of_mem_normalizerPoints {J : Ideal A}
    (hJ : IsLeviIdeal k A J) (hle : J ≤ I) {n : WithConv (A →ₐ[k] k)}
    (hn : n ∈ normalizerPoints k I) :
    IsLeviIdeal k A (Ideal.comap (conjAlgEquiv n).toRingHom J) ∧
      Ideal.comap (conjAlgEquiv n).toRingHom J ≤ I := by
  obtain ⟨c, rfl⟩ := hJ
  refine ⟨⟨cocharConj n c, (dynamicLeviIdeal_cocharConj n c).symm⟩, ?_⟩
  rw [← comap_conjAlgEquiv_eq_of_mem_normalizerPoints I hn]
  exact Ideal.comap_mono hle

include hred hT in
/-- **Weyl criterion.** Let `L = Spec (A ⧸ J)` be a Levi subgroup of the connected reductive group
`G` containing the maximal torus `T = Spec (A ⧸ I)`, and `n ∈ N_G(T)(k)` with class `w ∈ W`.
Then `n` normalises `L` iff `w` normalises `W_L`. -/
theorem mem_leviNormalizer_iff_mem_normalizer {J : Ideal A} [J.IsHopfIdeal k]
    (hJ : IsLeviIdeal k A J) (hle : J ≤ I) (n : normalizerPoints k I) :
    n.1 ∈ leviNormalizer k J ↔
      (QuotientGroup.mk n : WeylGroup k I) ∈ Subgroup.normalizer (leviWeyl k I J) := by
  have _ : IsDomain (A ⧸ J) := hJ.isDomain
  obtain ⟨hh, _, _, _, _, _⟩ := conj_hopfIdeal_properties n.1 J
  obtain ⟨hJ', hle'⟩ := isLeviIdeal_comap_conjAlgEquiv_of_mem_normalizerPoints I hJ hle n.2
  have hW := leviWeyl_comap_conjAlgEquiv I n J
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  constructor
  · intro h
    have h' : Ideal.comap (conjAlgEquiv n.1).toRingHom J = J := h
    exact hW.symm.trans (leviWeyl_congr I h')
  · intro h
    have h2 : leviWeyl k I (Ideal.comap (conjAlgEquiv n.1).toRingHom J) = leviWeyl k I J := by
      rw [hW]; exact h
    exact isLeviIdeal_eq_of_leviWeyl_eq I hred hT hJ' hJ hle' hle h2


include hred hT in
/-- The class in `W` of `n ∈ N_G(T)(k)` lies in `W_L` iff `n ∈ L(k)`, for a closed subgroup
`L = Spec (A ⧸ J)` containing `T`. -/
lemma mk_mem_leviWeyl_iff {J : Ideal A} [J.IsHopfIdeal k] (hle : J ≤ I)
    (n : normalizerPoints k I) :
    (QuotientGroup.mk n : WeylGroup k I) ∈ leviWeyl k I J ↔ n.1 ∈ killSubgroup (k := k) J := by
  constructor
  · rintro ⟨m, hm, hmn⟩
    have h1 : (QuotientGroup.mk m : WeylGroup k I) = QuotientGroup.mk n := hmn
    rw [QuotientGroup.eq] at h1
    have h2 : (m⁻¹ * n).1 ∈ centralizerPoints k I := Subgroup.mem_subgroupOf.mp h1
    rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff] at h2
    have h3 : n.1 = m.1 * (m⁻¹ * n).1 := by simp
    rw [h3]
    exact mul_mem (Subgroup.mem_subgroupOf.mp hm) ((mem_killSubgroup_iff J _).mpr fun a ha => h2 a (hle ha))
  · intro h
    exact ⟨n, Subgroup.mem_subgroupOf.mpr h, rfl⟩

end Levi

section Quotient

variable (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]

/-- `L(k)` is a normal subgroup of `N_G(L)(k)`. -/
instance normal_killSubgroup_subgroupOf_leviNormalizer :
    ((killSubgroup (k := k) J).subgroupOf (leviNormalizer k J)).Normal where
  conj_mem x hx g := by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have hg := (mem_leviNormalizer_iff_points J g.1).mp g.2 
    have hx' := (mem_killSubgroup_iff J _).mp hx
    rw [mem_killSubgroup_iff]
    have := (hg (g.1 * x.1 * g.1⁻¹)).mpr (by simpa [mul_assoc] using hx')
    exact this


variable {J} (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
  (hJ : IsLeviIdeal k A J) (hle : J ≤ I)

/-- `N_G(T)(k) ∩ N_G(L)(k) → N_G(L)(k) / L(k)`. -/
noncomputable def toNormalizerQuot :
    ↥(normalizerPoints k I ⊓ leviNormalizer k J) →*
      leviNormalizer k J ⧸ (killSubgroup (k := k) J).subgroupOf (leviNormalizer k J) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion inf_le_right)

include hred hT hJ hle in
/-- `N_G(T)(k) ∩ N_G(L)(k) → N_W(W_L) / W_L`. -/
noncomputable def toWeylQuot :
    ↥(normalizerPoints k I ⊓ leviNormalizer k J) →*
      (Subgroup.normalizer (leviWeyl k I J)) ⧸
        (leviWeyl k I J).subgroupOf (Subgroup.normalizer (leviWeyl k I J)) :=
  (QuotientGroup.mk' _).comp
    ((((QuotientGroup.mk' _ : ↥(normalizerPoints k I) →* WeylGroup k I)).comp
      (Subgroup.inclusion inf_le_left)).codRestrict
      (Subgroup.normalizer (leviWeyl k I J)) fun d =>
        (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ hle ⟨d.1, d.2.1⟩).mp d.2.2)


lemma toNormalizerQuot_eq_one_iff (d : ↥(normalizerPoints k I ⊓ leviNormalizer k J)) :
    toNormalizerQuot I d = 1 ↔ d.1 ∈ killSubgroup (k := k) J := by
  rw [toNormalizerQuot, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
  rfl

include hred hT hJ hle in
lemma toWeylQuot_eq_one_iff (d : ↥(normalizerPoints k I ⊓ leviNormalizer k J)) :
    toWeylQuot I hred hT hJ hle d = 1 ↔ d.1 ∈ killSubgroup (k := k) J := by
  rw [toWeylQuot, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
  exact mk_mem_leviWeyl_iff I hred hT hle ⟨d.1, d.2.1⟩

include hT hle in
lemma toNormalizerQuot_surjective : Function.Surjective (toNormalizerQuot (k := k) (J := J) I) := by
  intro q
  induction q using QuotientGroup.induction_on with | _ g => ?_
  obtain ⟨ℓ, hℓ, n, hn, hgn⟩ := exists_eq_mul_of_mem_leviNormalizer I hT J hle g.1 g.2
  refine ⟨⟨n, hn⟩, ?_⟩
  change (QuotientGroup.mk ⟨n, hn.2⟩ : _ ⧸ _) = QuotientGroup.mk g
  rw [QuotientGroup.eq]
  have hℓN : ℓ ∈ leviNormalizer k J := killSubgroup_le_leviNormalizer J hℓ
  have hΛ : (⟨ℓ, hℓN⟩ : leviNormalizer k J) ∈
      (killSubgroup (k := k) J).subgroupOf (leviNormalizer k J) := Subgroup.mem_subgroupOf.mpr hℓ
  have h := (inferInstance : ((killSubgroup (k := k) J).subgroupOf
    (leviNormalizer k J)).Normal).conj_mem _ hΛ ⟨n⁻¹, inv_mem hn.2⟩
  convert h using 1
  apply Subtype.ext
  simp [hgn, mul_assoc]

include hred hT hJ hle in
lemma toWeylQuot_surjective : Function.Surjective (toWeylQuot I hred hT hJ hle) := by
  intro q
  induction q using QuotientGroup.induction_on with | _ w =>  ?_
  obtain ⟨w', hw'⟩ := w
  induction w' using QuotientGroup.induction_on with | _ n => ?_
  have hn : n.1 ∈ leviNormalizer k J := (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ hle n).mpr hw'
  exact ⟨⟨n.1, n.2, hn⟩, rfl⟩


include hred hT hJ hle in
/-- **Quotient isomorphism.** For a Levi subgroup `L = Spec (A ⧸ J)` of the connected reductive
group `G` containing the maximal torus `T`, `N_G(L)(k) / L(k) ≃ N_W(W_L) / W_L`. -/
noncomputable def leviNormalizerQuotEquiv :
    leviNormalizer k J ⧸ (killSubgroup (k := k) J).subgroupOf (leviNormalizer k J) ≃*
      (Subgroup.normalizer (leviWeyl k I J)) ⧸
        (leviWeyl k I J).subgroupOf (Subgroup.normalizer (leviWeyl k I J)) :=
  have hker : (toNormalizerQuot (k := k) (J := J) I).ker = (toWeylQuot I hred hT hJ hle).ker := by
    ext d
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, toNormalizerQuot_eq_one_iff,
      toWeylQuot_eq_one_iff I hred hT hJ hle]
  (QuotientGroup.quotientKerEquivOfSurjective _
      (toNormalizerQuot_surjective I hT hle)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (toWeylQuot_surjective I hred hT hJ hle)))

include hred hT hJ hle in
/-- `N_G(L)(k) / L(k)` is finite. -/
theorem finite_leviNormalizer_quotient :
    Finite (leviNormalizer k J ⧸ (killSubgroup (k := k) J).subgroupOf (leviNormalizer k J)) := by
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  exact Finite.of_equiv _ (leviNormalizerQuotEquiv I hred hT hJ hle).symm.toEquiv

end Quotient

/-! ### The identity component of the normaliser -/

section Connected

/-- If `K` is reduced, an element of `A` vanishing at all `k`-points of `Spec (A ⧸ K)` lies
in `K`. -/
lemma mem_of_forall_killsIdeal_apply (K : Ideal A) [_root_.IsReduced (A ⧸ K)] (a : A)
    (h : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A K x → x.ofConv a = 0) : a ∈ K := by
  have := le_of_forall_killsIdeal (k := k) (Ideal.span {a}) K (fun x hx b hb => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_mul, h x hx, mul_zero])
  exact this (Ideal.subset_span rfl)

/-- **A connected subgroup meeting finitely many cosets lies in the subgroup.** Let `H = Spec (A ⧸ K)`
be a connected closed subgroup of `G` and `L = Spec (A ⧸ J)` a closed subgroup. If all points of
`H` lie in a subgroup `N` of `G(k)` and `L(k)` has finite index in `N`, then `H ⊆ L`, that is
`J ≤ K`. -/
theorem le_of_finite_index (J K : Ideal A) [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [IsDomain (A ⧸ K)] (N : Subgroup (WithConv (A →ₐ[k] k)))
    (hfin : Finite (N ⧸ (killSubgroup (k := k) J).subgroupOf N))
    (hK : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A K x → x ∈ N) : J ≤ K := by
  classical
  intro a ha
  by_contra haK
  have hprime : K.IsPrime := Ideal.Quotient.isDomain_iff_prime K |>.mp inferInstance
  let T := {q : N ⧸ (killSubgroup (k := k) J).subgroupOf N //
    ∃ x : WithConv (A →ₐ[k] k), ∃ hx : KillsIdeal k A K x, (QuotientGroup.mk ⟨x, hK x hx⟩ : _) = q}
  have _ : Finite T := Subtype.finite
  have _ : Fintype T := Fintype.ofFinite T
  let R : T → WithConv (A →ₐ[k] k) := fun q => Classical.choose q.2
  have hR : ∀ q : T, KillsIdeal k A K (R q) :=
    fun q => Classical.choose (Classical.choose_spec q.2)
  have hR2 : ∀ q : T, (QuotientGroup.mk ⟨R q, hK _ (hR q)⟩ : N ⧸ _) = q.1 :=
    fun q => Classical.choose_spec (Classical.choose_spec q.2)
  have hP : ∏ q : T, (leftTransAlgHom (R q)⁻¹) a ∈ K := by
    apply mem_of_forall_killsIdeal_apply (k := k)
    intro x hx
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨QuotientGroup.mk ⟨x, hK x hx⟩, x, hx, rfl⟩) ?_
    have h1 := AlgHom.congr_fun (comp_leftTransAlgHom x (R ⟨QuotientGroup.mk ⟨x, hK x hx⟩, x, hx, rfl⟩)⁻¹) a
    change x.ofConv (leftTransAlgHom _ a) = _ at h1
    rw [h1]
    have h2 := hR2 ⟨QuotientGroup.mk ⟨x, hK x hx⟩, x, hx, rfl⟩
    rw [QuotientGroup.eq] at h2
    exact ((mem_killSubgroup_iff _ _).mp (Subgroup.mem_subgroupOf.mp h2)) a ha
  obtain ⟨q, -, hq⟩ := Ideal.IsPrime.prod_mem_iff.mp hP
  apply haK
  apply mem_of_forall_killsIdeal_apply (k := k)
  intro x hx
  have hy : KillsIdeal k A K (R q * x) :=
    (mem_killSubgroup_iff K _).mp (mul_mem ((mem_killSubgroup_iff K _).mpr (hR q))
      ((mem_killSubgroup_iff K _).mpr hx))
  have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (R q * x) (R q)⁻¹) a
  change (R q * x).ofConv (leftTransAlgHom _ a) = _ at h1
  rw [hy _ hq] at h1
  have e : (R q)⁻¹ * (R q * x) = x := by group
  rw [e] at h1
  exact h1.symm


variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))

include hred in
/-- **`N_G(L)° = L`.** Let `L = Spec (A ⧸ J)` be a Levi subgroup of the connected reductive group
`G`, and `H = Spec (A ⧸ K)` a connected closed subgroup all of whose `k`-points normalise `L`.
Then `H ⊆ L`, that is `J ≤ K`. -/
theorem le_of_forall_mem_leviNormalizer {J : Ideal A} [J.IsHopfIdeal k] (hJ : IsLeviIdeal k A J)
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    (hK : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A K x → x ∈ leviNormalizer k J) : J ≤ K := by
  obtain ⟨I, hT, hle⟩ := hJ.exists_isMaxTorusIdeal_le
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ : IsDomain (A ⧸ J) := hJ.isDomain
  exact le_of_finite_index J K _ (finite_leviNormalizer_quotient I hred hT hJ hle) hK

end Connected

/-! ### Order and conjugacy of normalisers of Levi subgroups -/

section Order

variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

include hred hT in
/-- **Order of normalisers of Levi subgroups.** For Levi subgroups `L₁`, `L₂` of the connected
reductive group `G` containing the maximal torus `T`:
`N_G(L₁) ≤ N_G(L₂)` iff `W_{L₁} ≤ W_{L₂}` and `N_W(W_{L₁}) ≤ N_W(W_{L₂})`. -/
theorem leviNormalizer_le_iff {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k]
    (hJ₁ : IsLeviIdeal k A J₁) (hJ₂ : IsLeviIdeal k A J₂) (hle₁ : J₁ ≤ I) (hle₂ : J₂ ≤ I) :
    leviNormalizer k J₁ ≤ leviNormalizer k J₂ ↔
      leviWeyl k I J₁ ≤ leviWeyl k I J₂ ∧
        Subgroup.normalizer (leviWeyl k I J₁ : Set (WeylGroup k I)) ≤
          Subgroup.normalizer (leviWeyl k I J₂ : Set (WeylGroup k I)) := by
  have _ : IsDomain (A ⧸ J₁) := hJ₁.isDomain
  have _ : IsDomain (A ⧸ J₂) := hJ₂.isDomain
  have hiff := isLeviIdeal_le_iff_leviWeyl_le I hred hT hJ₂ hJ₁ hle₂ hle₁
  constructor
  · intro hN
    have hJle : J₂ ≤ J₁ :=
      le_of_forall_mem_leviNormalizer hred hJ₂ J₁ fun x hx =>
        hN (killSubgroup_le_leviNormalizer J₁ ((mem_killSubgroup_iff J₁ x).mpr hx))
    refine ⟨hiff.mp hJle, fun w hw => ?_⟩
    induction w using QuotientGroup.induction_on with | _ n => ?_
    have hn := (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ₁ hle₁ n).mpr hw
    exact (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ₂ hle₂ n).mp (hN hn)
  · rintro ⟨hW, hNW⟩ g hg
    have hJle : J₂ ≤ J₁ := hiff.mpr hW
    obtain ⟨ℓ, hℓ, n, ⟨hn1, hn2⟩, rfl⟩ := exists_eq_mul_of_mem_leviNormalizer I hT J₁ hle₁ g hg
    refine mul_mem (killSubgroup_le_leviNormalizer J₂ ?_) ?_
    · exact (mem_killSubgroup_iff J₂ ℓ).mpr fun a ha => (mem_killSubgroup_iff J₁ ℓ).mp hℓ a (hJle ha)
    · have h1 := (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ₁ hle₁ ⟨n, hn1⟩).mp hn2
      exact (mem_leviNormalizer_iff_mem_normalizer I hred hT hJ₂ hle₂ ⟨n, hn1⟩).mpr (hNW h1)

include hred hT in
/-- Normalisers of conjugates by `N_G(T)`: for `n ∈ N_G(T)(k)` with class `w`,
`N_G(L₁) ≤ N_G(n L₂ n⁻¹)` iff `W_{L₁} ≤ w W_{L₂} w⁻¹` and `N_W(W_{L₁}) ≤ N_W(w W_{L₂} w⁻¹)`. -/
theorem leviNormalizer_le_comap_iff {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k]
    (hJ₁ : IsLeviIdeal k A J₁) (hJ₂ : IsLeviIdeal k A J₂) (hle₁ : J₁ ≤ I) (hle₂ : J₂ ≤ I)
    (n : normalizerPoints k I) :
    leviNormalizer k J₁ ≤ leviNormalizer k (Ideal.comap (conjAlgEquiv n.1).toRingHom J₂) ↔
      leviWeyl k I J₁ ≤ (leviWeyl k I J₂).map (MulAut.conj (QuotientGroup.mk n : WeylGroup k I)).toMonoidHom ∧
        Subgroup.normalizer (leviWeyl k I J₁ : Set (WeylGroup k I)) ≤
          Subgroup.normalizer (((leviWeyl k I J₂).map
            (MulAut.conj (QuotientGroup.mk n : WeylGroup k I)).toMonoidHom) :
              Set (WeylGroup k I)) := by
  have _ : IsDomain (A ⧸ J₂) := hJ₂.isDomain
  obtain ⟨hh, _, _, _, _, _⟩ := conj_hopfIdeal_properties n.1 J₂
  obtain ⟨hJ', hle'⟩ := isLeviIdeal_comap_conjAlgEquiv_of_mem_normalizerPoints I hJ₂ hle₂ n.2
  have hW := leviWeyl_comap_conjAlgEquiv I n J₂
  have := leviNormalizer_le_iff I hred hT hJ₁ hJ' hle₁ hle'
  rw [hW] at this
  exact this

include hred hT in
/-- **Conjugacy of normalisers of Levi subgroups.** For Levi subgroups `L₁`, `L₂` of the connected
reductive group `G` containing the maximal torus `T`:
`N_G(L₁) ≤ g N_G(L₂) g⁻¹` for some `g ∈ G(k)` iff there is `w ∈ W` with `W_{L₁} ≤ w W_{L₂} w⁻¹`
and `N_W(W_{L₁}) ≤ N_W(w W_{L₂} w⁻¹)`. -/
theorem exists_leviNormalizer_le_conj_iff {J₁ J₂ : Ideal A} [J₁.IsHopfIdeal k] [J₂.IsHopfIdeal k]
    (hJ₁ : IsLeviIdeal k A J₁) (hJ₂ : IsLeviIdeal k A J₂) (hle₁ : J₁ ≤ I) (hle₂ : J₂ ≤ I) :
    (∃ g : WithConv (A →ₐ[k] k),
        leviNormalizer k J₁ ≤ (leviNormalizer k J₂).map (MulAut.conj g).toMonoidHom) ↔
      ∃ w : WeylGroup k I,
        leviWeyl k I J₁ ≤ (leviWeyl k I J₂).map (MulAut.conj w).toMonoidHom ∧
          Subgroup.normalizer (leviWeyl k I J₁ : Set (WeylGroup k I)) ≤
            Subgroup.normalizer (((leviWeyl k I J₂).map (MulAut.conj w).toMonoidHom) :
              Set (WeylGroup k I)) := by
  have _ : IsDomain (A ⧸ J₁) := hJ₁.isDomain
  have _ : IsDomain (A ⧸ J₂) := hJ₂.isDomain
  constructor
  · rintro ⟨g, hg⟩
    rw [← leviNormalizer_comap_conjAlgEquiv] at hg
    obtain ⟨hh, hd, _, _, _, _⟩ := conj_hopfIdeal_properties g J₂
    obtain ⟨c, hc⟩ := hJ₂
    have hJ' : IsLeviIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom J₂) :=
      ⟨cocharConj g c, by rw [dynamicLeviIdeal_cocharConj, ← hc]⟩
    have hJle : Ideal.comap (conjAlgEquiv g).toRingHom J₂ ≤ J₁ :=
      le_of_forall_mem_leviNormalizer hred hJ' J₁ fun x hx =>
        hg (killSubgroup_le_leviNormalizer J₁ ((mem_killSubgroup_iff J₁ x).mpr hx))
    obtain ⟨n, hn, hnJ⟩ := exists_normalizerPoints_comap_conjAlgEquiv_eq I hT J₂ hle₂ g
      (hJle.trans hle₁)
    refine ⟨QuotientGroup.mk ⟨n, hn⟩, ?_⟩
    rw [← leviNormalizer_le_comap_iff I hred hT hJ₁ ⟨c, hc⟩ hle₁ hle₂ ⟨n, hn⟩]
    change leviNormalizer k J₁ ≤ leviNormalizer k (Ideal.comap (conjAlgEquiv n).toRingHom J₂)
    rw [hnJ]; exact hg
  · rintro ⟨w, hw⟩
    induction w using QuotientGroup.induction_on with | _ n => ?_
    refine ⟨n.1, ?_⟩
    rw [← leviNormalizer_comap_conjAlgEquiv]
    exact (leviNormalizer_le_comap_iff I hred hT hJ₁ hJ₂ hle₁ hle₂ n).mpr hw

include hT in
/-- **Every Levi subgroup is conjugate to one containing `T`.** -/
theorem exists_conj_isLeviIdeal_le {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    ∃ g : WithConv (A →ₐ[k] k),
      IsLeviIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom J) ∧
        Ideal.comap (conjAlgEquiv g).toRingHom J ≤ I := by
  obtain ⟨I', hT', hle'⟩ := hJ.exists_isMaxTorusIdeal_le
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  obtain ⟨g, hg⟩ := maximalTori_conjugate I hT.isTorus hT.forall_eq I' hT'.isTorus hT'.forall_eq
  obtain ⟨c, hc⟩ := hJ
  refine ⟨g, ⟨cocharConj g c, by rw [dynamicLeviIdeal_cocharConj, ← hc]⟩, ?_⟩
  rw [← hg]
  exact Ideal.comap_mono hle'

end Order

end Normalizer

end GroupScheme
end AlgebraicGeometry
