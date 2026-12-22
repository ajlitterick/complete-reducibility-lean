import AlgGroups.Structure.ImageReductive
import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.SubgroupClassSurjective

/-!
# Connected projections of reductive subgroups are reductive

Let `H = Spec A` be a connected reductive group over `k = k̄` with simple factors `H_C`, and let
`X ≤ H` be a closed connected reductive subgroup. Then the connected projection `π_C(X) ≤ H_C`
(`connectedProjection`) is reductive. With `φ : H~ = Z° × ∏ H_C → H` the multiplication isogeny and `p_C : H~ → H_C` the
projection, put `Y = (φ⁻¹X)°`:

* `φ : Y → X` is an isogeny, so `Y` is reductive (`isReductive_of_isIsogeny`);
* `p_C : Y → π_C(X)` is surjective on `k`-points, so `π_C(X)` is reductive
  (`isReductive_of_surjective_kPointsPullHom`).

Both surjectivity statements come from `exists_mem_killSubgroup_closureIdentityIdeal_map`: for any
Hopf map `ψ` and subgroup `P`, `ψ((closure P)°)` is closed of finite index in `ψ(P)`, hence contains
`(closure ψ(P))°`.

## Main results

* `isReductive_of_isIsogeny`: the source of an isogeny onto a connected reductive group is reductive.
* `isReductive_connectedProjection`: `π_C(X)` is reductive.
* `connectedProjectionQuotHom`: the surjective Hopf map `k[H_C] → k[π_C(X)]`, with
  `surjective_connectedProjectionQuotHom`, `map_top_connectedProjectionQuotHom` (its image on
  `k`-points is `connectedProjectionInFactor C X`).
-/

open CategoryTheory AlgebraicGeometry

set_option maxSynthPendingDepth 3

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Images of identity components.** For a Hopf map `ψ : A → R` (so `Spec R → Spec A`) and a
subgroup `P ≤ (Spec R)(k)`, every `k`-point of `(closure ψ(P))°` is the image of a `k`-point of
`(closure P)°`: the image `ψ((closure P)°)` is closed (closed image theorem) and has finite index in
`ψ(closure P) ⊇ ψ(P)`. -/
theorem exists_mem_killSubgroup_closureIdentityIdeal_map {A R : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing R] [HopfAlgebra k R]
    [Algebra.FiniteType k R] (ψ : A →ₐc[k] R) (P : Subgroup (WithConv (R →ₐ[k] k)))
    {g : WithConv (A →ₐ[k] k)}
    (hg : g ∈ killSubgroup (k := k) (closureIdentityIdeal (P.map (kPointsPullHom (k := k) ψ)))) :
    ∃ y ∈ killSubgroup (k := k) (closureIdentityIdeal P), kPointsPullHom (k := k) ψ y = g := by
  classical
  set Q := closureIdentityIdeal P
  set Γ := (killSubgroup (k := k) Q).map (kPointsPullHom (k := k) ψ)
  set Γb := (killSubgroup (k := k) (vanishingIdeal k R P)).map (kPointsPullHom (k := k) ψ)
  let χ : A →ₐc[k] R ⧸ Q := (Bialgebra.Quotient.mkBialgHom (R := k) Q).comp ψ
  -- `Γ` is closed
  have hΓ : IsZariskiClosedPoints Γ := by
    intro x hx
    have hker : KillsIdeal k A (RingHom.ker χ.toAlgHom.toRingHom) x := by
      intro a ha
      refine hx a ((mem_vanishingIdeal_iff k A _ a).mpr ?_)
      rintro _ ⟨y, hy, rfl⟩
      have ha' : ψ a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp ha
      exact (mem_killSubgroup_iff _ y).mp hy _ ha'
    obtain ⟨z, hz⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker χ hker
    exact ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) Q) z,
      (mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk Q z), hz⟩
  have hle : Γ ≤ Γb := Subgroup.map_mono fun y hy => (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (mem_killSubgroup_iff _ _).mp hy a (vanishingIdeal_le_closureIdentityIdeal P ha)
  have hPle : P.map (kPointsPullHom (k := k) ψ) ≤ Γb := Subgroup.map_mono fun y hy =>
    (mem_killSubgroup_iff _ _).mpr (killsIdeal_vanishingIdeal_of_mem hy)
  obtain ⟨S, -, hS⟩ := exists_finset_cover_of_relIndex_ne_zero (relIndex_closureIdentity_ne_zero P)
  have hcov : ∀ x ∈ Γb, ∃ s ∈ S.image (kPointsPullHom (k := k) ψ), s⁻¹ * x ∈ Γ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hsy⟩ := hS y hy
    exact ⟨_, Finset.mem_image_of_mem _ hs, s⁻¹ * y, hsy, by rw [map_mul, map_inv]⟩
  have heq := closureIdentityIdeal_eq_of_finset_cover hle _ hcov
  have hg' : g ∈ killSubgroup (k := k) (closureIdentityIdeal Γ) := by
    rw [mem_killSubgroup_iff] at hg ⊢
    rw [← heq]
    exact fun a ha => hg a (closureIdentityIdeal_anti hPle ha)
  obtain ⟨y, hy, rfl⟩ := mem_of_mem_killSubgroup_closureIdentityIdeal hΓ hg'
  exact ⟨y, hy, rfl⟩

/-- **Reductivity lifts along isogenies.** Let `f : D →ₐc E` be a Hopf map between finitely
generated domains whose map on `k`-points `(Spec E)(k) → (Spec D)(k)` is surjective with finite
kernel (`IsIsogeny`). If `Spec D` is reductive, so is `Spec E`: the image of `R_u(Spec E)` is a
connected normal unipotent subgroup of `Spec D`, hence trivial, so `R_u(Spec E)` is finite and
connected. -/
theorem isReductive_of_isIsogeny {D E : Type u} [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] [IsDomain D] [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E]
    [IsDomain E] (hred : IsReductive k ((Spec ↧D).asOver (Spec ↧k))) (f : D →ₐc[k] E)
    (hf : IsIsogeny f) : IsReductive k ((Spec ↧E).asOver (Spec ↧k)) := by
  rw [isReductive_iff_unipotentRadical_trivial] at hred ⊢
  obtain ⟨hD, hN, hU, -⟩ := unipotentRadical_spec (k := k) (A := E)
  set U := unipotentRadicalIdeal k E
  have hUu : ∀ y : WithConv ((E ⧸ U) →ₐ[k] k), IsUnipotentPoint y :=
    (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := E ⧸ U)).mp hU
  set mkU := Bialgebra.Quotient.mkBialgHom (R := k) U
  let ψ : D →ₐc[k] E ⧸ U := mkU.comp f
  set K := RingHom.ker ψ.toAlgHom.toRingHom with hKdef
  have hKH : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom ψ
  have hKp : K.IsPrime := RingHom.ker_isPrime _
  have hKD : IsDomain (D ⧸ K) := (Ideal.Quotient.isDomain_iff_prime K).mpr hKp
  have hpsi : ∀ e : WithConv ((E ⧸ U) →ₐ[k] k), KillsIdeal k D K (kPointsPullHom (k := k) ψ e) :=
    fun e a ha => by
      change e.ofConv (ψ a) = 0
      rw [show ψ a = 0 from RingHom.mem_ker.mp ha, map_zero]
  -- `Spec (D ⧸ K)` is unipotent
  let ψb : (D ⧸ K) →ₐc[k] E ⧸ U := quotLiftBialgHom K ψ fun a ha => RingHom.mem_ker.mp ha
  have hUK : IsUnipotent k ((Spec ↧(D ⧸ K)).asOver (Spec ↧k)) := by
    rw [isUnipotent_iff_forall_isUnipotentPoint]
    intro y
    have hy : KillsIdeal k (D ⧸ K) (RingHom.ker ψb.toAlgHom.toRingHom) y := by
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have : a ∈ K := RingHom.mem_ker.mpr (RingHom.mem_ker.mp hz)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
    obtain ⟨e, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker ψb hy
    exact isUnipotentPoint_kPointsPullHom ψb (hUu e)
  -- `Spec (D ⧸ K)` is normal
  have hnorm : (ClosedSubgroupScheme.ofHopfIdeal k D K).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    obtain ⟨e, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker ψ hx
    obtain ⟨g', rfl⟩ := hf.1 g
    have hu : KillsIdeal k E U (kPointsPullHom (k := k) mkU e) := killsIdeal_kPointsPullHom_mk U e
    obtain ⟨e', he'⟩ := exists_kPointsPullHom_mk_eq U
      (killsIdeal_conj_of_isNormal U hN g' hu)
    have : kPointsPullHom (k := k) f g' * kPointsPullHom (k := k) ψ e *
        (kPointsPullHom (k := k) f g')⁻¹ = kPointsPullHom (k := k) ψ e' := by
      rw [← map_inv, kPointsPullHom_comp', MonoidHom.comp_apply, MonoidHom.comp_apply, he',
        map_mul, map_mul]
    rw [this]
    exact hpsi e'
  obtain ⟨-, -, -, hmaxD⟩ := unipotentRadical_spec (k := k) (A := D)
  have h5 := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp
    (hmaxD K hKD hnorm hUK)
  rw [hred] at h5
  -- `R_u(Spec E)(k)` lies in the finite kernel of `f`
  have hker : ∀ e : WithConv ((E ⧸ U) →ₐ[k] k),
      kPointsPullHom (k := k) mkU e ∈ (kPointsPullHom (k := k) f).ker := fun e =>
    MonoidHom.mem_ker.mpr (eq_one_of_killsIdeal_ker_counit fun a ha => hpsi e a (h5 ha))
  have := hf.2.to_subtype
  have : Finite (WithConv ((E ⧸ U) →ₐ[k] k)) :=
    Finite.of_injective (fun e => (⟨_, hker e⟩ :
      ((kPointsPullHom (k := k) f).ker : Set (WithConv (E →ₐ[k] k)))))
      (fun a b h => kPointsPullHom_mk_injective U (congrArg Subtype.val h))
  have : Finite ((E ⧸ U) →ₐ[k] k) := Finite.of_injective WithConv.toConv WithConv.toConv_injective
  have h1 := eq_one_of_finite_algHom_of_isDomain (k := k) (C := E ⧸ U) inferInstance
  have htriv : ∀ x : WithConv (E →ₐ[k] k), KillsIdeal k E U x → x = 1 := by
    intro x hx
    obtain ⟨p, rfl⟩ := exists_kPointsPullHom_mk_eq U hx
    rw [h1 p, map_one]
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one (k := k) U a ha
  · intro a ha
    refine mem_of_forall_killsIdeal (k := k) _ fun g hg => ?_
    rw [htriv g hg]
    exact ha

end Generic

section Projection

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- **R7: the connected projection of a connected reductive subgroup is reductive.** If
`X ≤ H(k)` has `Spec (A ⧸ I(X))` connected reductive (closedness of `X` is not needed), then
`π_C(X)` is reductive. -/
theorem isReductive_connectedProjection (C : GroupRootComponent I hred hT)
    {X : Subgroup (WithConv (A →ₐ[k] k))}
    [IsDomain (A ⧸ vanishingIdeal k A X)]
    (hXred : IsReductive k ((Spec ↧(A ⧸ vanishingIdeal k A X)).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧(A ⧸ connectedProjection I hred hT C X)).asOver (Spec ↧k)) := by
  set R := CentralProductRing I hred hT
  set φ := centralProductMul I hred hT
  set p := centralProductProjFactor I hred hT C
  set P := factorPreimage I hred hT X
  set Q := closureIdentityIdeal P
  set J := vanishingIdeal k A X
  set mkQ := Bialgebra.Quotient.mkBialgHom (R := k) Q
  have hiso := (isCentralIsogeny_centralProductMul I hred hT).1
  have hmap : P.map (kPointsPullHom (k := k) φ) = X :=
    Subgroup.map_comap_eq_self_of_surjective hiso.1 X
  -- `Y = (φ⁻¹X)°` is reductive
  have hJQ : ∀ a ∈ J, φ a ∈ Q := fun a ha => vanishingIdeal_le_closureIdentityIdeal P
    ((mem_vanishingIdeal_iff k R P _).mpr fun y hy => (mem_vanishingIdeal_iff k A X a).mp ha _ hy)
  let f : (A ⧸ J) →ₐc[k] R ⧸ Q := quotLiftBialgHom J (mkQ.comp φ)
    fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hJQ a ha)
  have hf : ∀ y, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)
      (kPointsPullHom (k := k) f y) = kPointsPullHom (k := k) φ (kPointsPullHom (k := k) mkQ y) :=
    fun y => rfl
  have hJp : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  have hsurj : Function.Surjective (kPointsPullHom (k := k) f) := by
    intro x
    have hx : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x ∈
        killSubgroup (k := k) (closureIdentityIdeal (P.map (kPointsPullHom (k := k) φ))) := by
      rw [hmap, mem_killSubgroup_iff]
      exact fun a ha => killsIdeal_kPointsPullHom_mk J x a
        (closureIdentityIdeal_le X J le_rfl (killsIdeal_one J) ha)
    obtain ⟨y0, hy0, hφy0⟩ := exists_mem_killSubgroup_closureIdentityIdeal_map φ P hx
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq Q ((mem_killSubgroup_iff _ _).mp hy0)
    exact ⟨y, kPointsPullHom_mk_injective J (by rw [hf]; exact hφy0)⟩
  have hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv ((R ⧸ Q) →ₐ[k] k))).Finite := by
    refine (hiso.2.preimage (kPointsPullHom_mk_injective Q).injOn).subset fun y hy => ?_
    change kPointsPullHom (k := k) φ (kPointsPullHom (k := k) mkQ y) = 1
    rw [← hf, MonoidHom.mem_ker.mp hy, map_one]
  have hY : IsReductive k ((Spec ↧(R ⧸ Q)).asOver (Spec ↧k)) :=
    isReductive_of_isIsogeny hXred f ⟨hsurj, hfin⟩
  -- `p_C : Y → π_C(X)` is surjective on `k`-points
  set cp := connectedProjection I hred hT C X
  let L := RingHom.ker (mkQ.comp p).toAlgHom.toRingHom
  have hLH : L.IsHopfIdeal k := isHopfIdeal_ker_bialgHom _
  have hLp : L.IsPrime := RingHom.ker_isPrime _
  have hcpL : cp ≤ L := by
    refine closureIdentityIdeal_le _ L (fun a ha => ?_) (killsIdeal_one L)
    refine RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (vanishingIdeal_le_closureIdentityIdeal P ((mem_vanishingIdeal_iff k R P _).mpr
        fun y hy => (mem_vanishingIdeal_iff k A _ a).mp ha _ ⟨y, hy, rfl⟩)))
  let f2 : (A ⧸ cp) →ₐc[k] R ⧸ Q := quotLiftBialgHom cp (mkQ.comp p)
    fun a ha => RingHom.mem_ker.mp (hcpL ha)
  refine isReductive_of_surjective_kPointsPullHom hY f2 fun z => ?_
  have hz : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) cp) z ∈
      killSubgroup (k := k) (closureIdentityIdeal (P.map (kPointsPullHom (k := k) p))) :=
    (mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk cp z)
  obtain ⟨y0, hy0, hpy0⟩ := exists_mem_killSubgroup_closureIdentityIdeal_map p P hz
  obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq Q ((mem_killSubgroup_iff _ _).mp hy0)
  exact ⟨y, kPointsPullHom_mk_injective cp hpy0⟩

/-- The Hopf map `k[H_C] → k[π_C(K)]` (restriction from the simple factor `H_C` to its closed
subgroup `π_C(K)`). -/
noncomputable def connectedProjectionQuotHom (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    (A ⧸ simpleFactorIdeal I hred hT C) →ₐc[k] (A ⧸ connectedProjection I hred hT C K) :=
  quotLiftBialgHom (simpleFactorIdeal I hred hT C)
    (Bialgebra.Quotient.mkBialgHom (R := k) (connectedProjection I hred hT C K))
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (simpleFactorIdeal_le_connectedProjection I hred hT C K ha)

theorem surjective_connectedProjectionQuotHom (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    Function.Surjective (connectedProjectionQuotHom I hred hT C K) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- The image of `connectedProjectionQuotHom C K` on `k`-points is
`connectedProjectionInFactor C K = π_C(K)(k) ≤ H_C(k)`. -/
theorem map_top_connectedProjectionQuotHom (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    (⊤ : Subgroup (WithConv ((A ⧸ connectedProjection I hred hT C K) →ₐ[k] k))).map
        (kPointsPullHom (k := k) (connectedProjectionQuotHom I hred hT C K)) =
      connectedProjectionInFactor I hred hT C K := by
  have he : ∀ z, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
      (simpleFactorIdeal I hred hT C)) (kPointsPullHom (k := k) (connectedProjectionQuotHom I hred hT C K) z) =
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
        (connectedProjection I hred hT C K)) z :=
    fun z => WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)
  ext g
  rw [connectedProjectionInFactor, Subgroup.mem_comap, mem_killSubgroup_iff]
  constructor
  · rintro ⟨z, -, rfl⟩
    rw [he]
    exact killsIdeal_kPointsPullHom_mk _ z
  · intro hg
    obtain ⟨z, hz⟩ := exists_kPointsPullHom_mk_eq _ hg
    exact ⟨z, trivial, kPointsPullHom_mk_injective _ ((he z).trans hz)⟩

/-- **R7, packaged for `SerreRankBoundCR`**: for `X ≤ H(k)` closed connected reductive, the
restriction `k[H_C] → k[π_C(X)]` is a surjective Hopf map onto a domain with reductive spectrum,
and its image on `k`-points is `π_C(X)(k) ≤ H_C(k)`. -/
theorem connectedProjectionQuotHom_spec (C : GroupRootComponent I hred hT)
    {X : Subgroup (WithConv (A →ₐ[k] k))}
    [IsDomain (A ⧸ vanishingIdeal k A X)]
    (hXred : IsReductive k ((Spec ↧(A ⧸ vanishingIdeal k A X)).asOver (Spec ↧k))) :
    Function.Surjective (connectedProjectionQuotHom I hred hT C X) ∧
      IsDomain (A ⧸ connectedProjection I hred hT C X) ∧
      IsReductive k ((Spec ↧(A ⧸ connectedProjection I hred hT C X)).asOver (Spec ↧k)) ∧
      (⊤ : Subgroup _).map (kPointsPullHom (k := k) (connectedProjectionQuotHom I hred hT C X)) =
        connectedProjectionInFactor I hred hT C X :=
  ⟨surjective_connectedProjectionQuotHom I hred hT C X, inferInstance,
    isReductive_connectedProjection I hred hT C hXred,
    map_top_connectedProjectionQuotHom I hred hT C X⟩

end Projection

end GroupScheme
end AlgebraicGeometry
