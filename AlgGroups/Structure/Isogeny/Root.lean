import AlgGroups.Structure.BialgEquivTransport
import AlgGroups.Structure.CitedIsogeny
import AlgGroups.Structure.CitedIsomorphism
import AlgGroups.Structure.DerivedSemisimple
import AlgGroups.Structure.ImageReductive
import AlgGroups.Structure.Isogeny.ConnectedCosets
import AlgGroups.Structure.Lie.SubgroupRoots
import AlgGroups.Structure.SubgroupClassSurjective
import AlgGroups.Structure.SubgroupRankBound
import AlgGroups.Structure.TorusIndependenceSemisimple

/-!
# Isogenies which match the roots

Let `π : G̃ = Spec A' → G = Spec A` be a homomorphism with comorphism `f`, carrying a maximal torus `T̃` onto `T`.

* `ImageStable`, `imageStable_finite`, `imageStable_conn`: classes of subgroups stable under homomorphisms; finite
  subgroups and connected closed subgroups are examples.
* `finite_ker_of_algDim_eq_zero`, `algDim_eq_of_injective`, `algDim_kerIdeal_eq_zero`: kernels of dimension `0`.
* `IsRootIsogeny f I I'`: `π(T̃) = T`, `π` is surjective, `dim T̃ = dim T`, `π` matches the roots, and `dπ` maps
  root spaces onto root spaces. This holds for a central isogeny from a simply connected group
  (`IsCentralIsogenyData.isRootIsogeny`) and for an isomorphism (`isRootIsogeny_of_bialgEquiv`).
* `IsRootIsogeny.subgroupRootSet_iff`: for `T̃ ≤ H̃ ≤ G̃` and `H = π(H̃)`, the bijection of roots matches
  `Ψ(H̃, T̃)` and `Ψ(H, T)`.
* `IsCentralIsogenyData.isOfDynkinType`: `G̃` has the Dynkin type of `G`.
* `isReductive_of_finite_ker`: the source of an isogeny onto a reductive group is reductive.
* `map_identity_preimage`: `π((π⁻¹ Y)°) = Y` for `π` surjective and `Y` closed and connected.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Image-stable classes -/

/-- A class of subgroups is **stable under images** of homomorphisms `Spec B → Spec A`. -/
def ImageStable (k : Type u) [Field k] [IsAlgClosed k]
    (𝒞 : ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A],
      Subgroup (WithConv (A →ₐ[k] k)) → Prop) : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (B : Type u) [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (f : A →ₐc[k] B) (Z : Subgroup (WithConv (B →ₐ[k] k))),
    𝒞 B Z → 𝒞 A (Z.map (kPointsPullHom (k := k) f))

lemma imageStable_finite :
    ImageStable k fun A _ _ _ X => (X : Set (WithConv (A →ₐ[k] k))).Finite := by
  intro A _ _ _ B _ _ _ f Z h
  rw [Subgroup.coe_map]
  exact h.image _

/-- The image of a closed connected subgroup is closed and connected. -/
lemma imageStable_conn : ImageStable k fun _ _ _ _ X => IsConnectedClosedPoints X := by
  intro A _ _ _ B _ _ _ f Z h
  set J := vanishingIdeal k B Z with hJ
  have : J.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k B Z
  have : IsDomain (B ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).2 h.2
  let g : A →ₐc[k] (B ⧸ J) := (Bialgebra.Quotient.mkBialgHom (R := k) J).comp f
  let N : Ideal A := RingHom.ker g.toAlgHom.toRingHom
  have hN : N.IsHopfIdeal k := isHopfIdeal_ker_bialgHom g
  let g' : (A ⧸ N) →ₐc[k] (B ⧸ J) := quotLiftBialgHom N g fun a ha => ha
  have hg' : Function.Injective g' := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 hz
  have : IsDomain (A ⧸ N) := hg'.isDomain g'.toAlgHom.toRingHom
  have hs := kPointsPullHom_surjective_of_injective (k := k) g' hg'
  have hZ : Z.map (kPointsPullHom (k := k) f) = killSubgroup (k := k) N := by
    ext y
    rw [mem_killSubgroup_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ a ha
      have : f a ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 ha
      exact this z hz
    · intro hy
      obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq N hy
      obtain ⟨w, rfl⟩ := hs x
      refine ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) w,
        h.1 _ (killsIdeal_kPointsPullHom_mk J w), rfl⟩
  rw [hZ]
  exact isConnectedClosedPoints_killSubgroup_of_isDomain N

/-! ### Kernels and dimensions -/

section Kernel

variable {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

/-- The ideal of the scheme-theoretic kernel of `Spec C → Spec B`. -/
abbrev kerIdeal (g : B →ₐc[k] C) : Ideal C :=
  Ideal.map g.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)

omit [IsAlgClosed k] in
lemma kerIdeal_le_ker_counit (g : B →ₐc[k] C) :
    kerIdeal g ≤ RingHom.ker (Bialgebra.counitAlgHom k C).toRingHom := by
  refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
  have h := LinearMap.congr_fun g.counit_comp b
  exact h.trans hb

omit [IsAlgClosed k] in
lemma kerIdeal_ne_top (g : B →ₐc[k] C) : kerIdeal g ≠ ⊤ := fun h =>
  RingHom.ker_ne_top (Bialgebra.counitAlgHom k C).toRingHom
    (top_le_iff.1 (h ▸ kerIdeal_le_ker_counit g))

/-- A homomorphism whose kernel has dimension `0` has finite kernel on `k`-points. -/
lemma finite_ker_of_algDim_eq_zero [Algebra.FiniteType k C] (g : B →ₐc[k] C)
    (h : algDim (C ⧸ kerIdeal g) = 0) :
    ((kPointsPullHom (k := k) g).ker : Set (WithConv (C →ₐ[k] k))).Finite := by
  set R := (kerIdeal g).radical
  have hR : R ≠ ⊤ := fun hh => kerIdeal_ne_top g (Ideal.radical_eq_top.1 hh)
  have : Nontrivial (C ⧸ R) := Ideal.Quotient.nontrivial_iff.2 hR
  have : _root_.IsReduced (C ⧸ R) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hfin : Finite ((C ⧸ R) →ₐ[k] k) := by
    rw [← algDim_eq_zero_iff_finite_algHom, algDim_quotient_radical, h]
  refine (Set.finite_range fun p : (C ⧸ R) →ₐ[k] k =>
    WithConv.toConv (p.comp (Ideal.Quotient.mkₐ k R))).subset ?_
  intro x hx
  have hK : kerIdeal g ≤ RingHom.ker x.ofConv.toRingHom := by
    refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.1 hx)) b
    exact h1.trans hb
  have hKR : R ≤ RingHom.ker x.ofConv.toRingHom :=
    (Ideal.IsPrime.radical_le_iff (RingHom.ker_isPrime _)).2 hK
  exact ⟨Ideal.Quotient.liftₐ R x.ofConv fun a ha => hKR ha, by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl⟩

omit [IsAlgClosed k] in
/-- If `Spec C → Spec B` has kernel of dimension `0`, so has its restriction to a closed subgroup. -/
lemma algDim_kerIdeal_quot_eq_zero [Algebra.FiniteType k C] (g : B →ₐc[k] C)
    (h : algDim (C ⧸ kerIdeal g) = 0) (J : Ideal C) [J.IsHopfIdeal k] (N : Ideal B)
    [N.IsHopfIdeal k] (g' : (B ⧸ N) →ₐc[k] (C ⧸ J))
    (hg' : ∀ b, g' (Ideal.Quotient.mk N b) = Ideal.Quotient.mk J (g b)) :
    algDim ((C ⧸ J) ⧸ kerIdeal g') = 0 := by
  have : Nontrivial (C ⧸ kerIdeal g) := Ideal.Quotient.nontrivial_iff.2 (kerIdeal_ne_top g)
  have : Nontrivial ((C ⧸ J) ⧸ kerIdeal g') :=
    Ideal.Quotient.nontrivial_iff.2 (kerIdeal_ne_top g')
  rw [algDim_eq_zero_iff_moduleFinite (k := k)] at h ⊢
  let p : (C ⧸ kerIdeal g) →ₐ[k] ((C ⧸ J) ⧸ kerIdeal g') :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k (kerIdeal g')).comp (Ideal.Quotient.mkₐ k J)) (by
      intro a ha
      have hle : kerIdeal g ≤ RingHom.ker ((Ideal.Quotient.mkₐ k (kerIdeal g')).comp
          (Ideal.Quotient.mkₐ k J)).toRingHom := by
        refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
        change Ideal.Quotient.mk (kerIdeal g') (Ideal.Quotient.mk J (g b)) = 0
        rw [← hg', Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.mem_map_of_mem g'.toAlgHom.toRingHom ?_
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk N b) = 0
        rw [Bialgebra.Quotient.counit_mk]; exact hb
      exact hle ha)
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ c, rfl⟩
  exact Module.Finite.of_surjective p.toLinearMap hp

/-- `dim Spec C = dim Spec B` for `g : B → C` injective with kernel of dimension `0`. -/
lemma algDim_eq_of_injective [Algebra.FiniteType k B] [Algebra.FiniteType k C]
    [_root_.IsReduced C] (g : B →ₐc[k] C) (hg : Function.Injective g)
    (h : algDim (C ⧸ kerIdeal g) = 0) : algDim C = algDim B := by
  have h1 := algDim_eq_algDim_ker_add_algDim_image g
  have h2 : RingHom.ker g.toAlgHom.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).1 hg
  dsimp only at h1
  rw [h2, algDim_eq_of_ringEquiv (RingEquiv.quotientBot B)] at h1
  rw [← h1, h, zero_add]

/-- Conversely, if `g` is injective and the dimensions agree, the kernel has dimension `0`. -/
lemma algDim_kerIdeal_eq_zero [Algebra.FiniteType k B] [Algebra.FiniteType k C]
    [_root_.IsReduced C] (g : B →ₐc[k] C) (hg : Function.Injective g)
    (h : algDim C = algDim B) : algDim (C ⧸ kerIdeal g) = 0 := by
  have h1 := algDim_eq_algDim_ker_add_algDim_image g
  have h2 : RingHom.ker g.toAlgHom.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).1 hg
  dsimp only at h1
  rw [h2, algDim_eq_of_ringEquiv (RingEquiv.quotientBot B)] at h1
  change algDim (C ⧸ kerIdeal g) + _ = _ at h1
  omega

end Kernel

/-! ### Weight spaces under a homomorphism carrying `T̃` onto `T` -/

section Weights

variable {A A' : Type u} [CommRing A] [HopfAlgebra k A] [CommRing A'] [HopfAlgebra k A']
variable (f : A →ₐc[k] A') (I : Ideal A) [I.IsHopfIdeal k] (I' : Ideal A') [I'.IsHopfIdeal k]
  (hle : I ≤ I'.comap f)

variable (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
  (hT' : IsTorus k ((Spec ↧(A' ⧸ I')).asOver (Spec ↧k)))

/-- The part of `Lie H`, `H = Spec (A ⧸ J)`, without component in the zero weight space of `T`. -/
noncomputable def lieNonzero (J : Ideal A) : Submodule k (PointDerivation k A) :=
  pointDerivationKill (k := k) J ⊓ LinearMap.ker (torusWeightProj I hT 0)

variable {I I'}

/-- `dim Lie H = dim Lie T + dim (⨁_{α ≠ 0} (Lie H)_α)` for `T ≤ H` with `C_G(T) = T`. -/
lemma finrank_kill_eq [Algebra.FiniteType k A] (hC : centralizerIdeal k A I = I) {J : Ideal A}
    (hJ : J ≤ I) :
    Module.finrank k (pointDerivationKill (k := k) J) =
      Module.finrank k (pointDerivationKill (k := k) I) +
        Module.finrank k (lieNonzero I hT J) := by
  set p := (torusWeightProj I hT 0).domRestrict (pointDerivationKill (k := k) J)
  have h1 := LinearMap.finrank_range_add_finrank_ker p
  have hr : LinearMap.range p = pointDerivationKill (k := k) I := by
    rw [← hC, ← pdWeightSpace_zero I hT]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · intro D hD
      have hD' : D ∈ pointDerivationKill (k := k) J := by
        rw [pdWeightSpace_zero I hT, hC] at hD
        exact fun x hx => hD x (hJ hx)
      exact ⟨⟨D, hD'⟩, (mem_pdWeightSpace_iff I hT 0 D).1 hD⟩
  have hk : Module.finrank k (LinearMap.ker p) = Module.finrank k (lieNonzero I hT J) := by
    have : (LinearMap.ker p).map (pointDerivationKill (k := k) J).subtype =
        lieNonzero I hT J := by
      rw [lieNonzero, ← Submodule.map_comap_subtype]
      rfl
    rw [← this, Submodule.finrank_map_subtype_eq]
  rw [← h1, hr, hk]

/-- `dim Lie H = dim H` for `H = Spec (A ⧸ J)` reduced. -/
lemma finrank_kill_eq_algDim [Algebra.FiniteType k A] (J : Ideal A) [J.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] :
    Module.finrank k (pointDerivationKill (k := k) J) = algDim (A ⧸ J) := by
  rw [← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ J)]
  exact (pointDerivationQuotEquiv (k := k) J).finrank_eq.symm

end Weights

/-! ### Isogenies matching the roots -/

section RootIsogeny

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- The conditions on `π : G̃ = Spec A' → G = Spec A` (comorphism `f`) used to transfer examples:
`π(T̃) = T`, `π` is surjective, `dim T̃ = dim T`, `res` matches the roots, and `dπ` maps each root
space of `G̃` isomorphically onto the corresponding root space of `G`. -/
structure IsRootIsogeny (f : A →ₐc[k] A') (I : Ideal A) [I.IsHopfIdeal k]
    (I' : Ideal A') [I'.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hT' : IsTorus k ((Spec ↧(A' ⧸ I')).asOver (Spec ↧k))) (hle : I ≤ I'.comap f) : Prop where
  comap_eq : I'.comap f = I
  injective : Function.Injective f
  algDim_eq : algDim (A' ⧸ I') = algDim (A ⧸ I)
  bijOn_roots : Set.BijOn (charLatticeRes f I I' hle) (rootSet I hT) (rootSet I' hT')
  bijOn_space : ∀ α ∈ rootSet I hT, Set.BijOn (PointDerivation.map f)
    (pdWeightSpace I' hT' (charLatticeRes f I I' hle α)) (pdWeightSpace I hT α)

variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] {I' : Ideal A'} [I'.IsHopfIdeal k]
  {hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))}
  {hT' : IsTorus k ((Spec ↧(A' ⧸ I')).asOver (Spec ↧k))} {hle : I ≤ I'.comap f}

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain A'] in
/-- `dπ` is injective on the sum of the nonzero weight spaces. -/
lemma IsRootIsogeny.eq_zero_of_map_eq_zero (h : IsRootIsogeny f I I' hT hT' hle)
    {D : PointDerivation k A'} (hD : torusWeightProj I' hT' 0 D = 0)
    (h0 : PointDerivation.map f D = 0) : D = 0 := by
  refine ext_torusWeightProj I' hT' fun β => ?_
  rw [map_zero]
  by_cases hβ0 : β = 0
  · rw [hβ0, hD]
  by_contra hne
  have hβ : β ∈ rootSet I' hT' := ⟨hβ0, fun hbot => hne (by
    have := torusWeightProj_mem_pdWeightSpace I' hT' β D
    rwa [hbot, Submodule.mem_bot] at this)⟩
  obtain ⟨α, hα, rfl⟩ := h.bijOn_roots.surjOn hβ
  refine hne ((h.bijOn_space α hα).injOn (torusWeightProj_mem_pdWeightSpace I' hT' _ D)
    (Submodule.zero_mem _) ?_)
  rw [← torusWeightProj_map f I I' hle hT hT' h.comap_eq, h0, map_zero, map_zero]

omit [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A'] [IsDomain A'] in
/-- `dπ` maps the nonzero-weight part of `Lie H̃` into that of `Lie π(H̃)`. -/
lemma IsRootIsogeny.map_lieNonzero_le (h : IsRootIsogeny f I I' hT hT' hle) (J' : Ideal A')
    {J : Ideal A} (hJ : J ≤ J'.comap f) :
    (lieNonzero I' hT' J').map (PointDerivation.map f) ≤ lieNonzero I hT J := by
  rintro _ ⟨D, ⟨hD, hD0⟩, rfl⟩
  refine ⟨fun x hx => hD _ (hJ hx), ?_⟩
  refine LinearMap.mem_ker.2 ?_
  rw [torusWeightProj_map f I I' hle hT hT' h.comap_eq, map_zero,
    LinearMap.mem_ker.1 hD0, map_zero]

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain A'] in
lemma IsRootIsogeny.finrank_map_lieNonzero (h : IsRootIsogeny f I I' hT hT' hle) (J' : Ideal A') :
    Module.finrank k ((lieNonzero I' hT' J').map (PointDerivation.map f)) =
      Module.finrank k (lieNonzero I' hT' J') := by
  have hinj : Function.Injective ((PointDerivation.map f).domRestrict (lieNonzero I' hT' J')) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨D, hD⟩ h0
    exact Subtype.ext (h.eq_zero_of_map_eq_zero (LinearMap.mem_ker.1 hD.2) h0)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]

omit [IsDomain A] [Algebra.FiniteType k A'] [IsDomain A'] in
/-- `dπ` maps the sum of the nonzero weight spaces of `Lie G̃` onto that of `Lie G`. -/
lemma IsRootIsogeny.map_lieNonzero_bot (h : IsRootIsogeny f I I' hT hT' hle) :
    (lieNonzero I' hT' ⊥).map (PointDerivation.map f) = lieNonzero I hT ⊥ := by
  refine le_antisymm (h.map_lieNonzero_le ⊥ bot_le) ?_
  rintro D ⟨-, hD0⟩
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT (A := A)
  rw [← torusWeightProj_sum I hT hS D]
  refine Submodule.sum_mem _ fun α _ => ?_
  by_cases hα0 : α = 0
  · rw [hα0, LinearMap.mem_ker.1 hD0]; exact Submodule.zero_mem _
  by_cases hz : torusWeightProj I hT α D = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hmem := torusWeightProj_mem_pdWeightSpace I hT α D
  have hα : α ∈ rootSet I hT := ⟨hα0, fun hbot => hz (by
    rwa [hbot, Submodule.mem_bot] at hmem)⟩
  obtain ⟨E, hE, hED⟩ := (h.bijOn_space α hα).surjOn hmem
  refine ⟨E, ⟨fun x hx => ?_, ?_⟩, hED⟩
  · rw [(Ideal.mem_bot).1 hx]; exact E.toLinearMap.map_zero
  · exact LinearMap.mem_ker.2 (torusWeightProj_eq_zero_of_mem_pdWeightSpace I' hT'
      (h.bijOn_roots.mapsTo hα).1.symm hE)

/-- `dim G̃ = dim G`. -/
lemma IsRootIsogeny.algDim_eq_algDim (h : IsRootIsogeny f I I' hT hT' hle)
    [IsDomain (A ⧸ I)] [IsDomain (A' ⧸ I')]
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I') :
    algDim A' = algDim A := by
  have e1 := finrank_kill_eq hT hC (bot_le : (⊥ : Ideal A) ≤ I)
  have e2 := finrank_kill_eq hT' hC' (bot_le : (⊥ : Ideal A') ≤ I')
  have t1 : pointDerivationKill (k := k) (⊥ : Ideal A) = ⊤ := by
    refine eq_top_iff.mpr fun D _ x hx => ?_
    rw [(Ideal.mem_bot).mp hx]; exact D.toLinearMap.map_zero
  have t2 : pointDerivationKill (k := k) (⊥ : Ideal A') = ⊤ := by
    refine eq_top_iff.mpr fun D _ x hx => ?_
    rw [(Ideal.mem_bot).mp hx]; exact D.toLinearMap.map_zero
  rw [t1, finrank_top, algDim_eq_finrank_pointDerivation, finrank_kill_eq_algDim] at e1
  rw [t2, finrank_top, algDim_eq_finrank_pointDerivation, finrank_kill_eq_algDim] at e2
  rw [e1, e2, h.algDim_eq, ← h.map_lieNonzero_bot, h.finrank_map_lieNonzero]

/-- `ker π` has dimension `0`. -/
lemma IsRootIsogeny.algDim_ker (h : IsRootIsogeny f I I' hT hT' hle)
    [IsDomain (A ⧸ I)] [IsDomain (A' ⧸ I')]
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I') :
    algDim (A' ⧸ kerIdeal f) = 0 :=
  algDim_kerIdeal_eq_zero f h.injective (h.algDim_eq_algDim hC hC')

variable (f) in
/-- The comorphism of `π : H̃ → π(H̃)`, for `H̃ = Spec (A' ⧸ J')`. -/
noncomputable def restrictHom (J' : Ideal A') [J'.IsHopfIdeal k] (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : J'.comap f = J) : (A ⧸ J) →ₐc[k] (A' ⧸ J') :=
  quotLiftBialgHom J ((Bialgebra.Quotient.mkBialgHom (R := k) J').comp f)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.ge ha))

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
lemma restrictHom_injective (J' : Ideal A') [J'.IsHopfIdeal k] (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : J'.comap f = J) : Function.Injective (restrictHom f J' J hJ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz' : f a ∈ J' :=
    Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk J' (f a) = 0 from hz)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ.le hz')

/-- **Roots of `H̃` and of `π(H̃)`.** For `T̃ ≤ H̃ = Spec (A' ⧸ J')` connected and
`H = π(H̃) = Spec (A ⧸ J)`, `J = f⁻¹(J')`, a root `α` of `G` lies in `Ψ(H, T)` iff `res α` lies in
`Ψ(H̃, T̃)`. -/
theorem IsRootIsogeny.subgroupRootSet_iff (h : IsRootIsogeny f I I' hT hT' hle)
    [IsDomain (A ⧸ I)] [IsDomain (A' ⧸ I')]
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I')
    (J' : Ideal A') [J'.IsHopfIdeal k] [IsDomain (A' ⧸ J')] (hJI' : J' ≤ I')
    (J : Ideal A) [J.IsHopfIdeal k] (hJ : J'.comap f = J) {α : CharLattice k I}
    (hα : α ∈ rootSet I hT) :
    α ∈ subgroupRootSet k A I hT J ↔
      charLatticeRes f I I' hle α ∈ subgroupRootSet k A' I' hT' J' := by
  have hinjr := restrictHom_injective J' J hJ
  have : IsDomain (A ⧸ J) := hinjr.isDomain (restrictHom f J' J hJ).toAlgHom.toRingHom
  have hJI : J ≤ I := by
    rw [← hJ, ← h.comap_eq]; exact Ideal.comap_mono hJI'
  have hdim : algDim (A' ⧸ J') = algDim (A ⧸ J) :=
    algDim_eq_of_injective _ hinjr
      (algDim_kerIdeal_quot_eq_zero f (h.algDim_ker hC hC') J' J _ fun _ => rfl)
  have hmap : (lieNonzero I' hT' J').map (PointDerivation.map f) = lieNonzero I hT J := by
    apply Submodule.eq_of_le_of_finrank_eq (h.map_lieNonzero_le J' hJ.ge)
    rw [h.finrank_map_lieNonzero]
    have e1 := finrank_kill_eq hT hC hJI
    have e2 := finrank_kill_eq hT' hC' hJI'
    rw [finrank_kill_eq_algDim, finrank_kill_eq_algDim] at e1 e2
    have := h.algDim_eq
    omega
  have hα' := h.bijOn_roots.mapsTo hα
  constructor
  · rintro ⟨-, hne⟩
    refine ⟨hα'.1, ?_⟩
    obtain ⟨D, ⟨hDα, hDJ⟩, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hDn : D ∈ lieNonzero I hT J := ⟨hDJ, LinearMap.mem_ker.2
      (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT hα.1.symm hDα)⟩
    rw [← hmap] at hDn
    obtain ⟨E, ⟨hEJ, hE0⟩, rfl⟩ := hDn
    obtain ⟨E₁, hE₁, hE₁D⟩ := (h.bijOn_space α hα).surjOn hDα
    have hEE : E - E₁ = 0 := by
      refine h.eq_zero_of_map_eq_zero ?_ (by rw [map_sub, hE₁D, sub_self])
      rw [map_sub, LinearMap.mem_ker.1 hE0,
        torusWeightProj_eq_zero_of_mem_pdWeightSpace I' hT' hα'.1.symm hE₁, sub_zero]
    rw [← sub_eq_zero.1 hEE] at hE₁
    refine Submodule.ne_bot_iff _ |>.2 ⟨E, ⟨hE₁, hEJ⟩, ?_⟩
    rintro rfl
    exact hD0 (map_zero _)
  · rintro ⟨-, hne⟩
    refine ⟨hα.1, ?_⟩
    obtain ⟨E, ⟨hEα, hEJ⟩, hE0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine Submodule.ne_bot_iff _ |>.2 ⟨PointDerivation.map f E,
      ⟨(h.bijOn_space α hα).mapsTo hEα, fun x hx => hEJ _ (hJ.ge hx)⟩, fun h0 => hE0 ?_⟩
    exact h.eq_zero_of_map_eq_zero
      (torusWeightProj_eq_zero_of_mem_pdWeightSpace I' hT' hα'.1.symm hEα) h0

end RootIsogeny

/-! ### Isomorphisms -/

section Iso

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

omit [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- An isomorphism carrying `T'` onto `T` satisfies the conditions `IsRootIsogeny`. -/
lemma isRootIsogeny_of_bialgEquiv (e : A ≃ₐc[k] B) (I : Ideal A) [I.IsHopfIdeal k]
    (I' : Ideal B) [I'.IsHopfIdeal k] (hII' : ∀ a, a ∈ I ↔ e a ∈ I')
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hT' : IsTorus k ((Spec ↧(B ⧸ I')).asOver (Spec ↧k)))
    (hle : I ≤ I'.comap e.toBialgHom) : IsRootIsogeny e.toBialgHom I I' hT hT' hle where
  comap_eq := by ext a; exact (hII' a).symm
  injective := e.injective
  algDim_eq := (algDim_eq_of_ringEquiv (quotEquivOfIff e I I' hII').toAlgEquiv.toRingEquiv).symm
  bijOn_roots := by
    refine ⟨fun α hα => (mem_rootSet_iff_charLatticeEquivOfIff e I I' hII' hT hT' α).2 hα,
      (charLatticeEquivOfIff e I I' hII').injective.injOn, fun β hβ => ?_⟩
    rw [← charLatticeEquivOfIff_image_rootSet e I I' hII' hT hT'] at hβ
    exact hβ
  bijOn_space := by
    intro α _
    have hw := torusWeightProj_map_bialgEquiv e I I' hII' hT hT' α
    refine ⟨fun D hD => ?_, fun D _ E _ hDE => ?_, fun D hD => ?_⟩
    · rw [SetLike.mem_coe, mem_pdWeightSpace_iff] at hD ⊢
      exact (hw D).trans (congrArg _ hD)
    · rw [← pointDerivation_map_map_symm e D, ← pointDerivation_map_map_symm e E]
      exact congrArg _ hDE
    · refine ⟨PointDerivation.map e.symm.toBialgHom D, ?_, pointDerivation_map_symm_map e D⟩
      rw [SetLike.mem_coe, mem_pdWeightSpace_iff] at hD ⊢
      have h1 := hw (PointDerivation.map e.symm.toBialgHom D)
      rw [pointDerivation_map_symm_map, hD] at h1
      have h2 := congrArg (PointDerivation.map e.symm.toBialgHom) h1
      rw [pointDerivation_map_map_symm] at h2
      exact h2.symm

end Iso

/-! ### Central isogenies from a simply connected group -/

section Isogeny

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
  {hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k))}
  {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

/-- `Y(T̃) → Y(T)`, `y ↦ π ∘ y`, is injective: some nonzero multiple of each character of `T̃` is a
sum of roots, and the roots of `G̃` come from characters of `T`. -/
lemma cochar_comp_res_injective (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    {y : CocharLattice k I'} (hy : y.comp (charLatticeRes f I I' hle) = 0) : y = 0 := by
  classical
  obtain ⟨-, -, hsc, hbij, -⟩ := h
  have : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
  have : Fintype (rootSet I' hT'.isTorus) := Fintype.ofFinite _
  have : Module.Free ℤ (CharLattice k I') := free_charLattice I' hT'.isTorus
  have : Module.Finite ℤ (CharLattice k I') := moduleFinite_charLattice I' hT'.isTorus
  have hss : TorusIndependenceSemisimple.IsSemisimple (reductiveRootDatum I' hred' hT') :=
    fun x hx => eq_zero_of_coroot_eq_zero_of_isSimplyConnected I' hred' hT' hsc x hx
  have ht := TorusIndependenceSemisimple.rootSpanTorsion_of_semisimple _ hss
  refine AddMonoidHom.ext fun (x : CharLattice k I') => ?_
  obtain ⟨a, ha, hax⟩ := ht x
  have hker : (reductiveRootDatum I' hred' hT').rootSpan ℤ ≤ LinearMap.ker y.toIntLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨α, _, hαi⟩ := hbij.surjOn i.2
    change y i.1 = 0
    rw [← hαi]
    exact DFunLike.congr_fun hy α
  have h0 : y (a • x) = 0 := hker hax
  rw [map_zsmul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left ha

/-- A central isogeny from a simply connected group satisfies `IsRootIsogeny`. -/
theorem _root_.AlgebraicGeometry.GroupScheme.IsCentralIsogenyData.isRootIsogeny
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle) :
    IsRootIsogeny f I I' hT.isTorus hT'.isTorus hle where
  comap_eq := h.1
  injective := h.2.1
  algDim_eq := by
    have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
    have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
    have : Module.Free ℤ (CharLattice k I') := free_charLattice I' hT'.isTorus
    have : Module.Finite ℤ (CharLattice k I') := moduleFinite_charLattice I' hT'.isTorus
    have : Module.Finite ℤ (CocharLattice k I) := moduleFinite_cocharLattice I hT.isTorus
    apply le_antisymm
    · rw [← finrank_cocharLattice_eq_algDim I' hT'.isTorus,
        ← finrank_cocharLattice_eq_algDim I hT.isTorus]
      let L : CocharLattice k I' →ₗ[ℤ] CocharLattice k I :=
        { toFun := fun y => y.comp (charLatticeRes f I I' hle)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := L)
        ((injective_iff_map_eq_zero L).2 fun y hy => cochar_comp_res_injective h hy)
    · rw [← finrank_charLattice_eq_algDim I' hT'.isTorus,
        ← finrank_charLattice_eq_algDim I hT.isTorus]
      exact LinearMap.finrank_le_finrank_of_injective
        (f := (charLatticeRes f I I' hle).toIntLinearMap)
        (charLatticeRes_injective f I I' hle h.1)
  bijOn_roots := h.2.2.2.1
  bijOn_space := fun α hα =>
    (h.2.2.2.2 ⟨α, hα⟩ ⟨_, h.2.2.2.1.mapsTo hα⟩ rfl).2

/-- **A simply connected cover has the same Dynkin type.** -/
theorem _root_.AlgebraicGeometry.GroupScheme.IsCentralIsogenyData.isOfDynkinType
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle) {t : SimpleDynkinType}
    (ht : IsOfDynkinType I hred hT t) : IsOfDynkinType I' hred' hT' t := by
  classical
  let P := reductiveRootDatum I hred hT
  let P' := reductiveRootDatum I' hred' hT'
  obtain ⟨b, e, he⟩ : ∃ (b : P.Base) (e : Fin t.rank ≃ b.support),
    b.cartanMatrix.submatrix e e = t.cartanMatrix := ht
  let res : CharLattice k I →ₗ[ℤ] CharLattice k I' := (charLatticeRes f I I' hle).toIntLinearMap
  have hres : Function.Injective res := charLatticeRes_injective f I I' hle h.1
  let L : CocharLattice k I' →ₗ[ℤ] CocharLattice k I :=
    { toFun := fun y => y.comp (charLatticeRes f I I' hle)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L :=
    (injective_iff_map_eq_zero L).2 fun y hy => cochar_comp_res_injective h hy
  let σ : rootSet I hT.isTorus ≃ rootSet I' hT'.isTorus := h.2.2.2.1.equiv
  have hσ : ∀ i, P'.root (σ i) = res (P.root i) := fun i => rfl
  have hσ' : ∀ i, L (P'.coroot (σ i)) = P.coroot i := fun i => (h.2.2.2.2 i (σ i) rfl).1
  have himg : P'.root '' (σ '' b.support) = res '' (P.root '' b.support) := by
    rw [Set.image_image, Set.image_image]; exact Set.image_congr fun i _ => hσ i
  have himg' : L '' (P'.coroot '' (σ '' b.support)) = P.coroot '' b.support := by
    rw [Set.image_image, Set.image_image]; exact Set.image_congr fun i _ => hσ' i
  have hcl : ∀ x, x ∈ AddSubmonoid.closure (P.root '' b.support) →
      res x ∈ AddSubmonoid.closure (P'.root '' (σ '' b.support)) := fun x hx => by
    rw [himg]
    have := AddSubmonoid.mem_map_of_mem res.toAddMonoidHom hx
    rwa [AddMonoidHom.map_mclosure] at this
  have hcl' : ∀ y, L y ∈ AddSubmonoid.closure (P.coroot '' b.support) →
      y ∈ AddSubmonoid.closure (P'.coroot '' (σ '' b.support)) := fun y hy => by
    rw [← himg'] at hy
    have hy' : L y ∈ (AddSubmonoid.closure (P'.coroot '' (σ '' b.support))).map
        L.toAddMonoidHom := by rw [AddMonoidHom.map_mclosure]; exact hy
    obtain ⟨z, hz, hzy⟩ := hy'
    rwa [← hL hzy]
  let b' : P'.Base :=
    { support := b.support.map σ.toEmbedding
      linearIndepOn_root := by
        rw [Finset.coe_map]
        refine LinearIndepOn.image_of_comp (f := σ) (g := P'.root) ?_
        exact (b.linearIndepOn_root.map_injOn res hres.injOn)
      linearIndepOn_coroot := by
        rw [Finset.coe_map]
        refine LinearIndepOn.image_of_comp (f := σ) (g := P'.coroot) ?_
        refine LinearIndependent.of_comp L ?_
        have hfun : (L ∘ fun x : (b.support : Set (rootSet I hT.isTorus)) =>
            (P'.coroot ∘ σ) x) = fun x => P.coroot x.1 := funext fun i => hσ' i
        rw [hfun]
        exact b.linearIndepOn_coroot
      root_mem_or_neg_mem := fun i => by
        obtain ⟨i, rfl⟩ := σ.surjective i
        rw [Finset.coe_map]
        refine (b.root_mem_or_neg_mem i).imp (fun hi => hcl _ hi) fun hi => ?_
        have := hcl _ hi
        rwa [map_neg] at this
      coroot_mem_or_neg_mem := fun i => by
        obtain ⟨i, rfl⟩ := σ.surjective i
        rw [Finset.coe_map]
        refine (b.coroot_mem_or_neg_mem i).imp (fun hi => hcl' _ ?_) fun hi => hcl' _ ?_
        · rw [hσ']; exact hi
        · rw [map_neg, hσ']; exact hi }
  let es : b.support ≃ b'.support := σ.subtypeEquiv fun i => by simp [b']
  refine ⟨b', e.trans es, ?_⟩
  rw [← he]
  ext s u
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  have key : P'.pairing (σ (e s)) (σ (e u)) = P.pairing (e s) (e u) := by
    rw [reductiveRootDatum_pairing_eq_coroot_root, reductiveRootDatum_pairing_eq_coroot_root]
    exact DFunLike.congr_fun (hσ' (e u)) (P.root (e s))
  have h1 : ∀ i j, b'.cartanMatrix i j = P'.pairing i j := fun i j => by
    rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    exact P'.algebraMap_pairingIn ℤ _ _
  have h2 : ∀ i j, b.cartanMatrix i j = P.pairing i j := fun i j => by
    rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def]
    exact P.algebraMap_pairingIn ℤ _ _
  rw [h1, h2]
  exact key

end Isogeny

/-! ### Inverse images under an isogeny -/

section Lift

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- **The source of an isogeny onto a reductive group is reductive.** `R_u(Spec A')` has connected
normal unipotent image in the reductive group `Spec A`, which is trivial; so `R_u(Spec A')` lies in
the finite kernel, and is trivial. -/
theorem isReductive_of_finite_ker (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (g : A →ₐc[k] A') (hg : Function.Injective g)
    (hfin : ((kPointsPullHom (k := k) g).ker : Set (WithConv (A' →ₐ[k] k))).Finite) :
    IsReductive k ((Spec ↧A').asOver (Spec ↧k)) := by
  rw [isReductive_iff_unipotentRadical_trivial]
  obtain ⟨hD, hN, hU, -⟩ := unipotentRadical_spec (k := k) (A := A')
  set U := unipotentRadicalIdeal k A'
  have hUu : ∀ y : WithConv ((A' ⧸ U) →ₐ[k] k), IsUnipotentPoint y :=
    (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A' ⧸ U)).mp hU
  set π := kPointsPullHom (k := k) g
  have hs : Function.Surjective π := kPointsPullHom_surjective_of_injective g hg
  set V := (killSubgroup (k := k) U).map π with hV
  have hVc : IsConnectedClosedPoints V :=
    imageStable_conn A A' g _ (isConnectedClosedPoints_killSubgroup_of_isDomain U)
  set M := vanishingIdeal k A V with hM
  have : M.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A V
  have : IsDomain (A ⧸ M) := (Ideal.Quotient.isDomain_iff_prime M).2 hVc.2
  have hMc : ∀ (c : WithConv (A →ₐ[k] k)) (a : A), a ∈ M → conjAlgEquiv c a ∈ M := by
    intro c a ha
    rw [hM, mem_vanishingIdeal_iff] at ha ⊢
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, rfl⟩ := hs c
    have h1 := ha (π (d * x * d⁻¹)) ⟨_, (mem_killSubgroup_iff _ _).2
      (killsIdeal_conj_of_isNormal U hN d ((mem_killSubgroup_iff _ _).1 hx)), rfl⟩
    rw [map_mul, map_mul, map_inv] at h1
    exact (ofConv_conjAlgEquiv_apply _ _ _).trans h1
  have hredM : IsReductive k ((Spec ↧(A ⧸ M)).asOver (Spec ↧k)) :=
    isReductive_of_conjAlgEquiv_mem hred M hMc
  have htriv : ∀ x, KillsIdeal k A' U x → π x = 1 := by
    intro x hx
    have hxV : KillsIdeal k A M (π x) := fun a ha =>
      (mem_vanishingIdeal_iff _ _ _ _).1 ha _ ⟨x, (mem_killSubgroup_iff _ _).2 hx, rfl⟩
    obtain ⟨m, hm⟩ := exists_kPointsPullHom_mk_eq M hxV
    rw [← hm]
    refine kPointsPullHom_eq_one_of_isUnipotentPoint hredM _ (fun n => ?_) m
    obtain ⟨y, hy, hyn⟩ := hVc.1 _ (killsIdeal_kPointsPullHom_mk M n)
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq U ((mem_killSubgroup_iff _ _).1 hy)
    rw [← hyn]
    exact isUnipotentPoint_kPointsPullHom _ (isUnipotentPoint_kPointsPullHom _ (hUu z))
  have hbot := killSubgroup_eq_bot_of_finite U (hfin.subset fun x hx =>
    MonoidHom.mem_ker.2 (htriv x ((mem_killSubgroup_iff _ _).1 hx)))
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one (k := k) U a ha
  · intro a ha
    refine mem_of_forall_killsIdeal (k := k) _ fun x hx => ?_
    have : x ∈ killSubgroup (k := k) U := (mem_killSubgroup_iff _ _).2 hx
    rw [hbot, Subgroup.mem_bot] at this
    rw [this]
    exact ha

omit [IsDomain A] in
/-- For `π : Spec A' → Spec A` surjective and `Y ≤ G(k)` closed connected, `π((π⁻¹ Y)°) = Y`. -/
lemma map_identity_preimage (g : A →ₐc[k] A') (hg : Function.Injective g)
    {Y : Subgroup (WithConv (A →ₐ[k] k))} (hY : IsConnectedClosedPoints Y) :
    (killSubgroup (k := k) (closureIdentityIdeal (Y.comap (kPointsPullHom (k := k) g)))).map
      (kPointsPullHom (k := k) g) = Y := by
  set π := kPointsPullHom (k := k) g
  set P := Y.comap π
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine hY.1 _ fun b hb => ?_
    refine (mem_killSubgroup_iff _ _).1 hx (g b) (vanishingIdeal_le_closureIdentityIdeal P ?_)
    rw [mem_vanishingIdeal_iff] at hb ⊢
    exact fun p hp => hb _ hp
  · classical
    obtain ⟨F, hF⟩ := CentreQuotient.kills_coset P
    refine le_of_finite_cosets hY
      (imageStable_conn A A' g _ (isConnectedClosedPoints_killSubgroup_of_isDomain _)).1
      (F.image π) fun y hy => ?_
    obtain ⟨x, rfl⟩ := kPointsPullHom_surjective_of_injective g hg y
    obtain ⟨h, hh, hq⟩ := hF x hy
    exact ⟨π h, Finset.mem_image_of_mem _ hh, h⁻¹ * x, (mem_killSubgroup_iff _ _).2 hq, by
      rw [map_mul, map_inv]⟩

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain A'] in
/-- If `π(T̃) ≤ H` with `T̃ = Spec (A' ⧸ I')` connected, then `T̃ ≤ (π⁻¹ H)°`. -/
lemma closureIdentityIdeal_comap_le (g : A →ₐc[k] A') (J : Ideal A) [J.IsHopfIdeal k]
    (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] (hle : J ≤ I'.comap g) :
    closureIdentityIdeal ((killSubgroup (k := k) J).comap (kPointsPullHom (k := k) g)) ≤ I' := by
  have : I'.IsPrime := (Ideal.Quotient.isDomain_iff_prime I').1 inferInstance
  refine closureIdentityIdeal_le _ I' (fun a ha => ?_) (killsIdeal_one _)
  refine mem_of_forall_killsIdeal (k := k) I' fun x hx => ?_
  have hxP : x ∈ (killSubgroup (k := k) J).comap (kPointsPullHom (k := k) g) := by
    rw [Subgroup.mem_comap, mem_killSubgroup_iff]
    exact fun b hb => hx (g b) (hle hb)
  exact (mem_vanishingIdeal_iff _ _ _ _).1 ha x hxP

end Lift

end GroupScheme
end AlgebraicGeometry
