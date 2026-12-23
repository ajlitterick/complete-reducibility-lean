import AlgGroups.Structure.CitedIsogeny
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.CentreQuotient
import AlgGroups.Structure.DimRootBound
import AlgGroups.Structure.RootDatum.CorootOfRoots

/-!
# Isogenies which are surjective on the root spaces

Let `π : G' = Spec A' → G = Spec A` be a surjective homomorphism of connected groups with finite kernel, and let `G` be reductive with maximal torus `T`.

* `isMaxTorusIdeal_pushIdeal_of_ker`, `exists_maxTorus_comap_eq`: the images of maximal tori are maximal tori, and `T` is the image of a maximal torus.
* `algDim_eq_of_finite_ker`: `dim G' = dim G`.
* `IsCentralStep f I I'`: the conditions of `IsCentralIsogenyData` other than `G'` being simply connected.
* `isCentralStep_of_lie`: if `G` is semisimple and the root spaces of `G` lie in the image of `dπ`, then `π` is such an isogeny.
-/

universe u

open CategoryTheory AlgebraicGeometry ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

set_option linter.unusedSectionVars false

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
  {f : A →ₐc[k] A'}

/-- If the group of `k`-points of the kernel is finite, it is central. Nothing is said about the scheme-theoretic kernel, which need not be
central (Frobenius on `SL₂`). -/
theorem mem_center_of_finite_ker (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) {z : WithConv (A' →ₐ[k] k)}
    (hz : kPointsPullHom (k := k) f z = 1) : z ∈ Subgroup.center (WithConv (A' →ₐ[k] k)) :=
  Subgroup.mem_center_iff.2 fun g => (mul_comm_of_finite_normal _ hfin (MonoidHom.mem_ker.2 hz) g).symm

/-- The image of a maximal torus is a torus. -/
theorem isTorus_pushIdeal_of_isTorus (f : A →ₐc[k] A') (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] (hT' : IsMaxTorusIdeal k A' I') :
    IsTorus k ((Spec ↧(A ⧸ pushIdeal f I')).asOver (Spec ↧k)) := by
  have hpt : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (pushIdeal f I') y → ∃ x, KillsIdeal k A' I' x ∧ kPointsPullHom f x = y :=
    fun y hy => exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal f I' hy
  rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
  apply isSplitTorus_of_comm_connected_semisimple
  · intro g h
    obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal f I') g)
    obtain ⟨y, hy, hy'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal f I') h)
    apply kPointsPullHom_mk_injective (pushIdeal f I')
    rw [map_mul, map_mul, ← hx', ← hy', ← map_mul, ← map_mul, mul_comm_of_killsIdeal_isTorus I' hT'.isTorus hx hy]
  · intro g
    obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal f I') g)
    refine isSemisimplePoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (pushIdeal f I')) Ideal.Quotient.mk_surjective ?_
    rw [← hx']
    exact isSemisimplePoint_kPointsPullHom f (isSemisimplePoint_of_killsIdeal_isTorus I' hT'.isTorus hx)

/-- The image of a maximal torus under an isogeny is a maximal torus. -/
theorem isMaxTorusIdeal_pushIdeal_of_ker (hf : Function.Injective f) (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite)
    (hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k))) (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] (hT' : IsMaxTorusIdeal k A' I') :
    IsMaxTorusIdeal k A (pushIdeal f I') := by
  refine ⟨⟨inferInstance, inferInstance, isTorus_pushIdeal_of_isTorus f I' hT'⟩, fun J hJ hle => ?_⟩
  obtain ⟨hJh, hJd, hJT⟩ := hJ
  have := hJh
  have := hJd
  obtain ⟨r, ⟨eD⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hT'.isTorus
  obtain ⟨m, hm, hmc⟩ := CentreQuotient.exists_pow_central I' eD
  have hpow : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J y → KillsIdeal k A (pushIdeal f I') (y ^ m) := by
    intro y hy
    obtain ⟨x, rfl⟩ := kPointsPullHom_surjective_of_injective f hf y
    have hnorm : ∀ x' : WithConv (A' →ₐ[k] k), KillsIdeal k A J (kPointsPullHom f x') → ∀ h, KillsIdeal k A' I' h → KillsIdeal k A' I' (x' * h * x'⁻¹) := by
      intro x' hx' h hh
      have hh' : KillsIdeal k A J (kPointsPullHom f h) := fun b hb => (killsIdeal_kPointsPullHom_pushIdeal f I' hh) b (hle hb)
      have hcm := mul_comm_of_killsIdeal_isTorus J hJT hx' hh'
      have hz : x' * h * x'⁻¹ * h⁻¹ ∈ Subgroup.center (WithConv (A' →ₐ[k] k)) := by
        refine mem_center_of_finite_ker hfin ?_
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcm]
        group
      have := mul_mem ((mem_killSubgroup_iff I' _).2 (CentreQuotient.center_mem_torus hred' I' hT' _ hz)) ((mem_killSubgroup_iff I' _).2 hh)
      rw [mem_killSubgroup_iff] at this
      simpa using this
    have hxi : KillsIdeal k A J (kPointsPullHom f x⁻¹) := by
      rw [map_inv, ← mem_killSubgroup_iff]
      exact inv_mem ((mem_killSubgroup_iff _ _).2 hy)
    have h3 := hmc x (fun h hh => ⟨hnorm x hy h hh, by simpa using hnorm x⁻¹ hxi h hh⟩)
    have h4 := (centralizer_maximalTorus_kPoints_eq_self hred' I' hT'.isTorus hT'.forall_eq (x ^ m)).1 h3
    rw [← map_pow]
    exact killsIdeal_kPointsPullHom_pushIdeal f I' h4
  apply le_antisymm hle
  refine le_of_forall_killsIdeal (k := k) (pushIdeal f I') J (fun y hy => ?_)
  obtain ⟨s, hs, rfl⟩ := CentreQuotient.exists_pow_eq_of_killsIdeal_torus J hJT m hm y hy
  exact hpow s hs

/-- Every maximal torus of `G` is the image of a maximal torus of `G'`. -/
theorem exists_maxTorus_comap_eq (hf : Function.Injective f) (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite)
    (hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k))) {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) :
    ∃ I' : Ideal A', IsMaxTorusIdeal k A' I' ∧ I'.comap f = I := by
  obtain ⟨I₁, hT₁⟩ := exists_isMaxTorusIdeal (k := k) A'
  have := hT₁.isHopfIdeal
  have := hT₁.isDomain
  have hB : (⊥ : Ideal A).IsHopfIdeal k := by
    have h := isHopfIdeal_ker_bialgHom (BialgHom.id k A)
    rwa [show RingHom.ker (BialgHom.id k A).toAlgHom.toRingHom = ⊥ from (RingHom.injective_iff_ker_eq_bot _).1 fun _ _ h => h] at h
  have hD : IsDomain (A ⧸ (⊥ : Ideal A)) := (Ideal.Quotient.isDomain_iff_prime _).2 Ideal.isPrime_bot
  obtain ⟨q, -, h1, h2⟩ := BMR.exists_conj_of_isMaxTorusIdeal ⊥ (isMaxTorusIdeal_pushIdeal_of_ker hf hfin hred' I₁ hT₁) hT bot_le bot_le
  obtain ⟨g, rfl⟩ := kPointsPullHom_surjective_of_injective f hf q
  have hT₂ := hT₁.conj g⁻¹
  have := hT₂.isHopfIdeal
  have := hT₂.isDomain
  refine ⟨_, hT₂, ?_⟩
  have h3 : ∀ x : WithConv (A' →ₐ[k] k), KillsIdeal k A' (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I₁) x ↔ KillsIdeal k A' I₁ (g * x * g⁻¹) := fun x => by
    rw [killsIdeal_comap_conj_iff, inv_inv]
  refine le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun y hy => ?_) (le_of_forall_killsIdeal (k := k) _ (pushIdeal f _) fun y hy => ?_)
  · obtain ⟨x, hx, hx'⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal f I₁ (h1 y hy)
    have h4 : y = kPointsPullHom f (g⁻¹ * x * g) := by rw [map_mul, map_mul, hx', map_inv]; group
    rw [h4]
    refine killsIdeal_kPointsPullHom_pushIdeal f _ ((h3 _).2 ?_)
    rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]
  · obtain ⟨x, hx, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal f _ hy
    have h4 := h2 _ (killsIdeal_kPointsPullHom_pushIdeal f I₁ ((h3 _).1 hx))
    rwa [map_mul, map_mul, map_inv, show ∀ a b : WithConv (A →ₐ[k] k), a⁻¹ * (a * b * a⁻¹) * a = b from fun a b => by group] at h4

/-- Isogenies preserve the dimension. -/
theorem algDim_eq_of_finite_ker (hf : Function.Injective f) (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) :
    algDim A' = algDim A := by
  refine algDim_eq_of_injective f hf ?_
  set R := (kerIdeal f).radical
  have hR : R ≠ ⊤ := fun hh => kerIdeal_ne_top f (Ideal.radical_eq_top.1 hh)
  have : Nontrivial (A' ⧸ R) := Ideal.Quotient.nontrivial_iff.2 hR
  have : _root_.IsReduced (A' ⧸ R) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  rw [← algDim_quotient_radical, algDim_eq_zero_iff_finite_algHom (k := k)]
  have := hfin.to_subtype
  refine Finite.of_injective (β := (kPointsPullHom (k := k) f).ker) (fun p => ⟨WithConv.toConv (p.comp (Ideal.Quotient.mkₐ k R)), ?_⟩) fun p q h => ?_
  · refine MonoidHom.mem_ker.2 (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
    change p (Ideal.Quotient.mk R (f a)) = algebraMap k k (Coalgebra.counit (R := k) a)
    have h1 : f (a - algebraMap k A (Coalgebra.counit (R := k) a)) ∈ kerIdeal f := Ideal.mem_map_of_mem _ (by
      change Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
      rw [map_sub, Bialgebra.counit_algebraMap, sub_self])
    have h2 : Ideal.Quotient.mk R (f (a - algebraMap k A (Coalgebra.counit (R := k) a))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical h1)
    have h3 : f (algebraMap k A (Coalgebra.counit (R := k) a)) = algebraMap k A' (Coalgebra.counit (R := k) a) := AlgHomClass.commutes f _
    rw [map_sub, map_sub, h3, sub_eq_zero] at h2
    rw [h2]
    exact p.commutes _
  · refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_)
    exact AlgHom.congr_fun (congrArg WithConv.ofConv (congrArg Subtype.val h)) a

/-- `dim G ≤ dim T + |Φ(G, T)|` for `G` connected reductive. -/
theorem algDim_le_add_ncard_rootSet (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) : algDim A ≤ algDim (A ⧸ I) + (rootSet I hT.isTorus).ncard := by
  classical
  have hfin := finite_rootSet I hT.isTorus
  have : Module.Finite k (PointDerivation k A) := inferInstance
  have htop : (⊤ : Submodule k (PointDerivation k A)) ≤ pdWeightSpace I hT.isTorus 0 ⊔ hfin.toFinset.sup (fun α => pdWeightSpace I hT.isTorus α) := by
    rw [← iSup_pdWeightSpace I hT.isTorus]
    refine iSup_le fun α => ?_
    by_cases h0 : α = 0
    · subst h0; exact le_sup_left
    by_cases hb : pdWeightSpace I hT.isTorus α = ⊥
    · rw [hb]; exact bot_le
    · exact le_sup_of_le_right (Finset.le_sup (f := fun α => pdWeightSpace I hT.isTorus α) (hfin.mem_toFinset.mpr ⟨h0, hb⟩))
  have h1 : ∀ s : Finset (CharLattice k I), Module.finrank k ↥(s.sup (fun α => pdWeightSpace I hT.isTorus α)) ≤
      ∑ α ∈ s, Module.finrank k (pdWeightSpace I hT.isTorus α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have h2 : ∑ α ∈ hfin.toFinset, Module.finrank k (pdWeightSpace I hT.isTorus α) = (rootSet I hT.isTorus).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun α hα => finrank_pdWeightSpace_eq_one_of_mem_rootSet I hred hT α (hfin.mem_toFinset.mp hα)
  have h0 : Module.finrank k (pdWeightSpace I hT.isTorus 0) = algDim (A ⧸ I) := by
    rw [pdWeightSpace_zero_of_isReductive I hred hT, ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I), (pointDerivationQuotEquiv (k := k) I).finrank_eq]
  have h3 := Submodule.finrank_mono htop
  rw [finrank_top, algDim_eq_finrank_pointDerivation (k := k) (A := A)] at h3
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (pdWeightSpace I hT.isTorus 0) (hfin.toFinset.sup (fun α => pdWeightSpace I hT.isTorus α))
  have h5 := h1 hfin.toFinset
  omega

/-! ### Spans of the roots and of the coroots of a semisimple group -/

/-- In a semisimple group a multiple of every cocharacter lies in the span of the coroots. -/
theorem IsSemisimpleGroup.exists_smul_mem_corootSpan {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
    {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) (y : CocharLattice k I) :
    ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).coroot) := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have : Module.Finite ℤ (CocharLattice k I) := Module.Finite.equiv (addMonoidHomLequivInt (A := CharLattice k I) (B := ℤ) ℤ).symm
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, h1, h2⟩ := exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem _ y hcon
  obtain ⟨x, hx⟩ := (Module.evalEquiv ℤ (CharLattice k I)).surjective
    (φ.toIntLinearMap.comp (addMonoidHomLequivInt (A := CharLattice k I) (B := ℤ) ℤ).symm.toLinearMap)
  have h3 : ∀ z : CocharLattice k I, z x = φ z := fun z => by
    exact LinearMap.congr_fun hx (addMonoidHomLequivInt (A := CharLattice k I) (B := ℤ) ℤ z)
  have h4 : x = 0 := hss x fun i => by rw [h3]; exact h1 _ (Submodule.subset_span ⟨i, rfl⟩)
  apply h2
  rw [← h3, h4, map_zero]

/-- In a semisimple group a multiple of every character lies in the span of the roots. -/
theorem IsSemisimpleGroup.exists_smul_mem_rootSpan {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
    {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) (x : CharLattice k I) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ (rootSet I hT.isTorus) := by
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  have := finite_rootSet_subtype I hT
  by_contra hcon
  push Not at hcon
  obtain ⟨y, h1, h2⟩ := exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem _ x hcon
  obtain ⟨n, hn, h3⟩ := hss.exists_smul_mem_corootSpan (hred := hred) (hT := hT) y
  have h4 : n • (y : CocharLattice k I) = 0 := RootDatumCorrespondence.eq_zero_of_mem_corootSpan_of_forall_root (reductiveRootDatum I hred hT) h3 fun i => by
    change n • y i.1 = 0
    rw [h1 _ (Submodule.subset_span i.2), smul_zero]
  have h5 : n • y x = 0 := DFunLike.congr_fun h4 x
  exact h2 ((smul_eq_zero.1 h5).resolve_left hn)

section Step

variable (f) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k)))
  (hT : IsMaxTorusIdeal k A I) (hT' : IsMaxTorusIdeal k A' I') (hle : I ≤ I'.comap f)

/-- The conditions of `IsCentralIsogenyData` other than `G'` being simply connected. -/
def IsCentralStep : Prop :=
  I'.comap f = I ∧ Function.Injective f ∧ Set.BijOn (charLatticeRes f I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) ∧
    ∀ (i : rootSet I hT.isTorus) (i' : rootSet I' hT'.isTorus), charLatticeRes f I I' hle i.1 = i'.1 →
      ((reductiveRootDatum I' hred' hT').coroot i').comp (charLatticeRes f I I' hle) = (reductiveRootDatum I hred hT).coroot i ∧
        Set.BijOn (PointDerivation.map f) (pdWeightSpace I' hT'.isTorus i'.1) (pdWeightSpace I hT.isTorus i.1)

variable {f I I' hred hred' hT hT' hle}

/-- The maximal tori have the same dimension. -/
theorem algDim_torus_eq_of_finite_ker (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) (hI : I'.comap f = I) :
    algDim (A' ⧸ I') = algDim (A ⧸ I) := by
  refine algDim_eq_of_finite_ker (restrictHom_injective I' I hI) ?_
  refine Set.Finite.of_finite_image (f := kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I')) (hfin.subset ?_) (kPointsPullHom_mk_injective I').injOn
  rintro _ ⟨x, hx, rfl⟩
  refine MonoidHom.mem_ker.2 (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  exact AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.1 hx)) (Ideal.Quotient.mk I a)

/-- An isogeny onto a semisimple group whose differential is surjective on the root spaces is a central isogeny. -/
theorem isCentralStep_of_lie (hss : IsSemisimpleGroup I hred hT) (hf : Function.Injective f)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite) (hI : I'.comap f = I)
    (hlie : ∀ α ∈ rootSet I hT.isTorus, ∀ D ∈ pdWeightSpace I hT.isTorus α, ∃ D', PointDerivation.map f D' = D) :
    IsCentralStep f I I' hred hred' hT hT' hle := by
  have hresinj := charLatticeRes_injective f I I' hle hI
  have hlift : ∀ α ∈ rootSet I hT.isTorus, ∀ D ∈ pdWeightSpace I hT.isTorus α,
      ∃ D' ∈ pdWeightSpace I' hT'.isTorus (charLatticeRes f I I' hle α), PointDerivation.map f D' = D :=
    fun α hα D hD => by
      obtain ⟨D', rfl⟩ := hlie α hα D hD
      refine ⟨torusWeightProj I' hT'.isTorus (charLatticeRes f I I' hle α) D', LinearMap.mem_range_self _ _, ?_⟩
      rw [← torusWeightProj_map f I I' hle hT.isTorus hT'.isTorus hI]
      exact (mem_pdWeightSpace_iff I hT.isTorus α _).1 hD
  have hmaps : Set.MapsTo (charLatticeRes f I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) := fun α hα => by
    refine ⟨fun h0 => hα.1 (hresinj (h0.trans (map_zero _).symm)), fun hb => ?_⟩
    obtain ⟨D', h1, h2⟩ := hlift α hα _ (rootDer_mem_pdWeightSpace I hred hT hα)
    rw [hb, Submodule.mem_bot] at h1
    rw [h1, map_zero] at h2
    exact rootDer_ne_zero I hred hT hα h2.symm
  have hfT := algDim_torus_eq_of_finite_ker hfin hI
  have hcard : (rootSet I' hT'.isTorus).ncard ≤ (rootSet I hT.isTorus).ncard := by
    have h1 := algDim_le_add_ncard_rootSet I hred hT
    have h2 := algDim_add_ncard_rootSet_le I' hred' hT'
    rw [algDim_eq_of_finite_ker hf hfin, hfT] at h2
    omega
  have hbij : Set.BijOn (charLatticeRes f I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) := by
    refine ⟨hmaps, hresinj.injOn, ?_⟩
    have h1 : charLatticeRes f I I' hle '' rootSet I hT.isTorus = rootSet I' hT'.isTorus :=
      Set.eq_of_subset_of_ncard_le hmaps.image_subset (by rwa [Set.ncard_image_of_injective _ hresinj]) (finite_rootSet I' hT'.isTorus)
    exact h1.ge
  refine ⟨hI, hf, hbij, fun i i' hi => ⟨?_, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := weylRootDatum_s_smul I' hred' hT' i'.2
    refine reductiveRootDatum_coroot_eq_of_mapsTo I hred hT _ rfl (hss.exists_smul_mem_rootSpan (hred := hred)) i.2 ?_ fun x hx => ?_
    · change (weylRootDatum I' hred' hT').coroot i'.1 (charLatticeRes f I I' hle i.1) = 2
      rw [hi]; exact h2
    · obtain ⟨z, hz, hz'⟩ := hbij.surjOn (smul_mem_rootSet I' hT'.isTorus ((weylRootDatum I' hred' hT').s i'.1) (hbij.mapsTo hx))
      have h4 : z = x - (weylRootDatum I' hred' hT').coroot i'.1 (charLatticeRes f I I' hle x) • i.1 := hresinj (by
        rw [hz', map_sub, map_zsmul, hi]; exact h3 _)
      rw [h4] at hz
      exact hz
  · have h1 := finrank_pdWeightSpace_eq_one_of_mem_rootSet I' hred' hT' i'.1 i'.2
    rw [← hi] at h1 ⊢
    have hne : ∀ D' ∈ pdWeightSpace I' hT'.isTorus (charLatticeRes f I I' hle i.1), PointDerivation.map f D' = 0 → D' = 0 := fun D' hD' h0 => by
      obtain ⟨D₁, hD₁, h2⟩ := hlift i.1 i.2 _ (rootDer_mem_pdWeightSpace I hred hT i.2)
      have h3 : D₁ ≠ 0 := fun h => rootDer_ne_zero I hred hT i.2 (by rw [← h2, h, map_zero])
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨D₁, hD₁⟩ : pdWeightSpace I' hT'.isTorus (charLatticeRes f I I' hle i.1))
        (fun h => h3 (congrArg Subtype.val h))).1 h1 ⟨D', hD'⟩
      have h4 : c • D₁ = D' := congrArg Subtype.val hc
      rw [← h4, map_smul, h2] at h0
      rw [← h4, (smul_eq_zero.1 h0).resolve_right (rootDer_ne_zero I hred hT i.2), zero_smul]
    refine ⟨fun D' hD' => ?_, fun D₁ h₁ D₂ h₂ h => ?_, fun D hD => hlift i.1 i.2 D hD⟩
    · refine (mem_pdWeightSpace_iff I hT.isTorus _ _).2 ?_
      rw [torusWeightProj_map f I I' hle hT.isTorus hT'.isTorus hI, (mem_pdWeightSpace_iff I' hT'.isTorus _ _).1 hD']
    · exact sub_eq_zero.1 (hne _ (sub_mem h₁ h₂) (by rw [map_sub, h, sub_self]))

end Step

end GroupScheme
end AlgebraicGeometry
