import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Kempf.RationalRep
import AlgGroups.Structure.Radical.Commuting
import AlgGroups.Structure.SimpleFactors.Generation
import AlgGroups.Structure.Subgroups.NormalisedReductive

/-!
# Nondegeneracy tested on cocharacters

The identity component of the kernel of a rational representation is a
connected normal subgroup. When the ambient group is reductive this kernel
component is reductive too. If the cocharacters in the kernel are
central, the centraliser of a maximal torus of the kernel component
is the whole component.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]
  [IsAlgClosed k] [Algebra.FiniteType k B]
  {V : Type u} [AddCommGroup V] [Module k V]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "inc" I:max => kPointsPullHom (k := k)
  (Bialgebra.Quotient.mkBialgHom (R := k) I)

private theorem isTorus_of_central_cochars [IsDomain B]
    (hB : IsReductive k (Spec[k] B))
    (ht : ∀ c : Cocharacter k (Spec[k] B), ∀ t : kˣ, cocharEval c t ∈ Subgroup.center (Pt B)) :
    IsTorus k (Spec[k] B) := by
  obtain ⟨I,hI⟩ := exists_isMaxTorusIdeal (k := k) B
  have := hI.isHopfIdeal
  have := hI.isDomain
  obtain ⟨c,hc⟩ := exists_cochar_centraliser_isTorus_eq_dynamicLevi I hI.isTorus
  rw [centraliserIdeal_maximalTorus_eq_self hB I hI] at hc
  have h0 (a : B) : a ∈ I ↔ a = 0 := by
    refine ⟨fun ha => ?_,fun h => h ▸ I.zero_mem⟩
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    have hx : KillsIdeal k B I x := by
      rw [hc,killsIdeal_dynamicLeviIdeal_iff_commute]
      intro t
      exact (Subgroup.mem_center_iff.mp (ht c t) x).symm
    exact hx a ha
  let e := quotBialgEquivOfSurjective I (BialgHom.id k B) Function.surjective_id (fun a => (h0 a).symm)
  exact isTorus_of_bialgEquiv e.symm hI.isTorus

private theorem ker_action_on_closure {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : Representation k (Pt B) W)
    (hρ : IsRational ρ) (g : Pt B) (hg : KillsIdeal k B (closureIdentityIdeal ρ.ker) g) :
    ρ g = 1 := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨a,ha⟩ := hρ l x
  have hz : a - algebraMap k B (l x) ∈ vanishingIdeal k B ρ.ker := by
    intro y hy
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,← ha,MonoidHom.mem_ker.mp hy]
    exact sub_self _
  have h := hg _ (vanishingIdeal_le_closureIdentityIdeal _ hz)
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,← ha] at h
  rw [map_sub]
  exact h

private theorem kernel_component_reductive {W : Type*} [AddCommGroup W] [Module k W]
    (hB : IsReductive k (Spec[k] B)) (ρ : Representation k (Pt B) W)
    [(closureIdentityIdeal ρ.ker).IsHopfIdeal k] :
    IsReductive k (Spec[k] (B ⧸ closureIdentityIdeal ρ.ker)) :=
  isReductive_quotient_of_normal _ hB (fun g _ hx =>
    conj_mem_killSubgroup_closureIdentityIdeal (fun y hy => ρ.normal_ker.conj_mem y hy g) hx)

/-- A rational representation of a reductive group is nondegenerate
when every kernel cocharacter is central. -/
theorem nondegenerate_of_central_kernel_cochars
    (hB : IsReductive k (Spec[k] B)) (ρ : Representation k (Pt B) V)
    (hρ : IsRational ρ)
    (ht : ∀ c : Cocharacter k (Spec[k] B), (∀ t : kˣ, ρ (cocharEval c t) = 1) →
      ∀ t : kˣ, cocharEval c t ∈ Subgroup.center (Pt B)) :
    IsTorusIdeal k B (closureIdentityIdeal ρ.ker) := by
  let J := closureIdentityIdeal ρ.ker
  have : J.IsHopfIdeal k := isHopfIdeal_closureIdentityIdeal _
  have : IsDomain (B ⧸ J) := isDomain_closureIdentityIdeal _
  have hJ := kernel_component_reductive hB ρ
  refine ⟨inferInstance,inferInstance,isTorus_of_central_cochars hJ ?_⟩
  intro c t
  let d := cocharPush (Bialgebra.Quotient.mkBialgHom (R := k) J) c
  have he (s : kˣ) : cocharEval d s = inc J (cocharEval c s) := by
    exact (kPointsPullHom_cocharEval_map _ c s).symm
  have hc : cocharEval d t ∈ Subgroup.center (Pt B) := by
    apply ht d _ t
    intro s
    rw [he]
    exact ker_action_on_closure ρ hρ _ (killsIdeal_kPointsPullHom_mk J _)
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply kPointsPullHom_mk_injective J
  rw [map_mul,map_mul,← he]
  exact Subgroup.mem_center_iff.mp hc _

/-- Nondegeneracy follows if no nonidentity element of a contracting
group lies in the kernel. This version also applies when the ambient
reductive group is disconnected. -/
theorem nondegenerate_of_uni_kernel {W : Type*} [AddCommGroup W] [Module k W]
    (hB : IsReductive k (Spec[k] B)) (ρ : Representation k (Pt B) W)
    (hρ : IsRational ρ)
    (hu : ∀ c : Cocharacter k (Spec[k] B), ∀ x ∈ uniSubgroup k k c, ρ x = 1 → x = 1) :
    IsTorusIdeal k B (closureIdentityIdeal ρ.ker) := by
  let J := closureIdentityIdeal ρ.ker
  have : J.IsHopfIdeal k := isHopfIdeal_closureIdentityIdeal _
  have : IsDomain (B ⧸ J) := isDomain_closureIdentityIdeal _
  have hJ := kernel_component_reductive hB ρ
  obtain ⟨I,hI⟩ := exists_isMaxTorusIdeal (k := k) (B ⧸ J)
  have := hI.isHopfIdeal
  have := hI.isDomain
  have hall : ⊤ ≤ killSubgroup (k := k) I := by
    rw [← closure_killSubgroup_union_rootPtSet_eq_top I hJ hI,Subgroup.closure_le]
    rintro g (hg | ⟨α,hα,a,rfl⟩)
    · exact hg
    obtain ⟨c,hc,he⟩ := exists_cocharLatticeOf_eq I hI.isTorus ((weylRootDatum I hJ hI).coroot α)
    have hw : rootPt I hJ hI hα a ∈ uniSubgroup k k c :=
      (killsIdeal_unipotent_iff k _).mp (fun x hx => killsIdeal_rootPt I hJ hI hα a x
        (dynamicUnipotentIdeal_le_rootSubgroupIdeal I hJ hI hα c hc
          (by rw [he,(weylRootDatum I hJ hI).coroot_self hα]; norm_num) hx))
    have h1 : rootPt I hJ hI hα a = 1 := by
      apply kPointsPullHom_mk_injective J
      rw [map_one]
      exact hu _ _ (kPointsPullHom_mem_uniSubgroup_cocharPush
        (Bialgebra.Quotient.mkBialgHom (R := k) J) c hw)
        (ker_action_on_closure ρ hρ _ (killsIdeal_kPointsPullHom_mk J _))
    rw [h1]
    exact Subgroup.one_mem _
  refine ⟨inferInstance,inferInstance,isTorus_of_central_cochars hJ ?_⟩
  intro c t
  exact Subgroup.mem_center_iff.mpr fun _ =>
    mul_comm_of_mem_killSubgroup_torus I hI.isTorus (hall trivial) (hall trivial)

end AlgebraicGeometry.GroupScheme
