import AlgGroups.Structure.Rationality.DerivedStability
import AlgGroups.Structure.Rationality.ScalarQuotient
import AlgGroups.Structure.Subgroups.NormaliserComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.Group

/-! # The identity component, its centraliser and its normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction

variable {F k : Type u} [Field F] [Field k] [Algebra F k] (a : Fˣ)
local notation:max "A" => Coords a
local notation:max "Gr" => (k ⊗[F] Coords a)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "Z" I:max => killSubgroup (k := k) I
local notation "K" => identityComponentIdeal k (k ⊗[F] Coords a)

variable [IsAlgClosed k]

theorem tag_mem : (1 : k) ⊗ₜ[F] tag a ∈ K := by
  let e := (1 : k) ⊗ₜ[F] tag a
  have he : e * (1 - e) ∈ K := by
    rw [mul_sub,mul_one,show e*e = e by
      rw [show e = (1 : k) ⊗ₜ[F] tag a from rfl,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,tag_idem],sub_self]
    exact Ideal.zero_mem _
  refine (Ideal.IsPrime.mem_or_mem inferInstance he).resolve_right fun h => ?_
  have h' : (1 : Pt Gr).ofConv (1-e) = 0 := killsIdeal_one (k := k) K _ h
  rw [map_sub,map_one,← g_one a] at h'
  simp [e,g_tag] at h'

theorem component :
    K = extendIdeal F k (RingHom.ker (chart a false).toRingHom) := by
  have hp : (extendIdeal F k (RingHom.ker (chart a false).toRingHom)).IsPrime := by
    have := domain_D (F := F) (k := k)
    change (Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr).toRingHom
      (RingHom.ker (chart a false).toRingHom)).IsPrime
    rw [← extendAlgHom_ker]
    exact RingHom.ker_isPrime _
  have hl : extendIdeal F k (RingHom.ker (chart a false).toRingHom) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have he : x = x * tag a := by
      apply chart_ext
      intro i
      cases i <;> simp [show chart a false x = 0 from hx]
    change (1 : k) ⊗ₜ[F] x ∈ K
    have h' := Ideal.mul_mem_left K ((1 : k) ⊗ₜ[F] x) (tag_mem (k := k) a)
    rwa [Algebra.TensorProduct.tmul_mul_tmul,one_mul,← he] at h'
  exact le_antisymm ((identityComponentIdeal_mem_minimalPrimes k Gr).2 ⟨hp,bot_le⟩ hl) hl

theorem component_defined :
    IsDefinedOver F ((ClosedSubgroupScheme.ofHopfIdeal k Gr K).pointsSubgroup (baseSpec k)) := by
  constructor
  · rw [algPoints_ofHopf]
    intro x hx
    rw [vanishingIdeal_killSubgroup] at hx
    exact (mem_killSubgroup_iff _ _).mpr hx
  · rw [algPoints_ofHopf,vanishingIdeal_killSubgroup]
    exact ⟨_,component a⟩

theorem g_mem (p : Data k) : g a p ∈ Z K ↔ p.1 = false := by
  rw [mem_killSubgroup_iff]
  constructor
  · intro h
    have he := h _ (tag_mem a)
    rw [g_tag] at he
    cases h' : p.1 <;> simp_all
  · intro hp
    change K ≤ RingHom.ker (g a p).ofConv.toRingHom
    rw [component]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change (g a p).ofConv (1 ⊗ₜ[F] x) = 0
    rw [g_eval,point,AlgHom.comp_apply,hp,show chart a false x = 0 from hx,map_zero]

theorem normaliser : normaliserPoints k K = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_normaliserPoints_iff]
  exact fun _ h => ⟨killsIdeal_identityComponentIdeal_conj _ h,
    by simpa using killsIdeal_identityComponentIdeal_conj x⁻¹ h⟩

theorem component_commute (x : Pt Gr) (hx : x ∈ Z K) (y : Pt Gr) (hy : y ∈ Z K) :
    Commute x y := by
  obtain ⟨⟨i,u,v⟩,rfl⟩ := g_surj a x
  obtain ⟨⟨j,w,z⟩,rfl⟩ := g_surj a y
  obtain rfl : i = false := (g_mem a _).mp hx
  obtain rfl : j = false := (g_mem a _).mp hy
  change _ * _ = _ * _
  rw [g_mul,g_mul]
  simp [op,mul_comm]

theorem centraliser : centraliserPoints k K = Z K := by
  ext x
  rw [central_iff]
  refine ⟨?_,component_commute a x⟩
  intro hx
  obtain ⟨⟨i,u,v⟩,rfl⟩ := g_surj a x
  cases i
  · exact (g_mem a _).mpr rfl
  · obtain ⟨w,hw⟩ : ∃ w : kˣ, w⁻¹ ≠ w := by
      classical
      by_contra! h
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1,-1} : Finset k)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
      let w := Units.mk0 t ht.1
      have he : t*t = 1 := congrArg Units.val ((congrArg (· * w) (h w)).symm.trans (inv_mul_cancel w))
      exact (sq_eq_one_iff.mp (by rw [sq,he] : t^2 = 1)).elim ht.2.1 ht.2.2
    have he := (hx (g a (false,w,1)) ((g_mem a _).mpr rfl)).eq
    rw [g_mul,g_mul] at he
    have eq := congrArg (fun p : Data k => p.2.1) (g_inj a he)
    exact (hw (by simpa [op,mul_comm] using eq)).elim

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Obstruction
