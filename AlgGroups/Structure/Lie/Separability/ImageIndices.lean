import AlgGroups.Structure.Lie.Separability.InnerAction
import AlgGroups.Structure.Subgroups.NormaliserComponent

/-! # Indices of subgroup images and inner automorphisms

The quotient map has source N, while subgroups are recorded in G.
Compute the index using the kernel C in G, and relate the result to
the images under any homomorphism defined on H with kernel H ∩ C.
The divisibility arguments pass through the subgroup acting by inner
automorphisms on K. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

section Groups
variable {G Q : Type u} [Group G] [Group Q]

/-- The index of π(H ∩ U) in π(H) for a map with kernel C. -/
noncomputable def imageIndex (H U C : Subgroup G) : ℕ :=
  ((H ⊓ U) ⊔ (H ⊓ C) : Subgroup G).relIndex H

theorem imageIndex_eq (H U C : Subgroup G)
    (π : H →* Q) (hπ : π.ker = C.subgroupOf H) :
    imageIndex H U C = ((U.subgroupOf H).map π).relIndex π.range := by
  rw [← Subgroup.map_top,relIndex_map_map,hπ,top_sup_eq,
    ← relIndex_map_map_of_injective _ _ H.subtype_injective,Subgroup.map_sup,
    subgroupOf_map_subtype,subgroupOf_map_subtype,Subgroup.map_top,range_subtype,
    inf_comm U H,inf_comm C H]
  rfl

/-- The image index divides the corresponding index before taking images. -/
theorem imageIndex_dvd (H U C : Subgroup G) : imageIndex H U C ∣ U.relIndex H := by
  rw [← inf_relIndex_left H U]
  exact relIndex_dvd_of_le_left _ le_sup_left

private theorem imageIndex_dvd_of_normalises {H J N U C : Subgroup G}
    (hn : H ≤ N) (hj : N ≤ normalizer J) (hu : U ≤ J) (hc : C ≤ J) :
    J.relIndex H ∣ imageIndex N U C := by
  have : (J.subgroupOf N).Normal := normal_subgroupOf_iff_le_normalizer_inf.mpr
    ((le_inf hj N.le_normalizer).trans inf_normalizer_le_normalizer_inf)
  have hd : J.relIndex H ∣ J.relIndex N := by
    rw [← relIndex_subgroupOf hn]
    exact relIndex_dvd_index_of_normal _ _
  exact hd.trans (relIndex_dvd_of_le_left _ (sup_le (inf_le_right.trans hu) (inf_le_right.trans hc)))

end Groups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "E" H:max => V (closureIdentityIdeal H)

variable (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
local notation:max "N" => normaliserPoints k K
local notation:max "C" => centraliserPoints k K
local notation:max "J" => (V K ⊔ C : Subgroup Pt)

private theorem component_inner (hK : IsReductive k (Spec[k] (A ⧸ K))) :
    E N ≤ J := by
  intro x hx
  obtain ⟨d,hd,hz⟩ := component_factor K hK hx
  exact (show d * (d⁻¹ * x) = x by group) ▸
    (J).mul_mem (mem_sup_left (commutator_le_self _ hd)) (mem_sup_right hz)

theorem inner_dvd_imageIndex (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup Pt) :
    (J).relIndex H ∣ imageIndex H (E N) C :=
  relIndex_dvd_of_le_left _ (sup_le (inf_le_right.trans (component_inner K hK))
    (inf_le_right.trans le_sup_right))

theorem inner_dvd_imageIndex_component (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (H : Subgroup Pt) (hn : H ≤ N) : (J).relIndex H ∣ imageIndex H (E H) C := by
  have h : E H ≤ E N := fun x hx => (mem_killSubgroup_iff _ _).mpr
    fun a ha => (mem_killSubgroup_iff _ _).mp hx a (closureIdentityIdeal_anti hn ha)
  exact relIndex_dvd_of_le_left _ (sup_le (inf_le_right.trans (h.trans (component_inner K hK)))
    (inf_le_right.trans le_sup_right))

theorem inner_dvd_imageIndex_normaliser (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (H : Subgroup Pt) (hn : H ≤ N) : (J).relIndex H ∣ imageIndex N (E N) C :=
  imageIndex_dvd_of_normalises hn
    ((le_inf (normaliser_points_eq K).le (normalises_Z K)).trans
      (inf_normalizer_le_normalizer_sup _ _)) (component_inner K hK) le_sup_right

end AlgebraicGeometry.GroupScheme
