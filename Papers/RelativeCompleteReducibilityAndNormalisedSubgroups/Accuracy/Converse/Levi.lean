import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import AlgGroups.Structure.Subgroups.IntegralComponent
import AlgGroups.Structure.Subgroups.NormaliserComponent
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # The Levi GL₂ × T₄ in GL₆ and its normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

def block (i : Fin 6) : ℤ := if i = 1 then 0 else i.val
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "N" => normaliserPoints k K
local notation "C" => centraliserPoints k K
local notation "Rₙ" => vanishingIdeal k A N
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "mat" => GLHopf.pointsEquiv k k n

omit [IsAlgClosed k] in
theorem mem_levi (x : Pt) : x ∈ V K ↔
    ∀ i j : n, block i ≠ block j → (mat x).val i j = 0 :=
  (mem_killSubgroup_iff _ _).trans (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff block x)

theorem reductive : IsReductive k (Spec[k] (A ⧸ K)) :=
  (isReductive_dynamicLevi (glHopf_isReductive k 6) c).2

theorem component_eq :
    (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K) = K := by
  have := isDomain_dynamicLevi c
  exact component_comap_of_domain (k := k) K

private theorem centraliser_in_levi {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] (δ : Cocharacter k (Spec[k] B))
    [IsDomain (B ⧸ dynamicLeviIdeal k B δ)] :
    centraliserPoints k (dynamicLeviIdeal k B δ) ≤ V (dynamicLeviIdeal k B δ) := by
  intro x hx
  refine (mem_killSubgroup_iff _ _).mpr
    ((killsIdeal_dynamicLeviIdeal_iff_commute δ x).mpr fun t => ?_)
  exact ((central_iff _ x).mp hx _ ((mem_killSubgroup_iff _ _).mpr
    ((killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval δ t)))).symm

theorem central_le : C ≤ V K := by
  have := isDomain_dynamicLevi c
  exact centraliser_in_levi c

theorem component_le : V (closureIdentityIdeal N) ≤ V K := by
  have := isDomain_dynamicLevi c
  intro x hx
  obtain ⟨d,hd,hc⟩ := component_factor K reductive hx
  simpa only [mul_inv_cancel_left] using
    (V K).mul_mem (commutator_le_self _ hd) (central_le hc)

theorem normaliser_image : (inc Rₙ).range = N := by
  have := isDomain_dynamicLevi c
  exact (inc_range Rₙ).trans (reduced_normaliser K).2

theorem levi_le : V K ≤ N := by
  have := isDomain_dynamicLevi c
  rw [normaliser_points_eq]
  exact le_normalizer

theorem lie_in_levi (x : PointDerivation k (A ⧸ Rₙ)) :
    subgroupLieMap k Rₙ x ∈ pointDerivationKill (k := k) K := by
  have : IsDomain (A ⧸ closureIdentityIdeal N) := isDomain_closureIdentityIdeal N
  have hle : K ≤ closureIdentityIdeal N := le_of_forall_killsIdeal (k := k) _ _ fun g hg =>
    (mem_killSubgroup_iff _ _).mp (component_le ((mem_killSubgroup_iff _ _).mpr hg))
  refine pointDerivationKill_anti hle ?_
  intro a ha
  have hx : x ∈ pointDerivationKill (k := k) (identityComponentIdeal k (A ⧸ Rₙ)) := by
    rw [pointDerivationKill_identityComponentIdeal]
    trivial
  exact hx _ ha

theorem lie_entries (x : PointDerivation k (A ⧸ Rₙ)) (i j : n)
    (hij : block i ≠ block j) :
    PointDerivation.glToMatrix (subgroupLieMap k Rₙ x) i j = 0 := by
  have := isDomain_dynamicLevi c
  exact lie_in_levi x _ (mem_of_forall_killsIdeal K fun g hg =>
    (mem_levi g).mp ((mem_killSubgroup_iff _ _).mpr hg) i j hij)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
