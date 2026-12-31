import AlgGroups.Structure.Levi.TorusCentraliser
import AlgGroups.Structure.Rationality.TorusCentraliser
import CompleteReducibility.Relative.Descent.ActingLevi
import CompleteReducibility.Relative.Descent.GeometricAscent
import CompleteReducibility.Relative.Descent.SplitCentraliser

/-! # Corollary 7.8, separable extensions and torus centralisers -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F k] [CommRing A] [HopfAlgebra F A]
  [IsAlgClosed k] [Algebra.FiniteType F A]
  {K L : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)

variable [Algebra F E] [Algebra E k] [IsScalarTower F E k] [Algebra.IsAlgebraic F k] in
variable (E) in
/-- Journal Corollary 7.8(1). We use a common algebraic closure k
and transport the geometric subgroups along the tower isomorphism. -/
theorem corollary_7_8_1 [Algebra.IsSeparable F E] (hG : IsReductive k (Spec[k] Gr))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hh : IsDefinedOver F H)
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _))) :
    IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := E ⊗[F] A) E
      (extendedActor (F := F) (k := k) (A := A) E K)
      (extendedSubgroup (F := F) (k := k) (A := A) E H) ↔
      IsRelativelyGCompletelyReducibleOver F K H :=
  ⟨descent_over_extension hG hf hB,
    fun h => (extended_test_iff E hG hf hB).mpr (ascent_geometric hG hK hf hh h)⟩

section Split

variable [Algebra F E] [Algebra E k] [IsScalarTower F E k]
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))
local notation "φ" => BialgEquiv.symm (towerEquiv F E k A)

set_option maxHeartbeats 500000 in
private theorem split_extended (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : YIn E K c)
    (hh : H ≤ dynamicLevi k Gr c)
    (he : L.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓ dynamicLevi k Gr c) :
    IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := E ⊗[F] A) E
      (extendedActor (F := F) (k := k) (A := A) E K)
      (extendedSubgroup (F := F) (k := k) (A := A) E H) ↔
    IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := E ⊗[F] A) E
      (extendedActor (F := F) (k := k) (A := A) E L)
      (extendedSubgroup (F := F) (k := k) (A := A) E H) := by
  apply split_relative (F := E) (k := k) (A := E ⊗[F] A) (K := extendedActor E K)
    (L := extendedActor E L) (H := extendedSubgroup E H) (reductive_extended E hG) hK
    (defined_extendedActor E hf) (yIn_iff.mp hc)
  · rw [← transfer_levi]
    exact Subgroup.map_mono hh
  · rw [extendedActor,extendedActor,transferActor_points,transferActor_points,he,
      Subgroup.map_inf _ _ _ (transferPoints_bijective φ).1,transfer_levi]

end Split

variable [Algebra.IsAlgebraic F k] (S : Ideal (k ⊗[F] A)) [S.IsHopfIdeal k]
local notation "S₀" => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.ofHopfIdeal k (k ⊗[F] A) S) (baseSpec k)

set_option maxHeartbeats 600000 in
/-- Journal Corollary 7.8(2). The torus S is defined over F, with no
assumption that it splits over F. L presents the centraliser C_K(S). -/
theorem corollary_7_8_2 (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hh : IsDefinedOver F H)
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _)))
    (ht : IsTorusIdeal k Gr S) (hs : IsDefinedOver F S₀)
    (hb : S₀ ≤ K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _))
    (he : L.pointsSubgroup (baseSpec k) = K.pointsSubgroup (baseSpec k) ⊓ centralizer (S₀ : Set _)) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ IsRelativelyGCompletelyReducibleOver F L H := by
  obtain ⟨d,hd,hz⟩ := ht.exists_cocharacter_centralizer
  have hdS (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ S₀ :=
    (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal S _).mpr
      ((cocharFactorsThrough_iff_forall_cocharEval S d).mp hd t)
  have hdK : d.hom ∈ K.pointsSubgroup (Gm k) :=
    (cochar_mem_iff_eval _ _).mpr fun t => (hb (hdS t)).1
  have hsL : S₀ ≤ dynamicLevi k Gr d := by
    intro y hy
    obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective y
    exact (killsIdeal_levi_iff_mem d x).mp fun a ha =>
      (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal S x).mp hy a
        (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hd ha)
  have hHL : H ≤ dynamicLevi k Gr d := by
    rw [← hz]
    exact le_centralizer_iff.mpr (hb.trans inf_le_right)
  have hr := separable_central (E := Sep) hs hdS hsL
  obtain ⟨M,hM,hme⟩ := reductive_actor_levi hK hdK
  have hMf : IsDefinedOver F (M.pointsSubgroup (baseSpec k)) := by
    rw [hme,← hz]
    exact defined_inf_centralizer hf hs hr (fun t => (hb (hdS t)).1) hz
  have hMB : IsDefinedOver F (M.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _)) := by
    rw [hme, ← hz, inf_right_comm]
    exact defined_inf_centralizer hB hs hr (fun t => hb (hdS t)) hz
  exact (corollary_7_8_1 Sep hG hK hf hh hB).symm.trans
    ((split_extended (E := Sep) hG hK hf ⟨hr,hdK⟩ hHL hme).trans
      ((corollary_7_8_1 Sep hG hM hMf hh hMB).trans
        (rational_iff_same_points hG hMf (hme.trans (by rw [he,hz])))))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
