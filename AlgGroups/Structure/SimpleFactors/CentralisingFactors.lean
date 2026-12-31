import AlgGroups.Structure.Dynamic.NormalContraction
import AlgGroups.Structure.Radical.Commuting
import AlgGroups.Structure.SimpleFactors.NormalSubgroup
import AlgGroups.Structure.Subgroups.ClosedPoints

/-! # Recognising the simple factors that centralise the connected centraliser

In a connected reductive group N, let X be a connected normal reductive
subgroup. Its derived group is the product of the factors of N commuting
with the identity component of the centraliser of X.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "inc" J:max =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] [(killSubgroup (k := k) I).Normal]
    (hI : IsReductive k (Spec[k] (A ⧸ I)))

local notation "C" => centralizer (V I : Set (Pt A))
local notation "C₀" => V (closureIdentityIdeal C)

include hI in
private theorem sup_component_centraliser : V I ⊔ C₀ = ⊤ := by
  have hs : V I ⊔ C = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u,hu,h⟩ := connected_inner I hI x
    exact mem_sup_of_normal_left.mpr
      ⟨u,hu,_,mem_centralizer_iff.mpr (fun z hz => (h z hz).symm.eq),mul_inv_cancel_left u x⟩
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have he := killSubgroup_closureIdentityIdeal_sup (isZariskiClosedPoints_killSubgroup (k := k) I)
    (isZariskiClosedPoints_centraliser_set (V I : Set (Pt A)))
    (by rw [normalizer_eq_top]; exact le_top)
    (fun b hb a ha => (mem_centralizer_iff.mp hb) a (by
      simp only [closureIdentityIdeal_killSubgroup] at ha
      exact ha))
  simp only [closureIdentityIdeal_killSubgroup,hs] at he
  rw [← he]
  have hbot : closureIdentityIdeal (⊤ : Subgroup (Pt A)) ≤ ⊥ := by
    apply closureIdentityIdeal_le _ _ _ (fun a ha => by rw [Ideal.mem_bot.mp ha,map_zero])
    exact fun a ha => Ideal.mem_bot.mpr (eq_zero_of_forall_ofConv (k := k)
      (fun x => (mem_vanishingIdeal_iff _ _ _ _).mp ha x (mem_top x)))
  exact top_unique (fun x _ => (mem_killSubgroup_iff _ _).mpr
    fun a ha => by rw [Ideal.mem_bot.mp (hbot ha),map_zero])

private theorem perfect_le_derived_of_sup {G : Type*} [Group G] (X Z F : Subgroup G) [X.Normal]
    (hs : X ⊔ Z = ⊤) (hp : ⁅F,F⁆ = F) (hc : ∀ z ∈ Z, ∀ f ∈ F, Commute z f) :
    F ≤ ⁅X,X⁆ := by
  have hf : F ≤ X := by
    rw [← hp]
    apply commutator_le.mpr
    intro x hx y _
    obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup_of_normal_left.mp (hs.ge (mem_top y))
    rw [commutatorElement_def,← mul_assoc x u z,mul_assoc (x * u) z x⁻¹,
      (hc z hz x hx).inv_right.eq,← mul_assoc,mul_inv_rev,mul_assoc _ z,mul_inv_cancel_left]
    exact X.mul_mem (Normal.conj_mem (H := X) u hu x) (X.inv_mem hu)
  exact hp.ge.trans (commutator_mono hf hf)

variable (T : Ideal A) [T.IsHopfIdeal k] [IsDomain (A ⧸ T)]
    (hA : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)

include hI in
theorem derived_eq_centralising_factors :
    ⁅V I,V I⁆ = ⨆ (c : GroupRootComponent T hA hT)
      (_ : ∀ z ∈ C₀, ∀ f ∈ simpleFactorPoints T hA hT c, Commute z f),
        simpleFactorPoints T hA hT c := by
  apply le_antisymm
  · obtain ⟨R,hR⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ I)
    have := hR.isHopfIdeal
    have := hR.isDomain
    rw [← derived_map,derivedPoints_eq_iSup_simpleFactorPoints R hI hR,Subgroup.map_iSup]
    refine iSup_le fun d => ?_
    obtain ⟨c,hc⟩ := (isSimpleFactor_iff T hA hT _).mp
      (simpleFactor_of_connected_normal I hI _
        (isSimpleFactor_simpleFactorIdeal R hI hR d))
    have he : (simpleFactorPoints R hI hR d).map (inc I) = simpleFactorPoints T hA hT c := by
      obtain ⟨_,_,_⟩ := comap_mk_hopfIdeal_properties (k := k) I (simpleFactorIdeal R hI hR d)
      rw [← killSubgroup_simpleFactorIdeal,← comap_points]
      simp only [hc,killSubgroup_simpleFactorIdeal]
    refine le_iSup_of_le c (le_iSup_of_le ?_ he.le)
    intro z hz x hx
    have hz' : z ∈ C := mem_of_mem_killSubgroup_closureIdentityIdeal
      (isZariskiClosedPoints_centraliser_set _) hz
    exact (mem_centralizer_iff.mp hz' x
      ((inc_range I).le (map_le_range _ _ (he.ge hx)))).symm
  · refine iSup_le fun c => iSup_le fun hc =>
      perfect_le_derived_of_sup _ _ _ (sup_component_centraliser I hI) ?_ hc
    rw [← killSubgroup_simpleFactorIdeal,← derived_map,derivedPoints_simpleFactor_eq_top,
      Subgroup.map_top,inc_range]

end AlgebraicGeometry.GroupScheme
