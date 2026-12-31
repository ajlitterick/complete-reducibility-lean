import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Lie.QuotientDifferential
import AlgGroups.Structure.Subgroups.NormaliserComponent

/-! # Lie algebras in the normaliser quotient, journal Lemma 6.1 (3)–(5) -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "D" f:max => PointDerivation.map (k := k) f
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

variable (K : Ideal A) [K.IsHopfIdeal k]
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "X₀" => Subgroup.map (inc K) (V D₀)
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ

omit [Algebra.FiniteType k B] in
theorem normaliser_kernel_levi (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (π : B →ₐc[k] Nₐ) (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (c : Cocharacter k (Spec[k] Nₐ)) (hc : ∀ t, inc Rₙ (cocharEval c t) ∈ X₀) :
    (pull π).ker ≤ leviSubgroup k k c := by
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  rw [← comap_points K D₀] at hc
  intro x hx
  apply (mem_leviSubgroup_iff_commute c x).mpr
  intro t
  apply kPointsPullHom_mk_injective Rₙ
  rw [map_mul,map_mul]
  exact ((central_iff I₀ _).mp (mem_comap.mp (hk.le hx)) _ (hc t)).eq.symm

set_option maxHeartbeats 600000 in
/-- Lemma 6.1 (3)–(5). The cocharacter c takes values in K°. Its
parabolic and Levi in N are the intersections with N. They are smooth
since N is reduced. The scheme kernel is the reduced centraliser C. -/
theorem lemma_6_1_3_4_5 (_hG : IsReductive k (Spec[k] A))
    (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
    (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker)
    (c : Cocharacter k (Spec[k] Nₐ)) (hc : ∀ t, inc Rₙ (cocharEval c t) ∈ X₀) :
    let a := cocharPush (mkH Rₙ) c
    let b := cocharPush π c
    let P := Lie (dynamicParabolicIdeal k Nₐ c)
    let L := Lie (dynamicLeviIdeal k Nₐ c)
    let P' := Lie (dynamicParabolicIdeal k B b)
    let L' := Lie (dynamicLeviIdeal k B b)
    P.map (subgroupLieMap k Rₙ) = Lie (dynamicParabolicIdeal k A a) ⊓ Lie Rₙ ∧
    L.map (subgroupLieMap k Rₙ) = Lie (dynamicLeviIdeal k A a) ⊓ Lie Rₙ ∧
    P.map (D π) = P' ∧ L.map (D π) = L' ∧
    P'.comap (D π) = P ∧ L'.comap (D π) = L := by
  obtain ⟨ha,he⟩ := restrict_after_inclusion Rₙ c
  have hi := differential_intersections Rₙ _ ha
  rw [he] at hi
  have hu := differential_surjective π hs hr
  have hker := ker_differential_le_levi π hr c (normaliser_kernel_levi K hK π hk c hc)
  obtain ⟨hp,hl⟩ := differential_preimages π c hker
  refine ⟨hi.1,hi.2,?_,?_,hp,hl⟩
  · rw [← hp,Submodule.map_comap_eq_of_surjective hu]
  · rw [← hl,Submodule.map_comap_eq_of_surjective hu]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
