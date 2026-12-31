import AlgGroups.Structure.Weyl.NormaliserCentrality
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.WeylQuotient

/-! # Proper images in the Weyl group, Remark 3.6 -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open MaxTorusNormaliser
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
variable (hG : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k A N
local notation "U" => identityComponentIdeal k (A ⧸ J)
include hG hT

theorem normaliser_cochar (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c) :
    CocharFactorsThrough I c := by
  have he : Ideal.comap (Ideal.Quotient.mk J) U = I := component_eq_torus hG I hT
  intro a ha
  have h := cocharFactorsThrough_identityComponentIdeal' (k := k) (A := A ⧸ J)
    (cocharRestrict J c hc) (Ideal.Quotient.mk J a) (he.ge ha)
  rwa [cocharAlg_cocharRestrict] at h

set_option maxHeartbeats 600000 in
/-- For every noncentral cocharacter of K = N, its values cannot all lie
in a finite supplement. Both projected subgroups are proper, while every
R-parabolic and every R-Levi in the target is the whole group. -/
theorem remark_3_6 (π : B →ₐc[k] (A ⧸ J)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I).comap (inc J))
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c)
    (hne : ¬ ∀ t, cocharEval c t ∈ center (Pt A)) :
    (∀ M : Subgroup (Pt (A ⧸ J)), Finite M →
      ¬ ∀ t, cocharEval c t ∈ M.map (inc J)) ∧
    ((parSubgroup k k c).comap (inc J)).map (pull π) ≠ ⊤ ∧
    ((leviSubgroup k k c).comap (inc J)).map (pull π) ≠ ⊤ ∧
    (∀ d : Cocharacter k (Spec[k] B), parSubgroup k k d = ⊤ ∧ leviSubgroup k k d = ⊤) := by
  obtain ⟨_,_,_,hf,_⟩ := remark_3_6_quotient hG I hT π hs hk
  have ht := normaliser_cochar hG I hT c hc
  have hP : ((parSubgroup k k c).comap (inc J)).map (pull π) ≠ ⊤ := by
    intro h
    have hl : (pull π).ker ≤ (parSubgroup k k c).comap (inc J) := by
      rw [hk]
      apply Subgroup.comap_mono
      intro x hx
      apply leviSubgroup_le_parSubgroup c k
      exact (mem_leviSubgroup_iff_commute c _).mpr fun t => ((central_iff I x).mp hx _
        ((mem_killSubgroup_iff _ _).mpr (cocharEval_kills _ _ ht t))).eq.symm
    have he := congrArg (Subgroup.comap (pull π)) h
    rw [comap_map_eq,sup_eq_left.mpr hl,comap_top] at he
    apply hne
    apply central_of_normaliser_le_parabolic I hG hT c ht
    intro x hx
    obtain ⟨y,rfl⟩ := (inc_range J).ge ((reduced_normaliser I).2.ge hx)
    exact he.ge (mem_top y)
  refine ⟨?_,hP,fun he => hP (top_unique (he.ge.trans (Subgroup.map_mono
    (Subgroup.comap_mono (leviSubgroup_le_parSubgroup c k))))),fun d =>
    ⟨par_top_of_finite d,levi_top_of_finite d⟩⟩
  intro M hM hh
  have : Finite (M.map (inc J)) :=
    (M.equivMapOfInjective _ (kPointsPullHom_mk_injective J)).finite_iff.mp hM
  exact hne fun t => by rw [trivial_of_finite_image c _ hh,cocharEval_trivialCocharacter]; exact one_mem _

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
