import AlgGroups.Structure.Disconnected.CocharacterLifts
import CompleteReducibility.NormalCentraliserCR

/-! # Unipotent conjugacy tests for disconnected epimorphisms

For the full map we reflect Levi membership within the given parabolic. -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- The unipotent conjugacy condition inside a closed ambient group.
X denotes the allowed acting subgroup on points. -/
def ConjugacyTest (X H : Subgroup (Pt A)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ X) → H ≤ parSubgroup k k c →
    ∃ u ∈ uniSubgroup k k c, u ∈ X ∧ ∀ x ∈ H, u⁻¹ * x * u ∈ leviSubgroup k k c

variable {D : Type u} [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]

set_option maxHeartbeats 800000 in
/-- The epimorphism step for GLR Theorem 1. X is K° inside N.
The map on M is an isogeny and M° lies in X. -/
theorem quotient_test (hM : IsReductive k (Spec[k] A)) (hQ : IsReductive k (Spec[k] B))
    (m : D →ₐc[k] A) (π : B →ₐc[k] D)
    (hs : Function.Surjective (pull (m.comp π))) (hf : Finite (pull (m.comp π)).ker)
    (I : Ideal D) [I.IsHopfIdeal k] (hn : (V I).Normal)
    (hm : V (identityComponentIdeal k A) ≤ (V I).comap (pull m))
    (hk : ∀ x ∈ (pull π).ker, ∀ y ∈ V I, Commute x y) (H : Subgroup (Pt D)) :
    ConjugacyTest (V I) H ↔
      IsGCompletelyReducible k B ((H.map (pull π)).map
        (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) := by
  have := isReduced_of_isReductive hQ
  have hπ : Function.Surjective (pull π) := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    rw [kPointsPullHom_comp] at hx
    exact ⟨_,hx⟩
  have kerL (c : Cocharacter k (Spec[k] D)) (hc : ∀ t, cocharEval c t ∈ V I) :
      (pull π).ker ≤ leviSubgroup k k c :=
    fun x hx => (mem_leviSubgroup_iff_commute c x).mpr fun t => (hk x hx _ (hc t)).eq.symm
  constructor
  · intro h
    apply isGCompletelyReducible_of_forall_conj
    intro d hd
    obtain ⟨n,hn',a,ha⟩ := lift_power hM (m.comp π) hs hf d
    let c := cocharPush m a
    have hc (t : kˣ) : cocharEval c t ∈ V I := by
      rw [push_eval]
      exact hm ((mem_killSubgroup_iff _ _).mpr
        (cocharEval_kills _ a (cocharFactorsThrough_identityComponentIdeal' a) t))
    have hp : H ≤ parSubgroup k k c := by
      intro x hx
      obtain ⟨y,hy⟩ := hs (pull π x)
      have hpy : y ∈ parSubgroup k k a :=
        reflect_parabolic _ hs hf a (by rw [hy,ha.mem_parSubgroup_iff hn']; exact hd ⟨x,hx,rfl⟩)
      have he : (pull m y)⁻¹ * x ∈ (pull π).ker := by
        rw [kPointsPullHom_comp,MonoidHom.comp_apply] at hy
        rw [MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
      simpa using mul_mem (kPointsPullHom_mem_parSubgroup_cocharPush m a hpy)
        (leviSubgroup_le_parSubgroup c k (kerL c hc he))
    obtain ⟨u,hu,_,hux⟩ := h c hc hp
    have e : cocharPush π c = cocharPush (m.comp π) a := by
      apply cochar_ext_eval
      intro t
      rw [push_eval,push_eval,push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
    have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
    have hv := kPointsPullHom_mem_parSubgroup_cocharPush π c hup
    rw [e,ha.mem_parSubgroup_iff hn'] at hv
    obtain ⟨l,v,hl,hv',he⟩ := exists_levi_mul_unipotent d
      ((killsIdeal_parabolic_iff k _).mpr (inv_mem hv))
    rw [killsIdeal_levi_iff] at hl
    refine ⟨v⁻¹,inv_mem ((killsIdeal_unipotent_iff k _).mp hv'),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have h₁ := kPointsPullHom_mem_leviSubgroup_cocharPush π c (hux x hx)
    rw [e,ha.leviSubgroup_eq hn',map_mul,map_mul,map_inv] at h₁
    have h₂ := mul_mem (mul_mem (inv_mem hl) h₁) hl
    have he' : pull π u = (l * v)⁻¹ := by rw [← he,inv_inv]
    rw [he'] at h₂
    rwa [show l⁻¹ * ((l * v)⁻¹⁻¹ * pull π x * (l * v)⁻¹) * l =
      v⁻¹⁻¹ * pull π x * v⁻¹ by group] at h₂
  · intro h c hc hp
    have hp' : H.map (pull π) ≤ parSubgroup k k (cocharPush π c) := by
      rintro _ ⟨x,hx,rfl⟩
      exact kPointsPullHom_mem_parSubgroup_cocharPush π c (hp hx)
    obtain ⟨v,hv,hvx⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible
      hQ (cocharPush π c) hp' h
    obtain ⟨u,hu,rfl⟩ := lift_uni π hπ c hv
    refine ⟨u,hu,mem_killSubgroup_of_mem_uniSubgroup I (fun g x hx => hn.conj_mem x hx g)
      hc hu,fun x hx => ?_⟩
    have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
    have hy := mul_mem (mul_mem (inv_mem hup) (hp hx)) hup
    obtain ⟨l,w,hl,hw,he⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr hy)
    rw [killsIdeal_levi_iff] at hl
    rw [killsIdeal_unipotent_iff] at hw
    have h₁ : pull π (u⁻¹ * x * u) ∈ leviSubgroup k k (cocharPush π c) := by
      rw [map_mul,map_mul,map_inv]
      exact hvx _ ⟨x,hx,rfl⟩
    rw [he,map_mul] at h₁
    have h₂ := (Subgroup.mul_mem_cancel_left _ (kPointsPullHom_mem_leviSubgroup_cocharPush π c hl)).mp h₁
    have hw' := eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ h₂
      (kPointsPullHom_mem_uniSubgroup_cocharPush π c hw)
    rw [he,eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c (kerL c hc (MonoidHom.mem_ker.mpr hw')) hw,mul_one]
    exact hl

end AlgebraicGeometry.GroupScheme
