import CompleteReducibility.Lie.RelativeCriterion
import AlgGroups.Structure.Dynamic.NormalContraction

/-! # Lie complete reducibility under quotient maps with a reductive supplement -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "dπ" f:max => PointDerivation.map (k := k) f
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

section Transfer

variable {M : Type u} [CommRing M] [HopfAlgebra k M] [Algebra.FiniteType k M]

set_option maxHeartbeats 600000 in
/-- The cocharacters of the quotient only need to lift up to positive
multiple. In the reverse direction, lift a unipotent conjugator. -/
theorem lie_quotient_test (hM : IsReductive k (Spec[k] M)) (hQ : IsReductive k (Spec[k] B))
    (m : A →ₐc[k] M) (π : B →ₐc[k] A)
    (hs : Function.Surjective (pull π)) (hs' : Function.Surjective (pull (m.comp π)))
    (hf : Finite (pull (m.comp π)).ker)
    (hr : kerIdeal π = vanishingIdeal k A (pull π).ker)
    (I : Ideal A) [I.IsHopfIdeal k] (hn : (V I).Normal)
    (hm : V (identityComponentIdeal k M) ≤ (V I).comap (pull m))
    (hk : ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ V I) →
      (pull π).ker ≤ leviSubgroup k k c) (Z : Set (PointDerivation k A)) :
    LieConjTest (V I) Z ↔ LieCR ⊤ ((dπ π) '' Z) := by
  have := isReduced_of_isReductive hQ
  have test (c : Cocharacter k (Spec[k] A)) (hc : ∀ t, cocharEval c t ∈ V I) :=
    differential_preimages π c (ker_differential_le_levi π hr c (hk c hc))
  have conj (c : Cocharacter k (Spec[k] A)) (hc : ∀ t, cocharEval c t ∈ V I)
      (u : Pt A) (hu : u ∈ V I) :
      (Lie (dynamicLeviIdeal k B (cocharConj (pull π u) (cocharPush π c)))).comap
        (dπ π) = Lie (dynamicLeviIdeal k A (cocharConj u c)) := by
    have h := (test (cocharConj u c) fun t => by
      rw [cocharEval_cocharConj]
      exact mul_mem (mul_mem hu (hc t)) (inv_mem hu)).2
    rw [map_cocharConj] at h
    exact h
  constructor
  · intro h b _ hp
    obtain ⟨n,hn',a,ha⟩ := lift_power hM (m.comp π) hs' hf b
    let c := cocharPush m a
    have hc (t : kˣ) : cocharEval c t ∈ V I := by
      rw [push_eval]
      exact hm ((mem_killSubgroup_iff _ _).mpr
        (cocharEval_kills _ a (cocharFactorsThrough_identityComponentIdeal' a) t))
    have he : parSubgroup k k (cocharPush π c) = parSubgroup k k b := by
      have hcomp : cocharPush π c = cocharPush (m.comp π) a := by
        apply cochar_ext_eval
        intro t
        rw [push_eval,push_eval,push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
      rw [hcomp]
      exact SetLike.ext (ha.mem_parSubgroup_iff hn')
    obtain ⟨u,hu,hi,hl⟩ := h c hc (fun x hx => (test c hc).1.le (by
      rw [Submodule.mem_comap,WeightFiltration.dynamicParabolicIdeal_eq_of_parSubgroup he]
      exact hp _ ⟨x,hx,rfl⟩))
    have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
    refine ⟨cocharConj (pull π u) (cocharPush π c),fun _ => mem_top _,
      he.symm.trans (WeightFiltration.parSubgroup_cocharConj_of_mem
        (kPointsPullHom_mem_parSubgroup_cocharPush π c hup)).symm,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (conj c hc u hi).ge (hl x hx)
  · intro h c hc hp
    obtain ⟨v,hv,_,hl⟩ := (lieCR_iff_conj_top hQ _).mp h (cocharPush π c)
      (fun t => (mem_killSubgroup_iff _ _).mpr
        (cocharEval_kills _ _ (cocharFactorsThrough_identityComponentIdeal' _) t)) (by
          rintro _ ⟨x,hx,rfl⟩
          exact (test c hc).1.ge (hp x hx))
    obtain ⟨u,hu,rfl⟩ := lift_uni π hs c hv
    have hi := mem_killSubgroup_of_mem_uniSubgroup I (fun g x hx => hn.conj_mem x hx g) hc hu
    exact ⟨u,hu,hi,fun x hx => (conj c hc u hi).le (hl _ ⟨x,hx,rfl⟩)⟩

end Transfer

end AlgebraicGeometry.GroupScheme
