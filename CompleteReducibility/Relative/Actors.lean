import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import CompleteReducibility.Relative.ConjugacyTest
import CompleteReducibility.Relative.QuotientCriterion

/-! # The conjugacy test for an acting subgroup and its identity component

Ambient comparison in Remark 2.3. The conjugacy test restricts
to any closed ambient subgroup. Its equivalence with Definition 1
uses ambient reductivity on each side.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

omit [Algebra.FiniteType k A] in
theorem restrict_test (R : Ideal A) [R.IsHopfIdeal k] (X : Subgroup (Pt A)) (hx : X ≤ V R)
    (H : Subgroup (Pt (A ⧸ R))) :
    ConjugacyTest X (H.map (inc R)) ↔ ConjugacyTest (X.comap (inc R)) H := by
  have sur : Function.Surjective (mkH R) := Ideal.Quotient.mk_surjective
  have uni (c : Cocharacter k (Spec[k] (A ⧸ R))) (x : Pt (A ⧸ R)) :
      inc R x ∈ uniSubgroup k k (cocharPush (mkH R) c) ↔ x ∈ uniSubgroup k k c := by
    let d := cocharPush (mkH R) c
    have hd : CocharFactorsThrough R d := by
      apply (cocharFactorsThrough_iff_forall_cocharEval R d).mpr
      intro t
      rw [push_eval]
      exact killsIdeal_kPointsPullHom_mk R _
    have he : cocharRestrict R d hd = c := by
      apply cochar_ext_eval
      intro t
      apply kPointsPullHom_mk_injective R
      rw [kPointsPullHom_cocharEval_cocharRestrict,push_eval]
    rw [uni_inc_iff R d hd,he]
  constructor
  · intro h c hc hp
    obtain ⟨v,hv,hi,hl⟩ := h (cocharPush (mkH R) c)
      (fun t => by rw [push_eval]; exact hc t) (by
        rintro _ ⟨x,hx',rfl⟩
        exact kPointsPullHom_mem_parSubgroup_cocharPush _ c (hp hx'))
    obtain ⟨u,rfl⟩ := (inc_range (k := k) R).ge (hx hi)
    refine ⟨u,(uni c u).mp hv,hi,fun x hx' => ?_⟩
    rw [← kPointsPullHom_mem_leviSubgroup_cocharPush_iff (mkH R) sur, map_mul,map_mul,map_inv]
    exact hl _ ⟨x,hx',rfl⟩
  · intro h c hc hp
    have hd : CocharFactorsThrough R c := (cocharFactorsThrough_iff_forall_cocharEval R c).mpr
      fun t => (mem_killSubgroup_iff R _).mp (hx (hc t))
    let d := cocharRestrict R c hd
    have he : cocharPush (mkH R) d = c := restrict_push R c hd
    obtain ⟨u,hu,hi,hl⟩ := h d (fun t => by rw [mem_comap,← push_eval,he]; exact hc t)
      (fun x hx' => by
        rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff (mkH R) sur,he]
        exact hp ⟨x,hx',rfl⟩)
    rw [← he]
    refine ⟨inc R u,(uni d u).mpr hu,hi,?_⟩
    rintro _ ⟨x,hx',rfl⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact kPointsPullHom_mem_leviSubgroup_cocharPush _ d (hl x hx')

omit [Algebra.FiniteType k A] in
/-- Adjoining a subgroup centralising the actor preserves the conjugacy test. -/
theorem conjugacyTest_iff_sup_of_commute (X H C : Subgroup (Pt A))
    (hc : ∀ x ∈ C, ∀ y ∈ X, Commute x y) :
    ConjugacyTest X H ↔ ConjugacyTest X (H ⊔ C) := by
  have hl (c : Cocharacter k (Spec[k] A)) (h : ∀ t, cocharEval c t ∈ X) :
      C ≤ leviSubgroup k k c :=
    fun x hx => (mem_leviSubgroup_iff_commute c x).mpr fun t => (hc x hx _ (h t)).eq.symm
  constructor
  · intro h c hX hp
    obtain ⟨u,hu,hux,he⟩ := h c hX (le_sup_left.trans hp)
    have hb (x : Pt A) : x ∈ (leviSubgroup k k c).comap (MulAut.conj u⁻¹).toMonoidHom ↔
        u⁻¹ * x * u ∈ leviSubgroup k k c := by
      simp only [mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]
    have hh : H ⊔ C ≤ (leviSubgroup k k c).comap (MulAut.conj u⁻¹).toMonoidHom := by
      refine sup_le (fun x hx => (hb x).mpr (he x hx)) ?_
      intro x hx
      rw [hb,mul_assoc,(hc x hx _ hux).eq,inv_mul_cancel_left]
      exact hl c hX hx
    exact ⟨u,hu,hux,fun x hx => (hb x).mp (hh hx)⟩
  · intro h c hX hp
    obtain ⟨u,hu,hux,he⟩ := h c hX (sup_le hp ((hl c hX).trans (leviSubgroup_le_parSubgroup c k)))
    exact ⟨u,hu,hux,fun x hx => he x ((le_sup_left : H ≤ H ⊔ C) hx)⟩

end AlgebraicGeometry.GroupScheme
