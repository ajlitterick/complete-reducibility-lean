import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Dynamic.ParabolicIntersection
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Morphisms.NestedEmbeddings
import AlgGroups.Structure.RootDatum.BialgEquivTransport
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-! # Conjugation and limits in a normaliser

A point of the normaliser acts on the subgroup by a group scheme
automorphism. If the cocharacter is in the subgroup and the limit
exists, it stays in the coset of the original point.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

omit [Algebra.FiniteType k A] in
theorem limit_in_normaliser_coset {X : Subgroup (Pt A)} (hX : IsZariskiClosedPoints X)
    (c : Cocharacter k (Spec[k] A)) (hc : ∀ t, cocharEval c t ∈ X)
    {x : Pt A} (hn : x ∈ normalizer (X : Set (Pt A))) (hx : x ∈ parSubgroup k k c) :
    (limitMapPoints c ⟨x,hx⟩)⁻¹ * x ∈ X := by
  rw [← inv_mem_iff, mul_inv_rev, inv_inv]
  apply hX
  intro a ha
  let b := leftTransAlgHom x⁻¹ a
  have hl : KillsIdeal k A (Ideal.span {b}) (limitMapPoints c ⟨x,hx⟩) := by
    apply BMR.killsIdeal_limit_of_conj c _ (limitMapPoints_ofConv_apply c _)
    intro t s hs
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [map_mul]
    suffices h : (cocharEval c t * x * (cocharEval c t)⁻¹).ofConv b = 0 by rw [h,zero_mul]
    change ((cocharEval c t * x * (cocharEval c t)⁻¹).ofConv.comp (leftTransAlgHom x⁻¹)) a = 0
    rw [comp_leftTransAlgHom,← mul_assoc x⁻¹,← mul_assoc x⁻¹]
    exact ha _ (X.mul_mem ((mem_set_normalizer_iff''.mp hn _).mp (hc t)) (X.inv_mem (hc t)))
  rw [← comp_leftTransAlgHom]
  exact hl b (Ideal.subset_span (Set.mem_singleton b))

variable [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f)
local notation "X" => MonoidHom.range (pull f)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] [_root_.IsReduced B] in
include hf in
theorem pull_injective_of_surjective : Function.Injective (pull f) := by
  intro x y h
  apply WithConv.ofConv_injective
  ext b
  obtain ⟨a,rfl⟩ := hf b
  exact congrArg (fun g : Pt A => g.ofConv a) h

include hf in
theorem normaliser_restriction [_root_.IsReduced A]
    {g : Pt A} (hn : g ∈ normalizer (X : Set (Pt A))) :
    ∃ e : B ≃ₐc[k] B, ∀ x, pull f (pull e.toBialgHom x) = g * pull f x * g⁻¹ := by
  let I := RingHom.ker f.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  let q := f.comp (conjBialgEquiv g).toBialgHom
  have hq (x : Pt B) : pull q x = g * pull f x * g⁻¹ :=
    WithConv.ofConv_injective (comp_conjAlgEquiv (pull f x) g)
  have he : (pull q).range = X := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rw [hq]
      exact (mem_normalizer_iff.mp hn _).mp (show pull f y ∈ X from ⟨y,rfl⟩)
    · intro hx
      obtain ⟨y,hy⟩ := (mem_set_normalizer_iff''.mp hn x).mp hx
      exact ⟨y,by rw [hq,hy,← mul_assoc g,mul_inv_cancel_left,mul_inv_cancel_right]⟩
  have hker (a : A) : q a = 0 ↔ a ∈ I := by
    have h (j : A →ₐc[k] B) : j a = 0 ↔ ∀ x ∈ (pull j).range, x.ofConv a = 0 := by
      constructor
      · rintro ha _ ⟨y,rfl⟩
        change y.ofConv (j a) = 0
        rw [ha,map_zero]
      · exact fun hz => eq_zero_of_forall_ofConv (k := k) fun y => hz _ ⟨y,rfl⟩
    change q a = 0 ↔ f a = 0
    rw [h q,h f,he]
  let a := quotBialgEquivOfSurjective I f hf (fun _ => Iff.rfl)
  let b := quotBialgEquivOfSurjective I q (hf.comp (conjBialgEquiv g).surjective) hker
  let e := a.symm.trans b
  have hcomp : e.toBialgHom.comp f = q := by
    refine BialgHom.ext fun x => ?_
    change b (a.symm (a (Ideal.Quotient.mk I x))) = _
    rw [a.symm_apply_apply]
    rfl
  refine ⟨e,fun x => ?_⟩
  rw [← hq,← hcomp,kPointsPullHom_comp,MonoidHom.comp_apply]

end AlgebraicGeometry.GroupScheme
