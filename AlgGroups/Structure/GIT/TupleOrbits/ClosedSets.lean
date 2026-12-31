import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.GIT.TupleOrbits.Components
import AlgGroups.Structure.GIT.TupleOrbits.Definitions

/-! # Closed sets of tuples and finite extensions of acting groups

Use the same algebra of regular functions as for a single orbit. -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.RelativeOrbit
open DisconnectedKempf
variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type*}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- Zariski closedness in the ambient tuple space. -/
def ClosedSet (X : Set (I → Pt A)) : Prop :=
  ∀ x, (∀ f ∈ tupleFun k A I, (∀ y ∈ X, f y = 0) → f x = 0) → x ∈ X

theorem ClosedSet.preimage {X : Set (I → Pt B)} (h : ClosedSet X)
    (p : B →ₐc[k] A) : ClosedSet {v : I → Pt A | pull p ∘ v ∈ X} := by
  intro v hv
  refine h _ fun f hf hz => hv (fun y => f (pull p ∘ y)) ?_ fun y hy => hz _ hy
  clear hz
  induction hf using Algebra.adjoin_induction with
  | mem _ hmem =>
    obtain ⟨⟨i,b⟩,rfl⟩ := hmem
    exact coord_mem_tupleFun i (p b)
  | algebraMap r => exact (tupleFun k A I).algebraMap_mem r
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

private theorem extend_fun (j : B →ₐc[k] A) (hj : Function.Surjective j)
    (f : (I → Pt A) → k) (hf : f ∈ tupleFun k A I) :
    ∃ F ∈ tupleFun k B I, ∀ x : I → Pt A, F (pull j ∘ x) = f x := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨⟨i,a⟩,rfl⟩ := h
    obtain ⟨b,rfl⟩ := hj a
    exact ⟨_,coord_mem_tupleFun i b,fun _ => rfl⟩
  | algebraMap r => exact ⟨_,(tupleFun k B I).algebraMap_mem r,fun _ => rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨F,hF,e⟩ := h₁
    obtain ⟨G,hG,d⟩ := h₂
    exact ⟨F + G,add_mem hF hG,fun x => congrArg₂ (· + ·) (e x) (d x)⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨F,hF,e⟩ := h₁
    obtain ⟨G,hG,d⟩ := h₂
    exact ⟨F * G,mul_mem hF hG,fun x => congrArg₂ (· * ·) (e x) (d x)⟩

theorem ClosedSet.image_mk {J : Ideal A} [J.IsHopfIdeal k]
    {X : Set (I → Pt (A ⧸ J))} (h : ClosedSet X) :
    let j := Bialgebra.Quotient.mkBialgHom (R := k) J
    ClosedSet ((fun v => pull j ∘ v) '' X) := by
  intro j x hx
  have hi (i : I) : ∃ y, pull j y = x i := by
    refine exists_kPointsPullHom_mk_eq J ?_
    intro a ha
    refine hx _ (coord_mem_tupleFun i a) ?_
    rintro _ ⟨y,_,rfl⟩
    exact killsIdeal_kPointsPullHom_mk J (y i) a ha
  choose v hv using hi
  have he : pull j ∘ v = x := funext hv
  refine ⟨v,h v ?_,he⟩
  intro f hf hz
  obtain ⟨F,hF,e⟩ := extend_fun j Ideal.Quotient.mk_surjective f hf
  rw [← e,he]
  refine hx F hF ?_
  rintro _ ⟨y,hy,rfl⟩
  rw [e,hz y hy]

theorem ClosedSet.orbit {S' : Set (I → Pt A)} {S : Subgroup (Pt A)} {v : I → Pt A} (h : ClosedSet S')
    (hv : ∀ g ∈ S, conjTuples I g v ∈ S') {x} (hx : InClosure S v x) : x ∈ S' :=
  h _ fun _ hf hz => hx _ hf fun g hg => hz _ (hv g hg)

theorem Closed.set {S : Subgroup (Pt A)} {v : I → Pt A} (h : Closed S v) :
    ClosedSet {x | ∃ g ∈ S, x = conjTuples I g v} :=
  fun x hx => h x fun f hf hz => hx f hf (by rintro _ ⟨g,hg,rfl⟩; exact hz g hg)

/-- Finite extension in the source of an action on tuples. -/
theorem closed_iff_of_finite_extension [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    {C : Type*} [Group C] (p : C →* Pt A) (S : Subgroup C) [S.Normal]
    (φ : A →ₐc[k] B) (hi : S.index ≠ 0) (hr : (pull φ).range = S.map p) (v : I → Pt A) :
    Closed p.range v ↔ Closed (S.map p) v := by
  constructor
  · intro h x hx
    obtain ⟨_,⟨g,rfl⟩,hxg⟩ := h x fun f hf hz => hx f hf (by
      rintro _ ⟨a,_,rfl⟩
      exact hz _ ⟨a,rfl⟩)
    exact no_other_component p S φ hi hr hx g hxg
  · intro h x hx
    obtain ⟨g,hg⟩ := finite_union p S hi hx
    obtain ⟨_,⟨b,_,rfl⟩,eb⟩ := h _ hg
    refine ⟨p g * p b,p.range.mul_mem ⟨g,rfl⟩ ⟨b,rfl⟩,?_⟩
    rw [map_mul,Equiv.Perm.mul_apply,← eb,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

/-- Finite extension of the acting group, with its connected component
presented by the morphism φ. -/
theorem closed_iff_of_component [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    (φ : A →ₐc[k] B) {T S : Subgroup (Pt A)} (hS : (pull φ).range = S)
    (hs : S ≤ T) [S.Normal] (hi : S.index ≠ 0) (v : I → Pt A) :
    Closed T v ↔ Closed S v := by
  have hj : (S.subgroupOf T).index ≠ 0 :=
    ne_zero_of_dvd_ne_zero hi (relIndex_dvd_index_of_le hs)
  have he := map_subgroupOf_eq_of_le hs
  have h := closed_iff_of_finite_extension T.subtype (S.subgroupOf T) φ hj (hS.trans he.symm) v
  rwa [he,T.range_subtype] at h

/-- The closed-orbit test is unchanged for an actor between G° and G. -/
theorem closed_iff_top [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (T : Subgroup (Pt A)) (h : killSubgroup (k := k) (identityComponentIdeal k A) ≤ T)
    (v : I → Pt A) : Closed T v ↔ Closed ⊤ v := by
  let J := identityComponentIdeal k A
  let j := Bialgebra.Quotient.mkBialgHom (R := k) J
  let S := killSubgroup (k := k) J
  have hr : (pull j).range = S := by
    ext x
    rw [mem_killSubgroup_iff]
    exact ⟨by rintro ⟨y,rfl⟩; exact killsIdeal_kPointsPullHom_mk J y,
      exists_kPointsPullHom_mk_eq J⟩
  have hi : S.index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  exact (closed_iff_of_component j hr h hi v).trans
    (closed_iff_of_component j hr le_top hi v).symm

theorem closed_conj {S : Subgroup (Pt A)} {v w : I → Pt A}
    {g : Pt A} (hg : g ∈ S) (he : w = conjTuples I g v) :
    Closed S v ↔ Closed S w := by
  have forward {a b : I → Pt A} {x : Pt A} (hx : x ∈ S) (e : b = conjTuples I x a)
      (h : Closed S a) : Closed S b := by
    subst b
    intro y hy
    obtain ⟨r,hr,er⟩ := h y ((inClosure_of_mem hx a).trans hy)
    refine ⟨r*x⁻¹,S.mul_mem hr (S.inv_mem hx),?_⟩
    rwa [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]
  refine ⟨forward hg he,forward (S.inv_mem hg) ?_⟩
  rw [he,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

end AlgebraicGeometry.GroupScheme.RelativeOrbit
