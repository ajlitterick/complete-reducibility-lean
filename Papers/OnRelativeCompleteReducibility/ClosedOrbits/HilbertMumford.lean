import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitProjection
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitDescent

/-! # The relative orbit criterion for tuples of arbitrary cardinality -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable (φ : A →ₐc[k] B)

/-- Zariski closedness on points, using polynomial functions in any
finite collection of the coordinates. -/
def Closed (S : Subgroup (WithConv (A →ₐ[k] k))) (v : I → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ x, InClosure S v x → ∃ g ∈ S, x = conjTuples I g v

/-- Test limits along the given source, at the initial tuple only. -/
def AllLimits (v : I → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] B), ∀ hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c),
    ∃ g ∈ (kPointsPullHom (k := k) φ).range,
      (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) = conjTuples I g v

lemma allLimits_of_closed [Infinite k]
    (h : Closed (kPointsPullHom (k := k) φ).range v) : AllLimits φ v :=
  fun c hP => h _ (limit_in_closure φ c hP)

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- Relative Hilbert–Mumford, allowing infinite tuples. -/
theorem hilbert_mumford (hred : IsReductive k (Spec[k] B))
    (hx : InClosure (kPointsPullHom (k := k) φ).range v x)
    (hne : ∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples I g v) :
    ∃ (c : Cocharacter k (Spec[k] B))
      (hP : ∀ i, v i ∈ parSubgroup k k (cocharPush φ c)),
      ∀ g ∈ (kPointsPullHom (k := k) φ).range,
        (fun i => limitMapPoints (cocharPush φ c) ⟨v i,hP i⟩) ≠ conjTuples I g v := by
  obtain ⟨n,f,hf⟩ := exists_surjective_glHopf (k := k) A
  obtain ⟨m,t,_,_,_,ht⟩ := exists_generating_subtuple f v
  obtain ⟨c,hP,hn⟩ := finite_hilbert_mumford φ hred (reindex hx t)
    (fun g hg => mt (orbit_iff hf ht hx g).mpr (hne g hg))
  have h := (parabolic_iff hf ht (cocharPush φ c)).mp hP
  refine ⟨c,h,fun g hg he => hn g hg ?_⟩
  exact funext fun i => congrFun he (t i)

/-- No connectedness assumption, no reductivity of the ambient
group, no restriction on the type of indices. -/
theorem closed_iff_allLimits (hred : IsReductive k (Spec[k] B)) :
    Closed (kPointsPullHom (k := k) φ).range v ↔ AllLimits φ v := by
  refine ⟨allLimits_of_closed φ,fun h x hx => ?_⟩
  by_contra! hn
  obtain ⟨c,hP,he⟩ := hilbert_mumford φ hred hx hn
  obtain ⟨g,hg,hg'⟩ := h c hP
  exact he g hg hg'

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
