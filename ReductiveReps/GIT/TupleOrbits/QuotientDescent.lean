import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.GIT.TupleOrbits.Fibre
import ReductiveReps.GIT.TupleOrbits.HilbertMumford

/-! # Descent for the closedness of a projected orbit

For the implication (3) → (2) in Theorem 4.12 it suffices to restrict
the closed set to the finite-kernel supplement from Lemma 3.1. A
destabilising cocharacter in the supplement would give a limit in this
closed set whose projection lies outside the orbit.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
open DisconnectedKempf RelativeOrbit
variable {k A B D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D] {n : ℕ}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

private theorem limit_image (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    (x : Pt A) (hx : x ∈ parSubgroup k k c)
    (hy : pull f x ∈ parSubgroup k k (cocharPush f c)) :
    pull f (limitMapPoints c ⟨x,hx⟩) = limitMapPoints (cocharPush f c) ⟨pull f x,hy⟩ := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  change (limitMapPoints c ⟨x,hx⟩).ofConv (f b) = _
  rw [limitMapPoints_ofConv_apply,limitMapPoints_ofConv_apply,← orbitHom_coeff,← orbitHom_coeff]
  exact congrArg (fun z : WithConv (B →ₐ[k] GmHopf k) => (z.ofConv b).coeff 0)
    (orbitHom_pointsPullHom_of_bialgHom f c _ (cocharAlg_cocharPush f c) k x).symm

variable [IsAlgClosed k] [Algebra.FiniteType k D] [Algebra.FiniteType k B] [_root_.IsReduced B]

private theorem closed_image_of_cover (hr : IsReductive k (Spec[k] D))
    (f : B →ₐc[k] D) (hs : Function.Surjective (pull f)) (hf : Finite (pull f).ker)
    (Y : Subgroup (Pt B)) (hY : V (identityComponentIdeal k B) ≤ Y)
    (x : Fin n → Pt D)
    (hc : ClosedSet {w : Fin n → Pt D | ∃ g ∈ Y,
      pull f ∘ w = conjTuples (Fin n) g (pull f ∘ x)}) :
    Closed Y (pull f ∘ x) := by
  apply (closed_iff_top Y hY _).mpr
  rw [← MonoidHom.range_eq_top.mpr hs,closed_iff_allLimits f hr]
  intro c hp
  have hx (i) : x i ∈ parSubgroup k k c := reflect_parabolic f hs hf c (hp i)
  let I := identityComponentIdeal k D
  have hm (g : Pt D) (hg : g ∈ (inc I).range) :
      ∃ a ∈ Y, pull f ∘ conjTuples (Fin n) g x = conjTuples (Fin n) a (pull f ∘ x) := by
    obtain ⟨z,rfl⟩ := hg
    obtain ⟨q,_,he⟩ := restrict_epi f hs
    refine ⟨pull f (inc I z),hY ?_,?_⟩
    · rw [← he z]
      exact (inc_range _).le ⟨_,rfl⟩
    · ext i : 1
      simp only [Function.comp_apply,conjTuples_apply,map_mul,map_inv]
  have hcl : InClosure (inc I).range x (fun i => limitMapPoints c ⟨x i,hx i⟩) := by
    have he := restrict_push I c (cocharFactorsThrough_identityComponentIdeal' c)
    have h := limit_in_closure (mkH I) (z := x) (cocharRestrict I c (cocharFactorsThrough_identityComponentIdeal' c))
    rw [he] at h
    exact h hx
  obtain ⟨g,_,he⟩ := hc.orbit hm hcl
  refine ⟨g,hs g,?_⟩
  rw [← he]
  exact funext fun i => (limit_image f c (x i) (hx i) (hp i)).symm

theorem closed_projection_iff {J : Ideal A} [J.IsHopfIdeal k]
    (π : B →ₐc[k] (A ⧸ J)) (m : (A ⧸ J) →ₐc[k] D)
    (hr : IsReductive k (Spec[k] D))
    (hs : Function.Surjective (pull (m.comp π))) (hf : Finite (pull (m.comp π)).ker)
    (T : Subgroup (Pt (A ⧸ J))) (ht : V (identityComponentIdeal k B) ≤ T.map (pull π))
    (v : Fin n → Pt (A ⧸ J)) :
    Closed (T.map (pull π)) (pull π ∘ v) ↔ ClosedSet (orbitFibre (inc J) (pull π) T v) := by
  refine ⟨fun h => ((h.set).preimage π).image_mk,fun h => ?_⟩
  choose x hx using fun i => hs (pull π (v i))
  have he : pull (m.comp π) ∘ x = pull π ∘ v := funext hx
  rw [← he]
  apply closed_image_of_cover hr _ hs hf _ ht x
  rw [he]
  have ht' := h.preimage (m.comp (mkH J))
  convert ht' using 1
  ext w
  constructor
  · intro hw
    exact ⟨pull m ∘ w,hw,rfl⟩
  · rintro ⟨y,hy,e⟩
    have eh : y = pull m ∘ w := funext fun i =>
      kPointsPullHom_mk_injective J (congrFun e i)
    subst y
    exact hy

end AlgebraicGeometry.GroupScheme
