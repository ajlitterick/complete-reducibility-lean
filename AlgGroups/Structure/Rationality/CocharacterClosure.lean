import AlgGroups.Structure.Dynamic.ActionLimits
import AlgGroups.Structure.Rationality.Points

/-! # Rational cocharacter-closure on an algebraic variety

Use the action on the geometric fibre of the variety. Rationality is
required of the cocharacters and the group elements, while the points
of the variety and the limiting curves are geometric. For the whole
acting group take K to be the top closed subgroup. This also allows
restriction to the actors K inside G in the simultaneous conjugation tests.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.Action

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] {X : Over (Spec ↧k)}
variable (F) (α : Action (Spec[k] (k ⊗[F] A)) X)
  (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A)))

/-- The orbit K(F) · x on geometric points. -/
def rationalOrbit (x : baseSpec k ⟶ X) : Set (baseSpec k ⟶ X) :=
  {y | ∃ g ∈ rationalPoints F k A ⊓ K.pointsSubgroup (baseSpec k), α.smulPoints g x = y}

/-- Test the limits at the chosen orbit representative. -/
def HasCocharacterClosedOrbitOver (x : baseSpec k ⟶ X) : Prop :=
  ∀ c, RationalIn F K c → ∀ y, α.HasCocharacterLimit c x y →
    y ∈ rationalOrbit F α K x

/-- Test the limits at every point of a subset. -/
def IsCocharacterClosedSetOver (S : Set (baseSpec k ⟶ X)) : Prop :=
  ∀ x ∈ S, ∀ c, RationalIn F K c → ∀ y, α.HasCocharacterLimit c x y →
    y ∈ S

/-- Arbitrary unions of cocharacter-closed sets are cocharacter-closed. -/
theorem isCocharacterClosedSetOver_sUnion (T : Set (Set (baseSpec k ⟶ X)))
    (ht : ∀ S ∈ T, IsCocharacterClosedSetOver F α K S) :
    IsCocharacterClosedSetOver F α K (⋃₀ T) := by
  rintro x ⟨S,hs,hx⟩ c hc y hl
  exact ⟨S,hs,ht S hs x hx c hc y hl⟩

/-- The cocharacter topology specified by its closed sets. -/
theorem exists_cocharacterTopology :
    ∃ τ : TopologicalSpace (baseSpec k ⟶ X),
      ∀ S, @IsClosed _ τ S ↔ IsCocharacterClosedSetOver F α K S := by
  let 𝒞 := {S | IsCocharacterClosedSetOver F α K S}
  have h₀ : ∅ ∈ 𝒞 := fun _ hx => False.elim hx
  have hi (T) (ht : T ⊆ 𝒞) : ⋂₀ T ∈ 𝒞 := by
    intro x hx c hc y hl
    exact Set.mem_sInter.mpr fun S hs => ht hs x (Set.mem_sInter.mp hx S hs) c hc y hl
  have hu (S) (hs : S ∈ 𝒞) (T) (ht : T ∈ 𝒞) : S ∪ T ∈ 𝒞 :=
    fun x hx c hc y hl => Or.imp (fun h => hs x h c hc y hl) (fun h => ht x h c hc y hl) hx
  let τ := TopologicalSpace.ofClosed 𝒞 h₀ hi hu
  refine ⟨τ,fun S => ?_⟩
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ 𝒞 ↔ S ∈ 𝒞
  rw [compl_compl]

end AlgebraicGeometry.GroupScheme.Action
