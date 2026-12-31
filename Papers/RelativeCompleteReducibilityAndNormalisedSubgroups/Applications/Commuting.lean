import CompleteReducibility.CommutingReduction
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.ComponentCover
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # Relative commuting products in Corollary 4.11

GLR Corollary 4.11. The identity component of the normaliser quotient is
covered by the derived group of K°, so goodness is tested on K itself.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation "Rel" H:max => IsRelativelyGCompletelyReducible k A Kₛ
  (Subgroup.map (MulEquiv.toMonoidHom (ev A)) (Subgroup.map (inc Rₙ) H))
include hG hK

variable [IsDomain B]

/-- Pass the absolute result on K° to the connected quotient Q = N/C. -/
private theorem commutation_in_quotient (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ)
    (h : CommutingConnectedProductGCR k ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K))) :
    CommutingConnectedProductGCR k B := by
  have := isReduced_of_isReductive hK
  obtain ⟨q,hq,hfin⟩ := quotient_component_cover hG K hK π hs hk
  have hU := isReductive_quotient_identityComponentIdeal hK
  have hB := (comparison_points hG K hK π hs hk).1
  have : IsDomain (((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K)) ⧸
      derivedIdeal k ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K))) := isDomain_quotient_derivedIdeal
  exact .of_component hB (commutingConnectedProductGCR_of_isogeny' q hq hfin
    (isReductive_quotient_identityComponentIdeal hB) (isReductive_derivedSubgroup hU) (h.of_derived hU))

private theorem relative_commuting_product
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ)
    (h : CommutingConnectedProductGCR k B)
    (X Y : Subgroup Npts) (hX : IsConnectedClosedPoints X) (hY : IsConnectedClosedPoints Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) (hx : Rel X) (hy : Rel Y) :
    Rel (X ⊔ Y) := by
  have ht := (comparison_points hG K hK π hs hk).2
  rw [ht,Subgroup.map_sup]
  refine h.apply_points (imageStable_conn B _ π X hX) (imageStable_conn B _ π Y hY)
    ?_ ((ht X).mp hx) ((ht Y).mp hy)
  rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy',rfl⟩
  exact (hc x hx' y hy').map _

/-- Journal Corollary 4.11 in characteristic zero. Reductivity of the
product in the connected quotient suffices. -/
theorem corollary_4_11_char_zero [CharZero k]
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ)
    (X Y : Subgroup Npts) (hX : IsConnectedClosedPoints X) (hY : IsConnectedClosedPoints Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) (hx : Rel X) (hy : Rel Y) :
    Rel (X ⊔ Y) := by
  exact relative_commuting_product hG K hK π hs hk
    (.of_charZero (comparison_points hG K hK π hs hk).1) X Y hX hY hc hx hy

local notation "D" => ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K))
local notation "red" => isReductive_quotient_identityComponentIdeal hK

variable [_root_.IsReduced (A ⧸ K)]

set_option maxHeartbeats 600000 in
/-- Journal Corollary 4.11, with Bate–Martin–Röhrle 1.3 explicit only for
the exceptional factors of K°. Products of commuting subgroups are joins. -/
theorem corollary_4_11_of_exceptional
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ)
    (T : Ideal D) [T.IsHopfIdeal k] [IsDomain (D ⧸ T)] (hT : IsMaxTorusIdeal k D T)
    (b : (reductiveRootDatum T red hT).Base)
    (hp : 3 < ringChar k ∨ IsGoodCharGroup T red hT (ringChar k))
    (hex : ∀ C, (simpleFactorType T red hT b C).isExceptional →
      (3 < ringChar k ∨ (simpleFactorType T red hT b C).IsGoodChar (ringChar k)) →
      CommutingConnectedProductGCR k (D ⧸ simpleFactorIdeal T red hT C))
    (X Y : Subgroup Npts) (hX : IsConnectedClosedPoints X) (hY : IsConnectedClosedPoints Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) (hx : Rel X) (hy : Rel Y) :
    Rel (X ⊔ Y) := by
  have h := commutation_in_quotient hG K hK π hs hk (.of_exceptional red T hT b hp hex)
  exact relative_commuting_product hG K hK π hs hk h X Y hX hY hc hx hy

/-- Journal Corollary 4.11 when every simple factor of K° is classical. -/
theorem corollary_4_11_classical
    (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Cₙ)
    (T : Ideal D) [T.IsHopfIdeal k] [IsDomain (D ⧸ T)] (hT : IsMaxTorusIdeal k D T)
    (b : (reductiveRootDatum T red hT).Base)
    (hp : 3 < ringChar k ∨ IsGoodCharGroup T red hT (ringChar k))
    (hcl : ∀ C, (simpleFactorType T red hT b C).IsClassical)
    (X Y : Subgroup Npts) (hX : IsConnectedClosedPoints X) (hY : IsConnectedClosedPoints Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) (hx : Rel X) (hy : Rel Y) :
    Rel (X ⊔ Y) := by
  refine corollary_4_11_of_exceptional hG K hK π hs hk T hT b hp ?_ X Y hX hY hc hx hy
  intro C he
  have h : ∀ t : SimpleDynkinType, t.IsClassical → ¬ t.isExceptional := by
    intro t
    cases t <;> simp [SimpleDynkinType.IsClassical,SimpleDynkinType.isExceptional]
  exact False.elim (h _ (hcl C) he)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
