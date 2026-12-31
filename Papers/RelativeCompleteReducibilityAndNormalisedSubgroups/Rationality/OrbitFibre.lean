import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Comparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Specialisations

/-! # The rational orbit fibre in Theorem 7.9

We distinguish the image of the ground points of K from the
ground points of the quotient. The two groups may differ. Specialisations
lift by a positive multiple, as in Lemma 7.2.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

section Orbit

variable {G D Q : Type*} [Group G] [Group D] [Group Q] {n : ℕ}

private theorem mem_projected_iff (j : D →* G) (p : D →* Q)
    (hj : Function.Injective j) {T : Subgroup G} (ht : T ≤ j.range)
    (v : Fin n → D) (y : Fin n → Q) :
    y ∈ tupleOrbit ((T.comap j).map p) (p ∘ v) ↔
      ∃ w : Fin n → D, p ∘ w = y ∧ j ∘ w ∈ tupleOrbit T (j ∘ v) := by
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,he⟩
    refine ⟨fun i => g * v i * g⁻¹, ?_, j g, hg, fun i => ?_⟩
    · funext i
      rw [he]
      simp only [Function.comp_apply,map_mul,map_inv]
    · simp only [Function.comp_apply,map_mul,map_inv]
  · rintro ⟨w,rfl,g,hg,he⟩
    obtain ⟨a,rfl⟩ := ht hg
    refine ⟨p a,⟨a,hg,rfl⟩,fun i => ?_⟩
    have hw : w i = a * v i * a⁻¹ := hj (by rw [map_mul,map_mul,map_inv]; exact he i)
    simp only [Function.comp_apply,hw,map_mul,map_inv]

private theorem orbit_eq_of_mem {S T : Subgroup Q} (hst : S ≤ T) {v w : Fin n → Q}
    (h : w ∈ tupleOrbit S v) : tupleOrbit T v = tupleOrbit T w := by
  obtain ⟨a,ha,he⟩ := h
  have hw : w ∈ tupleOrbit T v := ⟨a,hst ha,he⟩
  have hv : v ∈ tupleOrbit T w := ⟨a⁻¹,inv_mem (hst ha),fun i => by rw [he]; group⟩
  exact Set.Subset.antisymm (fun _ hx => tupleOrbit_trans hv hx)
    (fun _ hx => tupleOrbit_trans hw hx)

end Orbit

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
  {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}
  {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)} {n : ℕ}

local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k (Geo A) K
local notation "ιN" => affinePoints (k := k) (A := Geo A) (D := Geo D) j
local notation "πN" => affinePoints (k := k) (A := Geo B) (D := Geo D) π
local notation "Tₖ" => rationalPointsIn (k := k) (A₀ := A) F Kₛ

/-- Test one minimal degeneration. If the rational suborbit is
closed under all quotient cocharacters then the full orbit is closed. -/
private theorem closed_of_suborbit (hQ : IsReductive k (Spec[k] (Geo B)))
    {T : Subgroup (Points (Spec[k] (Geo B)) (baseSpec k))} (ht : T ≤ rationalPoints F k B)
    {v : Fin n → Points (Spec[k] (Geo B)) (baseSpec k)}
    (h : IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) (tupleOrbit T v)) :
    IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) (tupleOrbit (rationalPoints F k B) v) := by
  have htop : ((ClosedSubgroupScheme.top (Spec[k] (Geo B)))).IsReductive k := hQ
  have hf := defined_top (F := F) hQ
  obtain ⟨c,hc,hm,_⟩ := exists_rational_semisimplification hQ htop hf (tupleSubgroup v)
  obtain ⟨w,hw⟩ := exists_tupleLimit_iff.mpr hm.prop.2
  have ht' := tuple_CR_iff_cocharacter_closed (v := v) hQ htop hf
  have hl := tuple_CR_iff_one_limit hQ htop hf hc hm hw
  rw [rationalPointsIn,ClosedSubgroupScheme.top_pointsSubgroup,inf_top_eq] at ht' hl
  obtain ⟨g,hg,he⟩ := h v (mem_tupleOrbit T v) c hc w hw
  exact ht'.mp (hl.mpr ⟨g,ht hg,he⟩)

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

set_option maxHeartbeats 700000 in
/-- Journal Theorem 7.9. Y is the projected orbit of rational K-points.
X is its full inverse image in Nⁿ, viewed inside Gⁿ. -/
theorem theorem_7_9 (h : GroundNormaliser F K j π) [_hn : NeZero n]
    (v : Fin n → Points (Spec[k] (Geo D)) (baseSpec k)) :
    let Y := tupleOrbit (Subgroup.map πN (Subgroup.comap ιN Tₖ)) (πN ∘ v)
    let X := (fun w => ιN ∘ w) '' {w : Fin n → Points (Spec[k] (Geo D)) (baseSpec k) | πN ∘ w ∈ Y}
    let P := IsCocharacterClosedOver F Kₛ (tupleOrbit Tₖ (ιN ∘ v))
    (P ↔ IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) Y) ∧
    (P ↔ IsCocharacterClosedOver F Kₛ X) ∧
    (P ↔ ∀ w ∈ X, IsCocharacterClosedOver F Kₛ (tupleOrbit Tₖ w)) := by
  intro Y X P
  have hj := affinePoints_injective j h.immersion.surj
  have proj := mem_projected_iff ιN πN hj h.rational_actor_le v
  have h₁ : P ↔ IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) Y := by
    constructor
    · intro hv y hy d hd z hz
      obtain ⟨w,rfl,hw⟩ := (proj y).mp hy
      obtain ⟨u,he,c,hc,hl⟩ := h.lift_specialization hd hz
      exact (proj z).mpr ⟨u,he,hv _ hw _ hc _ hl⟩
    · intro hy
      exact (theorem_7_7 h v).mpr (closed_of_suborbit h.supplement.1 h.projected_actor_le hy)
  have h₂ : IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) Y ↔ IsCocharacterClosedOver F Kₛ X := by
    constructor
    · rintro hy _ ⟨w,hw,rfl⟩ c hc z hz
      obtain ⟨u,he,d,hd,hl⟩ := h.push_specialization hc hz
      exact ⟨u,hy _ hw _ hd _ hl,he⟩
    · intro hx y hy d hd z hz
      obtain ⟨w,rfl,_⟩ := (proj y).mp hy
      obtain ⟨u,he,c,hc,hl⟩ := h.lift_specialization hd hz
      obtain ⟨u',hu',hu⟩ := hx _ ⟨w,hy,rfl⟩ c hc _ hl
      have hu'' : u' = u := funext fun i => hj (congrFun hu i)
      subst u'
      exact he ▸ (show πN ∘ u ∈ Y from hu')
  refine ⟨h₁,h₁.trans h₂,?_,fun hx => hx _ ⟨v,mem_tupleOrbit _ _,rfl⟩⟩
  rintro hv _ ⟨w,hw,rfl⟩
  apply (theorem_7_7 h w).mpr
  have he := orbit_eq_of_mem h.projected_actor_le (show πN ∘ w ∈ Y from hw)
  rw [← he]
  exact (theorem_7_7 h v).mp hv

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
