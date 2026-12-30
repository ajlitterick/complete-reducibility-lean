import Papers.OnRelativeCompleteReducibility.Parabolics.Reconstruction
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviIntersections

/-!
# When does the ordinary maximal test work?

Among subfamilies giving a uniform test for relative CR, the maximal
allowed parabolics left after excluding R-Levis form the least one.
A missed member itself gives a counterexample. If witnesses must also
belong to the subfamily, the extra condition can be tested on Levis.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- An allowed parabolic regarded as a subgroup is relatively CR
exactly when it is an R-Levi. -/
theorem IsRelativeRParabolic.relativeCR_iff_isRLevi (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) :
    IsRelativelyGCompletelyReducible k A K P ↔ IsRLevi k A P := by
  constructor
  · intro h
    obtain ⟨Q, hQ, hp⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hP le_rfl
    simpa only [inf_eq_left.mpr hp] using hQ.isRLevi
  · intro hl
    simpa only [inf_idem] using ((hP.self_partner_iff_isRLevi hG).mpr hl).relativeCR_inf hG

/-- No ambient R-Levi intersection with P can strictly enlarge the
intersection with an actual partner. -/
theorem IsRelativeParabolicPartner.inf_eq_of_isRLevi (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q)
    (hle : P ⊓ Q ≤ S) (hl : IsRLevi k A (P ⊓ S)) : P ⊓ S = P ⊓ Q := by
  obtain ⟨c, rfl, rfl⟩ := h
  refine le_antisymm ?_ (le_inf inf_le_left hle)
  rw [dynamicParabolic_inter_neg] at hle ⊢
  apply dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ _ hl
  intro t
  exact hle ((killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
    (cocharFactorsThrough_dynamicLeviIdeal _) t))

/-- The signed partner of P containing a specified allowed Levi of P
is unique. -/
theorem IsRelativeParabolicPartner.eq_of_inf_le (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) (h' : IsRelativeParabolicPartner k A K P S)
    (hle : P ⊓ Q ≤ S) : S = Q := by
  have he := h.inf_eq_of_isRLevi hG hle h'.isRLevi
  have hr := h'.isRLeviOf_right
  obtain ⟨c, rfl, rfl⟩ := h
  rw [dynamicParabolic_inter_neg] at he
  rw [he] at hr
  exact hr.eq_neg_of_inf_eq hG he

variable {F : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop}

/-- Omission of a maximal non-Levi member makes the test at P
ineffective. Every tested overgroup is its own signed partner. -/
theorem IsMaximalRelativeNonLevi.counterexample_of_missing
    (hG : IsReductive k (Spec[k] A)) (hP : IsMaximalRelativeNonLevi k A K P)
    (hF : ∀ Q, F Q → IsRelativeRParabolic k A K Q) (hn : ¬ F P) :
    (∀ Q, F Q → P ≤ Q → IsRelativeParabolicPartner k A K Q Q) ∧
    ¬ IsRelativelyGCompletelyReducible k A K P := by
  refine ⟨fun Q hQ hp => ?_, mt (hP.prop.1.relativeCR_iff_isRLevi hG).mp hP.prop.2⟩
  apply ((hF Q hQ).self_partner_iff_isRLevi hG).mpr
  by_contra h
  have he := le_antisymm hp (hP.2 ⟨hF Q hQ, h⟩ hp)
  exact hn (he.symm ▸ hQ)

/-- A subfamily tests all subgroups using arbitrary allowed partners
exactly when it contains all maximal non-Levi members. -/
theorem subfamily_partner_forall_iff (hG : IsReductive k (Spec[k] A))
    (hF : ∀ P, F P → IsRelativeRParabolic k A K P) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, F P → H ≤ P → ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
    ∀ P, IsMaximalRelativeNonLevi k A K P → F P := by
  constructor
  · intro h P hP
    by_contra hn
    obtain ⟨hp, hnot⟩ := hP.counterexample_of_missing hG hF hn
    exact hnot ((h P).mpr fun Q hQ hle => ⟨Q, hp Q hQ hle, hle⟩)
  · intro h H
    exact ⟨fun hc P hp => isRelativelyGCompletelyReducible_iff_exists_partner.mp hc P (hF P hp),
      fun hm => (isRelativelyGCompletelyReducible_iff_maximalNonLevi_partner hG).mpr
        fun P hp => hm P (h P hp)⟩

/-- Requiring the witness in the subfamily as well forces closure
under signed opposition. Test necessity on H = P ∩ Q. -/
theorem subfamily_signed_forall_iff (hG : IsReductive k (Spec[k] A))
    (hF : ∀ P, F P → IsRelativeRParabolic k A K P) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, F P → H ≤ P → ∃ Q, F Q ∧ IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
    (∀ P, IsMaximalRelativeNonLevi k A K P → F P) ∧
      ∀ P Q, F P → IsRelativeParabolicPartner k A K P Q → F Q := by
  constructor
  · intro h
    constructor
    · intro P hP
      by_contra hn
      obtain ⟨hp, hnot⟩ := hP.counterexample_of_missing hG hF hn
      exact hnot ((h P).mpr fun Q hQ hle => ⟨Q, hQ, hp Q hQ hle, hle⟩)
    · intro P Q hp hPQ
      obtain ⟨S, hs, hS, hle⟩ := (h _).mp (hPQ.relativeCR_inf hG) P hp inf_le_left
      exact (hPQ.eq_of_inf_le hG hS hle) ▸ hs
  · rintro ⟨h, hstable⟩ H
    rw [((subfamily_partner_forall_iff hG hF).mpr h) H]
    exact forall_congr' fun P => forall_congr' fun hp => forall_congr' fun _ =>
      exists_congr fun Q => (and_iff_right_of_imp fun h => hstable P Q hp h.1).symm

/-- Any test recognising relative complete reducibility of intersections
of two members of F has the same criterion for detecting all H.
Every signed intersection of a member must be realised inside F. -/
theorem subfamily_intersection_forall_iff (hG : IsReductive k (Spec[k] A))
    (hF : ∀ P, F P → IsRelativeRParabolic k A K P)
    {T : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop}
    (hT : ∀ P Q, F P → F Q →
      (IsRelativelyGCompletelyReducible k A K (P ⊓ Q) ↔ T (P ⊓ Q))) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, F P → H ≤ P → ∃ Q, F Q ∧ H ≤ Q ∧ T (P ⊓ Q)) ↔
    (∀ P, IsMaximalRelativeNonLevi k A K P → F P) ∧
      ∀ P Q, F P → IsRelativeParabolicPartner k A K P Q → ∃ S, F S ∧ P ⊓ S = P ⊓ Q := by
  constructor
  · intro h
    constructor
    · intro P hP
      by_contra hn
      obtain ⟨hp, hnot⟩ := hP.counterexample_of_missing hG hF hn
      exact hnot ((h P).mpr fun Q hQ hle => ⟨Q, hQ, hle,
        (hT Q Q hQ hQ).mp ((hp Q hQ hle).relativeCR_inf hG)⟩)
    · intro P Q hp hPQ
      obtain ⟨S, hs, hle, ht⟩ := (h _).mp (hPQ.relativeCR_inf hG) P hp inf_le_left
      have hc := (hT P S hp hs).mpr ht
      obtain ⟨c, he⟩ := ((hF P hp).relativeCR_inf_iff_exists_cocharacter hG (hF S hs)).mp hc
      exact ⟨S, hs, hPQ.inf_eq_of_isRLevi hG hle ⟨_, he⟩⟩
  · rintro ⟨h, hmeet⟩ H
    rw [((subfamily_partner_forall_iff hG hF).mpr h) H]
    constructor
    · intro hc P hp hle
      obtain ⟨Q, hPQ, hq⟩ := hc P hp hle
      obtain ⟨S, hs, he⟩ := hmeet P Q hp hPQ
      exact ⟨S, hs, (le_inf hle hq).trans (he.ge.trans inf_le_right),
        (hT P S hp hs).mp (he.symm ▸ hPQ.relativeCR_inf hG)⟩
    · intro ht P hp hle
      obtain ⟨Q, hq, hQ, ht⟩ := ht P hp hle
      obtain ⟨S, hs, hi⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp
        ((hT P Q hp hq).mpr ht) P (hF P hp) inf_le_left
      exact ⟨S, hs, (le_inf hle hQ).trans hi⟩

/-- For arbitrary K the intersection must contain a maximal torus of K°
as well as being an ambient Levi. -/
theorem subfamily_torus_test_forall_iff [Algebra.FiniteType k A] (hG : IsReductive k (Spec[k] A))
    (hF : ∀ P, F P → IsRelativeRParabolic k A K P) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, F P → H ≤ P → ∃ Q, F Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) ∧
        ContainsMaxTorusOf k A K (P ⊓ Q)) ↔
    (∀ P, IsMaximalRelativeNonLevi k A K P → F P) ∧
      ∀ P Q, F P → IsRelativeParabolicPartner k A K P Q → ∃ S, F S ∧ P ⊓ S = P ⊓ Q :=
  subfamily_intersection_forall_iff hG hF
    (T := fun L => IsRLevi k A L ∧ ContainsMaxTorusOf k A K L)
    (fun P Q hp hq => (hF P hp).relativeCR_inf_iff_levi_and_maxTorus hG (hF Q hq))

/-- Modified maximal test for arbitrary closed K in a possibly disconnected G. -/
theorem isRelativelyGCompletelyReducible_iff_maximalNonLevi_torus_test [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) {H : Subgroup (Points (Spec[k] A) (baseSpec k))} :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeNonLevi k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeNonLevi k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) ∧
          ContainsMaxTorusOf k A K (P ⊓ Q) :=
  (subfamily_torus_test_forall_iff hG (F := IsMaximalRelativeNonLevi k A K)
    (fun _ h => h.prop.1)).mpr ⟨fun _ h => h,
      fun _ _ hp h => ⟨_, h.isMaximalNonLevi hG hp, rfl⟩⟩ H

/-- With the ambient R-Levi test it suffices to recover the signed
intersection by another member of the subfamily. This is also necessary
by taking H equal to the intersection. -/
theorem subfamily_test_forall_iff (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hF : ∀ P, F P → IsRelativeRParabolic k A K P) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, F P → H ≤ P → ∃ Q, F Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q)) ↔
    (∀ P, IsMaximalRelativeNonLevi k A K P → F P) ∧
      ∀ P Q, F P → IsRelativeParabolicPartner k A K P Q → ∃ S, F S ∧ P ⊓ S = P ⊓ Q :=
  subfamily_intersection_forall_iff hG hF (T := IsRLevi k A)
    (fun P Q hp hq => (hF P hp).relativeCR_inf_iff_isRLevi hG hK (hF Q hq))

/-- An inclusion missed by ordinary maximality supplies its own witness
to failure. All maximal proper overgroups are their own signed partners. -/
theorem IsMaximalRelativeNonLevi.counterexample_of_not_maximal
    (hG : IsReductive k (Spec[k] A)) (hP : IsMaximalRelativeNonLevi k A K P)
    (hn : ¬ IsMaximalRelativeRParabolic k A K P) :
    (∀ Q, IsMaximalRelativeRParabolic k A K Q → P ≤ Q →
      IsRelativeParabolicPartner k A K Q Q) ∧
    ¬ IsRelativelyGCompletelyReducible k A K P :=
  hP.counterexample_of_missing hG (fun _ h => h.prop.1) hn

/-- Exact obstruction to using only maximal proper members.
The acting subgroup can be any closed subgroup scheme. -/
theorem maximal_partner_forall_iff (hG : IsReductive k (Spec[k] A)) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
    ∀ P, IsMaximalRelativeNonLevi k A K P → IsMaximalRelativeRParabolic k A K P :=
  subfamily_partner_forall_iff hG fun _ h => h.prop.1

/-- Exact condition for Theorem 1.2(i) ↔ (ii) to hold for every H
with the original family and an ambient R-Levi intersection. -/
theorem maximal_test_forall_iff (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    (∀ H, IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q)) ↔
    ∀ P, IsMaximalRelativeNonLevi k A K P → IsMaximalRelativeRParabolic k A K P := by
  rw [← maximal_partner_forall_iff hG]
  exact forall_congr' fun _ => iff_congr Iff.rfl <| forall_congr' fun _ =>
    forall_congr' fun hp => forall_congr' fun h => (hp.exists_partner_iff hG hK h).symm

end AlgebraicGeometry.GroupScheme
