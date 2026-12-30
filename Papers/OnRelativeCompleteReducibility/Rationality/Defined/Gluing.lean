import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Meets

/-! # Least rational enlargements and defined Levi witnesses -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

variable (F K P) in
/-- The intersection of all rational-cocharacter overgroups. -/
noncomputable def rationalHull : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) :=
  sInf {Q | IsRationalParabolic F K Q ∧ P ≤ Q}

omit [IsAlgClosed k] [Algebra.FiniteType F A₀] in
theorem le_rationalHull : P ≤ rationalHull F K P := le_sInf fun _ h => h.2

omit [IsAlgClosed k] [Algebra.FiniteType F A₀] in
theorem rationalHull_le_iff (hq : IsRationalParabolic F K Q) :
    rationalHull F K P ≤ Q ↔ P ≤ Q :=
  ⟨le_rationalHull.trans, fun h => sInf_le (show Q ∈ {T | IsRationalParabolic F K T ∧ P ≤ T} from
    ⟨hq, h⟩)⟩

/-- The least rational enlargement exists and adds only components. -/
theorem IsDefinedParabolic.rationalHull_spec (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hp : IsDefinedParabolic F K P) :
    IsRationalParabolic F K (rationalHull F K P) ∧ ComponentExtension k (k ⊗[F] A₀) P (rationalHull F K P) := by
  obtain ⟨Q, hq, he⟩ := hp.extend hG hK
  have hw : RationalWitness F K (rationalHull F K P) ⊥ :=
    RationalWitness.sInf_of_defined_le hG hK hp (D := {T | IsRationalParabolic F K T ∧ P ≤ T})
      fun _ h => ⟨h.1.witness_bot, h.2⟩
  exact ⟨hw.parabolic, le_rationalHull, (inf_le_inf_right _
    ((rationalHull_le_iff hq).mpr he.1)).trans he.2⟩

theorem definedWitness_iff_hull (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hp : IsDefinedParabolic F K P)
    (hh : H ≤ P) :
    DefinedWitness F K P H ↔ RationalWitness F K (rationalHull F K P) H := by
  obtain ⟨hq, he⟩ := hp.rationalHull_spec hG hK
  exact ⟨fun h => h.extend hG hq he.1, fun h => h.restrict_defined hG hp he hh⟩

/-- Gluing in the defined family. Enlarge all members first, then
descend from their intersection, which still adds only components.
This does not presume that rationalHull preserves arbitrary meets. -/
theorem DefinedWitness.of_sInf (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hp : IsDefinedParabolic F K P)
    {D : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))} (he : P = sInf D)
    (hD : ∀ Q ∈ D, IsDefinedParabolic F K Q ∧ DefinedWitness F K Q H) :
    DefinedWitness F K P H := by
  let S := rationalHull F K '' D
  have hs : ∀ T ∈ S, RationalWitness F K T H ∧ P ≤ T := by
    rintro _ ⟨Q, hq, rfl⟩
    obtain ⟨hr, hx⟩ := (hD Q hq).1.rationalHull_spec hG hK
    exact ⟨(hD Q hq).2.extend hG hr hx.1, he.le.trans ((sInf_le hq).trans hx.1)⟩
  have hw := RationalWitness.sInf_of_defined_le hG hK hp hs
  refine hw.restrict_defined hG hp ⟨le_sInf (fun _ h => (hs _ h).2), ?_⟩ ?_
  · apply le_trans _ he.ge
    apply le_sInf
    intro Q hq
    have hle : sInf S ≤ rationalHull F K Q := sInf_le (Set.mem_image_of_mem _ hq)
    exact (inf_le_inf_right _ hle).trans ((hD Q hq).1.rationalHull_spec hG hK).2.2
  · apply le_trans _ he.ge
    apply le_sInf
    intro Q hq
    obtain ⟨a, rfl, -, hl⟩ := (hD Q hq).2
    exact hl.trans (dynamicLevi_le_dynamicParabolic _ _ _)

end AlgebraicGeometry.GroupScheme
