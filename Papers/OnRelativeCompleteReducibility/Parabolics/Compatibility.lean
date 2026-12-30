import AlgGroups.Structure.Borel.BorelUnipotent
import Papers.OnRelativeCompleteReducibility.Opposition.LeviMeets

/-!
# Intersections with arbitrary closed acting subgroup

Inside a reductive G the condition U(c) ≤ Q puts c itself inside Q.
Thus an allowed Q has a representative commuting with the prescribed c.
For arbitrary families pairwise compatibility suffices, and an ambient
parabolic lower bound already makes the intersection allowed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}

/-- An ambient conjugator in P(c) puts c inside Q. Its Levi factor
centralises c, and its unipotent factor already lies in Q. -/
theorem IsRParabolic.cocharEval_mem_of_unipotent_le (hG : IsReductive k (Spec[k] A))
    (hQ : IsRParabolic k A Q) (c : Cocharacter k (Spec[k] A))
    (hu : dynamicUnipotent k A c ≤ Q) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q := by
  obtain ⟨d, rfl⟩ := hQ
  obtain ⟨p, hp, hq⟩ := exists_cocharConj_mem_parSubgroup hG c d
  have hp' := (mem_dynamicParabolic_mapMulEquiv_iff k A c p).mpr hp
  obtain ⟨⟨l, v⟩, he, -⟩ := dynamicParabolic_decomp k A c
    ((dynamicParabolic k A c).inv_mem hp')
  change (Spec.mapMulEquiv p)⁻¹ = l.val * v.val at he
  have hq' := (mem_dynamicParabolic_mapMulEquiv_iff k A d _).mpr (hq t)
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv] at hq'
  have hl := (dynamicLevi_eq_centralizer c).le l.property
  have hx := Subgroup.mem_centralizer_iff.mp hl _ ⟨t, rfl⟩
  let x := Spec.mapMulEquiv (cocharEval (k := k) c t)
  have hcon : Spec.mapMulEquiv p * x * (Spec.mapMulEquiv p)⁻¹ = v.val⁻¹ * x * v.val := by
    calc
      _ = (l.val * v.val)⁻¹ * x * (l.val * v.val) := by rw [← he, inv_inv]
      _ = v.val⁻¹ * (l.val⁻¹ * (x * l.val)) * v.val := by rw [mul_inv_rev]; group
      _ = _ := by dsimp only [x]; rw [hx, inv_mul_cancel_left]
  rw [hcon] at hq'
  have hv := hu v.property
  have hm := mul_mem (mul_mem hv hq') (inv_mem hv)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hm

/-- No choice of a common torus in K is needed in advance. -/
theorem IsRelativeRParabolic.inf_iff_unipotent_le (hG : IsReductive k (Spec[k] A))
    (hQ : IsRelativeRParabolic k A K Q) (c : Cocharacter k K.carrier) :
    IsRelativeRParabolic k A K (dynamicParabolic k A (K.cocharacter k c) ⊓ Q) ↔
      dynamicUnipotent k A (K.cocharacter k c) ≤ Q := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h
    obtain ⟨d, he⟩ := h.isRParabolic
    exact (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ d
      (he.ge.trans inf_le_left)).trans (he.ge.trans inf_le_right)
  · intro hu
    obtain ⟨d, rfl, hd⟩ := hQ.exists_cocharacter_in_levi_of_mem
      (hQ.isRParabolic.cocharEval_mem_of_unipotent_le hG _ hu)
    exact isRelativeRParabolic_inf_of_unipotent_le c d hd hu

/-- For two allowed members any ambient parabolic lower bound suffices. -/
theorem IsRelativeRParabolic.inf_of_ambient_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    {S : Subgroup (Points (Spec[k] A) (baseSpec k))} (hS : IsRParabolic k A S)
    (hp : S ≤ P) (hq : S ≤ Q) : IsRelativeRParabolic k A K (P ⊓ Q) := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨d, rfl⟩ := hS
  exact (hQ.inf_iff_unipotent_le hG c).mpr
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ d hp).trans hq)

/-- Pairwise compatibility suffices for arbitrary intersections,
including the empty family. The pair tests are purely ambient. -/
theorem isRelativeRParabolic_sInf_iff_pairwise (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    IsRelativeRParabolic k A K (sInf D) ↔
      ∀ P ∈ D, ∀ Q ∈ D, IsRParabolic k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  constructor
  · intro h P hp Q hq
    exact ((hD P hp).inf_of_ambient_le hG (hD Q hq) h.isRParabolic (sInf_le hp)
      (sInf_le hq)).isRParabolic
  · intro h
    refine sInf_induction_of_isRParabolic (k := k) (fun P hp => (hD P hp).isRParabolic)
      _ top_isRelativeRParabolic fun P hp S hs ih => ?_
    obtain ⟨c, rfl⟩ := hD P hp
    apply (ih.inf_iff_unipotent_le hG c).mpr
    refine le_trans (le_sInf fun Q hq => ?_) hs
    obtain ⟨d, he⟩ := h _ hp Q hq
    exact (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ d
      (he.ge.trans inf_le_left)).trans (he.ge.trans inf_le_right)

/-- Having any ambient R-parabolic as a lower bound is necessary and
sufficient to make the intersection allowed. -/
theorem isRelativeRParabolic_sInf_iff_exists_ambient_le (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    IsRelativeRParabolic k A K (sInf D) ↔ ∃ S, IsRParabolic k A S ∧ S ≤ sInf D := by
  refine ⟨fun h => ⟨_, h.isRParabolic, le_rfl⟩, ?_⟩
  rintro ⟨S, hS, hs⟩
  exact (isRelativeRParabolic_sInf_iff_pairwise hG hD).mpr fun P hp Q hq =>
    ((hD P hp).inf_of_ambient_le hG (hD Q hq) hS
      (hs.trans (sInf_le hp)) (hs.trans (sInf_le hq))).isRParabolic

/-- An ambient parabolic presented as an intersection of allowed
parabolics is automatically allowed. -/
theorem isRelativeRParabolic_sInf_iff_isRParabolic (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    IsRelativeRParabolic k A K (sInf D) ↔ IsRParabolic k A (sInf D) :=
  ⟨fun h => h.isRParabolic, fun h =>
    (isRelativeRParabolic_sInf_iff_exists_ambient_le hG hD).mpr ⟨_, h, le_rfl⟩⟩

/-- A common Borel suffices for an arbitrary family, without assuming
that the given representatives commute. -/
theorem isRelativeRParabolic_sInf_of_borel (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P)
    {B : Ideal A} (hB : IsBorelIdeal k A B)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A B g → Spec.mapMulEquiv g ∈ sInf D) :
    IsRelativeRParabolic k A K (sInf D) := by
  apply (isRelativeRParabolic_sInf_iff_pairwise hG hD).mpr
  intro P hp Q hq
  obtain ⟨c, rfl⟩ := hD P hp
  apply IsRelativeRParabolic.isRParabolic (K := K)
  apply ((hD Q hq).inf_iff_unipotent_le hG c).mpr
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  exact sInf_le hq (h _ (hB.kills_of_mem_dynamicUnipotent hG _
    (fun z hz => sInf_le hp (h z hz)) hx))

/-- Levi witnesses for H can be combined for any pairwise compatible
family. No common allowed lower bound needs to be supplied. -/
theorem HasRelativeLeviContaining.sInf_iff_pairwise (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, HasRelativeLeviContaining k A K P H) :
    HasRelativeLeviContaining k A K (sInf D) H ↔
      ∀ P ∈ D, ∀ Q ∈ D, IsRParabolic k A (P ⊓ Q) := by
  have he := isRelativeRParabolic_sInf_iff_pairwise hG (fun P hp => (hD P hp).isRelativeRParabolic)
  exact ⟨fun h => he.mp h.isRelativeRParabolic, fun h =>
    HasRelativeLeviContaining.sInf_of_le hG (he.mpr h) fun P hp => ⟨hD P hp, sInf_le hp⟩⟩

/-- A common Borel is equivalent to an allowed intersection. -/
theorem isRelativeRParabolic_sInf_iff_borel (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    IsRelativeRParabolic k A K (sInf D) ↔
      ∃ B : Ideal A, IsBorelIdeal k A B ∧ ∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A B g → Spec.mapMulEquiv g ∈ sInf D := by
  refine ⟨fun h => ?_, fun ⟨_, hb, h⟩ => isRelativeRParabolic_sInf_of_borel hG hD hb h⟩
  obtain ⟨c, he⟩ := h.isRParabolic
  obtain ⟨B, hb, hp⟩ := exists_borel_in_dynamicParabolic hG c
  rw [he]
  exact ⟨B, hb, fun g hg => (killsIdeal_parabolic_iff_mem c g).mp fun a ha => hg a (hp ha)⟩

/-- Any family of ambient R-parabolics has a common Borel if
each pair has one, including in disconnected reductive groups. -/
theorem exists_common_borel_iff_pairwise (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRParabolic k A P) :
    (∃ B : Ideal A, IsBorelIdeal k A B ∧ ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A B g → Spec.mapMulEquiv g ∈ sInf D) ↔
    ∀ P ∈ D, ∀ Q ∈ D, ∃ B : Ideal A, IsBorelIdeal k A B ∧
      ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A B g → Spec.mapMulEquiv g ∈ P ⊓ Q := by
  constructor
  · rintro ⟨B, hb, h⟩ P hp Q hq
    exact ⟨B, hb, fun g hg => le_inf (sInf_le hp) (sInf_le hq) (h g hg)⟩
  · intro h
    have hd := fun P hp => isRelativeRParabolic_top_iff.mpr (hD P hp)
    apply (isRelativeRParabolic_sInf_iff_borel hG hd).mp
    apply (isRelativeRParabolic_sInf_iff_pairwise hG hd).mpr
    intro P hp Q hq
    have h' : ∀ R ∈ ({P, Q} : Set _), IsRelativeRParabolic k A (ClosedSubgroupScheme.top _) R :=
      fun R hr => hd R (Set.insert_subset hp (Set.singleton_subset_iff.mpr hq) hr)
    have he := isRelativeRParabolic_sInf_iff_borel hG h'
    rw [sInf_insert, csInf_singleton] at he
    exact (he.mpr (h P hp Q hq)).isRParabolic

end AlgebraicGeometry.GroupScheme
