import Papers.OnRelativeCompleteReducibility.Parabolics.LeviInterval

/-!
# Reduction to a minimal allowed Levi

Minimal Levis containing H exist by Noetherianity. In any such Levi,
relative irreducibility is equivalent to relative complete reducibility
there. Descent and ascent then give the reduction in Proposition 3.17(ii)
of Bate–Martin–Röhrle–Tange. Here K denotes the acting subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H L : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- An ambient Levi given by a cocharacter of K. -/
def IsRelativeRLevi (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (L : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier, L = dynamicLevi R A (K.cocharacter R c)

/-- Minimal among the allowed Levi point groups containing H. -/
def IsMinimalRelativeLevi (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (H L : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  Minimal (fun M => IsRelativeRLevi R A K M ∧ H ≤ M) L

theorem IsRelativeRLevi.exists_minimal [IsNoetherianRing A]
    (hl : IsRelativeRLevi R A K L) (h : H ≤ L) :
    ∃ M, IsMinimalRelativeLevi R A K H M ∧ M ≤ L := by
  let D := {M | IsRelativeRLevi R A K M ∧ H ≤ M ∧ M ≤ L}
  have he : ∃ M, Minimal (· ∈ D) M := by
    refine exists_minimal_of_closed_points (fun M hm => ?_) ⟨L, hl, h, le_rfl⟩
    obtain ⟨c, rfl⟩ := hm.1
    refine ⟨dynamicLeviIdeal R A (K.cocharacter R c), fun g => ?_⟩
    rw [killsIdeal_levi_iff, mem_dynamicLevi_mapMulEquiv_iff]
  obtain ⟨M, hm⟩ := he
  exact ⟨M, ⟨⟨hm.prop.1, hm.prop.2.1⟩, fun _ hx hle =>
    hm.2 ⟨hx.1, hx.2, hle.trans hm.prop.2.2⟩ hle⟩, hm.prop.2.2⟩

theorem exists_minimal_relative_levi [IsNoetherianRing A] :
    ∃ c : Cocharacter R K.carrier, IsMinimalRelativeLevi R A K H (dynamicLevi R A (K.cocharacter R c)) := by
  have ht : IsRelativeRLevi R A K ⊤ := by
    refine ⟨trivialCocharacter R K.carrier, ?_⟩
    rw [K.cocharacter_trivial, dynamicLevi_trivial]
  obtain ⟨M, hm, -⟩ := ht.exists_minimal (show H ≤ ⊤ from le_top)
  obtain ⟨c, rfl⟩ := hm.1.1
  exact ⟨c, hm⟩

end General

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Over any infinite field, an irreducible witness already gives a
minimal allowed Levi containing H. -/
theorem IsRelativelyIrreducibleInLevi.minimal [Infinite k]
    {c : Cocharacter k K.carrier} (hi : IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c))
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsMinimalRelativeLevi k A K H (dynamicLevi k A (K.cocharacter k c)) := by
  refine ⟨⟨⟨c, rfl⟩, hc⟩, ?_⟩
  rintro M ⟨⟨d, rfl⟩, hd⟩ hle
  have hf : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) :=
    cocharFactorsThrough_dynamicLevi_of_le hle ((cocharFactorsThrough_iff_eval_of_infinite _ _).mpr
      (fun t => (killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval _ t)))
  have hr := (isRelativelyIrreducibleInLevi_iff _ hc).mp hi
  obtain ⟨hp, hn⟩ := (le_dynamicLevi_iff _).mp hd
  refine (le_dynamicLevi_iff _).mpr ⟨hr d hf hp, ?_⟩
  rw [← K.cocharacter_neg]
  apply hr d.neg
  · rw [K.cocharacter_neg]
    exact CocharFactorsThrough.neg _ hf
  · rwa [K.cocharacter_neg]

variable [IsAlgClosed k]

/-- Minimality removes the possibility of a proper allowed Levi in L(c)
containing H, even when G and K are nonreductive. -/
theorem IsMinimalRelativeLevi.inLevi_iff_irreducible [Algebra.FiniteType k A]
    {c : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeLevi k A K H (dynamicLevi k A (K.cocharacter k c))) :
    IsRelativelyCompletelyReducibleInLevi k A K H (K.cocharacter k c) ↔
      IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) := by
  have hc := hm.1.2
  refine ⟨fun h => ?_, fun hi => IsRelativelyGIrreducible.isRelativelyGCompletelyReducible hi⟩
  rw [isRelativelyIrreducibleInLevi_iff _ hc]
  intro d hd hh
  obtain ⟨e, he, hp, hl⟩ := (isRelativelyCompletelyReducibleInLevi_iff _ hc).mp h d hd hh
  obtain ⟨m, hf⟩ := exists_relative_cocharacter_nsmul_add c e he
  obtain ⟨f, -, -, hL⟩ := hf m le_rfl
  have hle : dynamicLevi k A (K.cocharacter k c) ≤
      dynamicLevi k A (K.cocharacter k c) ⊓ dynamicLevi k A (K.cocharacter k e) :=
    hm.2 ⟨⟨f, hL.symm⟩, le_inf hc hl⟩ inf_le_left
  exact (le_inf (hle.trans (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _)))
    le_rfl).trans (hp.ge.trans inf_le_left)

/-- Reduction in Bate–Martin–Röhrle–Tange 3.17(ii) for any given
minimal allowed Levi. Neither reductive group has to be connected. -/
theorem IsMinimalRelativeLevi.relativeCR_iff_irreducibleInLevi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    {c : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeLevi k A K H (dynamicLevi k A (K.cocharacter k c))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  exact (isRelativelyGCompletelyReducible_iff_inLevi hG hK c hm.1.2).trans hm.inLevi_iff_irreducible

end AlgebraicGeometry.GroupScheme
