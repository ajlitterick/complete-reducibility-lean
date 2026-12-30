import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.MinimalLevi
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.CentralizerIn
import AlgGroups.Structure.Tori.TorusGeneration

/-!
# Centralisers of maximal tori and minimal allowed Levis

For any closed K and any H, the minimal Levis from K containing H
are exactly the centralisers in G of maximal tori of C_K(H).
No reductivity or connectedness is needed for this assertion about
the order of Levi point groups.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {k A : Type u} [Field k] [Infinite k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Passing to C_K(H) encodes containment of H. -/
theorem isRelativeRLevi_centralizerOfPoints_iff :
    IsRelativeRLevi k A (K.centralizerOfPoints H) L ↔ IsRelativeRLevi k A K L ∧ H ≤ L := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨⟨d, hd⟩, h⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mp ⟨c, rfl⟩
    exact ⟨⟨d, by rw [hd]⟩, h⟩
  · rintro ⟨⟨c, rfl⟩, h⟩
    obtain ⟨d, hd⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mpr ⟨⟨c, rfl⟩, h⟩
    exact ⟨d, by rw [hd]⟩

end General

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L T : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- T is the image in G(k) of the points of a maximal torus of K°.
Use the preimage ideal in A, as for `ContainsMaxTorusOf`. -/
def IsMaxTorusOf (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (K : ClosedSubgroupScheme (Spec[k] A))
    (T : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  ∃ I : Ideal (A ⧸ K.identityComponentIdeal k A), IsMaxTorusIdeal k _ I ∧
    ∀ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ T ↔ KillsIdeal k A
      (I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))) g

theorem containsMaxTorusOf_iff_exists_maxTorus :
    ContainsMaxTorusOf k A K H ↔ ∃ T, IsMaxTorusOf k A K T ∧ T ≤ H := by
  constructor
  · rintro ⟨I, hI, h⟩
    let J := I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))
    have := (hI.toIsTorusIdeal.comap_mk _).isHopfIdeal
    refine ⟨(ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k),
      ⟨I, hI, fun g => mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g⟩, ?_⟩
    intro x hx
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    exact h g ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mp hx)
  · rintro ⟨T, ⟨I, hI, he⟩, h⟩
    exact ⟨I, hI, fun g hg => h ((he g).mpr hg)⟩

theorem IsMaxTorusOf.le (ht : IsMaxTorusOf k A K T) :
    T ≤ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨I, -, he⟩ := ht
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  apply ClosedSubgroupScheme.pointsSubgroup_mono (K.identityComponent_le k A) _
  refine (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (K.identityComponentIdeal k A) g).mpr ?_
  exact fun a ha => (he g).mp hx a (show Ideal.Quotient.mk _ a ∈ I by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _)

/-- In an allowed Levi containing a maximal torus T of K°, the
defining cocharacter already has image in T. -/
theorem IsMaxTorusOf.eval_mem_of_le (ht : IsMaxTorusOf k A K T)
    (c : Cocharacter k K.carrier) (h : T ≤ dynamicLevi k A (K.cocharacter k c)) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k c) t) ∈ T := by
  obtain ⟨I, hI, he⟩ := ht
  let J := K.identityComponentIdeal k A
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have ht' := hI.toIsTorusIdeal.comap_mk J
  have := ht'.isDomain
  have hc := cocharFactorsThrough_identityComponentIdeal K c
  have hl : dynamicLeviIdeal k A (K.cocharacter k c) ≤ I.comap (Ideal.Quotient.mk J) :=
    le_of_forall_killsIdeal _ _ fun g hg => (killsIdeal_levi_iff_mem _ _).mpr (h ((he g).mpr hg))
  have hle := Ideal.map_le_iff_le_comap.mpr hl
  rw [map_mk_dynamicLeviIdeal J _ hc] at hle
  have hf := cocharFactorsThrough_of_dynamicLeviIdeal_le _ hI hle
  apply (he _).mpr
  refine (cocharFactorsThrough_iff_forall_cocharEval _ _).mp ?_ t
  intro a ha
  rw [← cocharAlg_cocharRestrict J _ hc]
  exact hf _ ha

/-- The centraliser is the least allowed Levi containing T. -/
theorem IsMaxTorusOf.centralizer_le (ht : IsMaxTorusOf k A K T)
    (hl : IsRelativeRLevi k A K L) (h : T ≤ L) : Subgroup.centralizer (T : Set _) ≤ L := by
  obtain ⟨c, rfl⟩ := hl
  have he := ht.eval_mem_of_le c h
  rw [dynamicLevi_eq_centralizer]
  exact Subgroup.centralizer_le (Set.range_subset_iff.mpr he)

/-- A minimal Levi containing H lies in every allowed Levi over H
defined by a cocharacter commuting with its representative. -/
theorem IsMinimalRelativeLevi.le_of_commute {c d : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeLevi k A K H (dynamicLevi k A (K.cocharacter k c)))
    (hd : H ≤ dynamicLevi k A (K.cocharacter k d))
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    dynamicLevi k A (K.cocharacter k c) ≤ dynamicLevi k A (K.cocharacter k d) := by
  obtain ⟨m, hf⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, -, -, he⟩ := hf m le_rfl
  exact (hm.2 ⟨⟨e, he.symm⟩, le_inf hm.1.2 hd⟩ inf_le_left).trans inf_le_right

/-- Any torus has a cocharacter giving its full ambient centraliser
on points. Take a minimal Levi among cocharacters of the torus.
It lies in all the others since the cocharacters commute. -/
theorem IsTorusIdeal.exists_cocharacter_centralizer {I : Ideal A} (ht : IsTorusIdeal k A I) :
    let := ht.isHopfIdeal
    ∃ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c ∧
      Subgroup.centralizer ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
        (baseSpec k) : Set _) = dynamicLevi k A c := by
  have := ht.isHopfIdeal
  let S := ClosedSubgroupScheme.ofHopfIdeal k A I
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c, hm⟩ := exists_minimal_relative_levi (K := S) (H := ⊥)
  have hc := cocharFactorsThrough_of_le S I le_rfl c
  refine ⟨S.cocharacter k c, hc, le_antisymm ?_ ?_⟩
  · rw [dynamicLevi_eq_centralizer]
    exact Subgroup.centralizer_le (Set.range_subset_iff.mpr (mapMulEquiv_cocharEval_mem S c))
  · rw [Subgroup.le_centralizer_iff, torus_points_le_iff_cocharEval I ht.isTorus]
    intro d hd
    obtain ⟨e, rfl⟩ := S.exists_cocharacter_of_eval_mem d fun t =>
      (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
        ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd t)
    exact (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mp (hm.le_of_commute bot_le
      (fun a ha => hd a (dynamicLeviIdeal_le_of_cocharFactorsThrough ht hc ha)))

/-- If a torus has its points in K, then its ambient centraliser
is an allowed Levi. -/
theorem IsTorusIdeal.centralizer_isRelativeRLevi {I : Ideal A} [I.IsHopfIdeal k]
    (ht : IsTorusIdeal k A I)
    (h : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      K.pointsSubgroup (baseSpec k)) :
    IsRelativeRLevi k A K (Subgroup.centralizer
      ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) : Set _)) := by
  obtain ⟨c, hc, he⟩ := ht.exists_cocharacter_centralizer
  obtain ⟨d, hd⟩ := K.exists_cocharacter_of_eval_mem c fun t =>
    h ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hc t))
  exact ⟨d, by rw [hd, he]⟩

/-- The centraliser of a maximal torus of K° is an allowed Levi. -/
theorem IsMaxTorusOf.centralizer_isRelativeRLevi (ht : IsMaxTorusOf k A K T) :
    IsRelativeRLevi k A K (Subgroup.centralizer (T : Set _)) := by
  have h := ht.le
  obtain ⟨I, hI, he⟩ := ht
  let J := I.comap (Ideal.Quotient.mk (K.identityComponentIdeal k A))
  have ht' : IsTorusIdeal k A J := hI.toIsTorusIdeal.comap_mk _
  have := ht'.isHopfIdeal
  have heq : T = (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) := by
    ext x
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    exact (he g).trans (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).symm
  rw [heq] at h ⊢
  exact ht'.centralizer_isRelativeRLevi h

/-- Minimal allowed Levis are precisely the centralisers of the
maximal tori of C_K(H), without a reductivity assumption on G or K. -/
theorem isMinimalRelativeLevi_iff_centralizer_maxTorus :
    IsMinimalRelativeLevi k A K H L ↔
      ∃ T, IsMaxTorusOf k A (K.centralizerOfPoints H) T ∧ L = Subgroup.centralizer (T : Set _) := by
  constructor
  · intro hm
    have hl := isRelativeRLevi_centralizerOfPoints_iff.mpr hm.1
    obtain ⟨T, ht, htl⟩ := containsMaxTorusOf_iff_exists_maxTorus.mp
      (show ContainsMaxTorusOf k A (K.centralizerOfPoints H) L from by
        obtain ⟨c, rfl⟩ := hl
        exact containsMaxTorusOf_dynamicLevi c)
    have h := ht.centralizer_le hl htl
    exact ⟨T, ht, le_antisymm (hm.2
      (isRelativeRLevi_centralizerOfPoints_iff.mp ht.centralizer_isRelativeRLevi) h) h⟩
  · rintro ⟨T, ht, rfl⟩
    refine ⟨isRelativeRLevi_centralizerOfPoints_iff.mp ht.centralizer_isRelativeRLevi, ?_⟩
    intro M hm h
    have hl := isRelativeRLevi_centralizerOfPoints_iff.mpr hm
    refine ht.centralizer_le hl ?_
    obtain ⟨d, rfl⟩ := hl
    apply (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mpr
    exact fun t => h ((killsIdeal_levi_iff_mem _ _).mp
      ((killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval _ t)))

end AlgebraicGeometry.GroupScheme
