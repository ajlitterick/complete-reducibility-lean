import AlgGroups.Structure.Borel.ConjugateUnion

/-! # The point at infinity lies in the closure of the affine chart -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine

variable {k : Type u} [Field k]
local notation "V" => Fin 2 → k
local notation "Pt" => WithConv (GaHopf k →ₐ[k] k)

variable (k) in
/-- The k-rational locus with the subspace topology from Proj. -/
def rationalLocus : Set (projSpace k 1) :=
  {p | ∃ x : Spec ↧k ⟶ projSpace k 1, x ≫ projSpaceToSpec k 1 = 𝟙 _ ∧
    x (IsLocalRing.closedPoint k) = p}

theorem point_rational (v : V) (hv : v ≠ 0) :
    (projPoint k 1 v hv) (IsLocalRing.closedPoint k) ∈ rationalLocus k := by
  refine ⟨_,?_,rfl⟩
  rw [projPoint,projSpaceMorOfVec_toSpec]
  exact Spec.map_id _

variable (k) in
/-- The point [1:0]. -/
noncomputable def infinity : projSpace k 1 :=
  (projPoint k 1 ![1,0] (by intro h; simpa using congrFun h 0)) (IsLocalRing.closedPoint k)

/-- The point [t:1]. -/
noncomputable def affine (t : k) : projSpace k 1 :=
  (projPoint k 1 ![t,1] (by intro h; simpa using congrFun h 1)) (IsLocalRing.closedPoint k)

private theorem unit_chart {R : Type u} [CommRing R] (a : R) :
    Ideal.span (Set.range ![1,a]) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0,rfl⟩

variable (k) in
private noncomputable def chart : Spec ↧(GaHopf k) ⟶ projSpace k 1 :=
  projSpaceMorOfVec (k := k) ![1,GaHopf.X k] (unit_chart _)

private theorem chart_point (g : Pt) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ chart k =
      projPoint k 1 ![1,g.ofConv (GaHopf.X k)] (by intro h; simpa using congrFun h 0) := by
  have he : (fun i => g.ofConv (![1,GaHopf.X k] i)) = ![1,g.ofConv (GaHopf.X k)] := by
    ext i
    fin_cases i <;> simp
  have hu : Ideal.span (Set.range fun i => g.ofConv (![1,GaHopf.X k] i)) = ⊤ := by
    rw [he]
    exact unit_chart _
  rw [chart,specMap_comp_projSpaceMorOfVec g.ofConv _ _ hu,projPoint]
  congr 1

private theorem chart_nonzero (x : k) (hx : x ≠ 0) :
    (projPoint k 1 ![1,x] (by intro h; simpa using congrFun h 0)) (IsLocalRing.closedPoint k) =
    affine x⁻¹ := by
  rw [affine,projPoint_base_eq_iff]
  refine ⟨Units.mk0 x hx,?_⟩
  ext i
  fin_cases i <;> simp [mul_inv_cancel₀ hx]

/-- Pull a closed set containing the affine chart back along u ↦ [1:u].
Its defining equations vanish for all nonzero u, hence also at zero. -/
theorem infinity_mem [IsAlgClosed k] (Z : Set (projSpace k 1))
    (hc : IsClosed Z) (hz : ∀ t : k, affine t ∈ Z) : infinity k ∈ Z := by
  have : Algebra.FiniteType k (GaHopf k) := by
    change Algebra.FiniteType k (Polynomial k)
    infer_instance
  have : IsDomain (GaHopf k) := by
    change IsDomain (Polynomial k)
    infer_instance
  let W : Set (PrimeSpectrum (GaHopf k)) := (chart k).base ⁻¹' Z
  have hw : IsClosed W := hc.preimage (chart k).base.hom.continuous
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus W).mp hw
  have hmem (g : Pt) (hg : g.ofConv (GaHopf.X k) ≠ 0) :
      PrimeSpectrum.comap g.ofConv.toRingHom (IsLocalRing.closedPoint k) ∈ W := by
    change (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ chart k)
      (IsLocalRing.closedPoint k) ∈ Z
    rw [chart_point,chart_nonzero _ hg]
    exact hz _
  have hz' (a : GaHopf k) (ha : a ∈ s) : a = 0 := by
    have hp : GaHopf.X k * a = 0 := by
      apply IsNilpotent.eq_zero
      apply isNilpotent_of_forall_algHom_eq_zero (k := k)
      intro φ
      let g := toConv φ
      change g.ofConv (GaHopf.X k * a) = 0
      rw [map_mul]
      by_cases hg : g.ofConv (GaHopf.X k) = 0
      · rw [hg,zero_mul]
      have h := hmem g hg
      rw [hs,PrimeSpectrum.mem_zeroLocus] at h
      have he : g.ofConv a ∈ (IsLocalRing.closedPoint k).asIdeal := h ha
      have hbot : (IsLocalRing.closedPoint k).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint k).isPrime.ne_top
      rw [hbot] at he
      rw [Ideal.mem_bot.mp he,mul_zero]
    exact (mul_eq_zero.mp hp).resolve_left (show GaHopf.X k ≠ 0 from Polynomial.X_ne_zero)
  let g := toConv (GaHopf.aeval k (0 : k))
  have h0 : PrimeSpectrum.comap g.ofConv.toRingHom (IsLocalRing.closedPoint k) ∈ W := by
    rw [hs,PrimeSpectrum.mem_zeroLocus]
    intro a ha
    rw [hz' _ ha]
    exact Ideal.zero_mem _
  change (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ chart k)
    (IsLocalRing.closedPoint k) ∈ Z at h0
  rw [chart_point] at h0
  simpa [g,infinity] using h0

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine
