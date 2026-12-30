import AlgGroups.Structure.Dynamic.OpenCell
import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-!
# Contracting a point into an open cell

If c and d commute, the whole unipotent subgroup U(c) lies in the
open cell U(−d) P(d). Conjugation by c preserves the cell and contracts
U(c) to the identity. This is a point statement for any reduced
affine algebraic group over an algebraically closed field.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A basic open containing the image of a k-point detects the
nonvanishing of the corresponding regular function. -/
theorem mapMulEquiv_mem_basicOpen_iff (g : WithConv (A →ₐ[k] k)) (a : A) :
    (Spec.mapMulEquiv g).left (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen a ↔
      g.ofConv a ≠ 0 := by
  change PrimeSpectrum.comap g.ofConv.toRingHom (⊥ : PrimeSpectrum k) ∈
    PrimeSpectrum.basicOpen a ↔ _
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  exact not_congr Ideal.mem_bot

/-- Every open neighbourhood of a cocharacter limit contains a
conjugate from the punctured orbit. No smoothness is required. -/
theorem exists_conj_mem_open_of_limitMap_mem [IsAlgClosed k]
    (c : Cocharacter k (Spec[k] A)) (x : dynamicParabolic k A c)
    {V : Set (Spec ↧A)} (hV : IsOpen V)
    (h : (limitMap k A c x).left (⊥ : PrimeSpectrum k) ∈ V) :
    ∃ t : kˣ, let y := Spec.mapMulEquiv (cocharEval (k := k) c t)
      (y * x.val * y⁻¹).left (⊥ : PrimeSpectrum k) ∈ V := by
  obtain ⟨g, hg⟩ := x
  obtain ⟨z, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  obtain ⟨w, hw, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c z
    ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp hg)
  rw [he] at h
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h hV
  by_contra hn
  apply (mapMulEquiv_mem_basicOpen_iff w a).mp ha
  refine BMR.killsIdeal_limit_of_conj c (Ideal.span {a}) hw ?_ a (Ideal.subset_span rfl)
  intro t
  let y := cocharEval (k := k) c t
  change Ideal.span {a} ≤ RingHom.ker (y * z * y⁻¹).ofConv.toRingHom
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change (y * z * y⁻¹).ofConv a = 0
  by_contra hne
  apply hn
  have hv := hs ((mapMulEquiv_mem_basicOpen_iff _ _).mpr hne)
  rw [map_mul, map_mul, map_inv] at hv
  exact ⟨t, hv⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- The scheme-theoretic open immersion gives a factorisation over k
for every k-point in its open image. -/
theorem mem_range_cellMul_iff (d : Cocharacter k (Spec[k] A))
    (x : Points (Spec[k] A) (baseSpec k)) :
    x.left (⊥ : PrimeSpectrum k) ∈ Set.range
      (((dynamicUnipotentScheme k A d.neg).incl ⊗ₘ
        (dynamicParabolicScheme k A d).incl) ≫ μ[Spec[k] A]).left ↔
      ∃ u ∈ dynamicUnipotent k A d.neg, ∃ p ∈ dynamicParabolic k A d, x = u * p := by
  let U := dynamicUnipotentScheme k A d.neg
  let P := dynamicParabolicScheme k A d
  let f : U.carrier ⊗ P.carrier ⟶ Spec[k] A := (U.incl ⊗ₘ P.incl) ≫ μ[Spec[k] A]
  have : IsOpenImmersion f.left := isOpenImmersion_cellMul d
  rw [← dynamicUnipotentScheme_pointsSubgroup, ← dynamicParabolicScheme_pointsSubgroup]
  constructor
  · intro hx
    have hr : Set.range x.left ⊆ Set.range f.left := by
      rintro _ ⟨s, rfl⟩
      rw [@Subsingleton.elim (PrimeSpectrum k) _ s ⊥]
      exact hx
    have hl := IsOpenImmersion.lift_fac f.left x.left hr
    let a : baseSpec k ⟶ U.carrier ⊗ P.carrier :=
      Over.homMk (IsOpenImmersion.lift f.left x.left hr) (by
        rw [← Over.w f, reassoc_of% hl, Over.w x])
    have ha : a ≫ f = x := Over.OverMorphism.ext hl
    let u := a ≫ fst _ _
    let p := a ≫ snd _ _
    refine ⟨u ≫ U.incl, ⟨u, rfl⟩, p ≫ P.incl, ⟨p, rfl⟩, ?_⟩
    have he : lift u p = a := by
      unfold u p
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact ha.symm.trans ((congrArg (fun z => z ≫ f) he.symm).trans (lift_cellMul d u p))
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨p, rfl⟩, rfl⟩
    exact ⟨(lift u p).left (⊥ : PrimeSpectrum k),
      congrArg (fun z : baseSpec k ⟶ Spec[k] A => z.left (⊥ : PrimeSpectrum k))
        (lift_cellMul d u p)⟩

/-- If c centralises d and the c-limit belongs to P(d), the point
lies in the open cell for d. -/
theorem exists_cell_factorization_of_limit_mem
    (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicLeviIdeal k A d) c)
    (x : dynamicParabolic k A c) (hl : limitMap k A c x ∈ dynamicParabolic k A d) :
    ∃ u ∈ dynamicUnipotent k A d.neg, ∃ p ∈ dynamicParabolic k A d, x.val = u * p := by
  have h := (mem_range_cellMul_iff d (limitMap k A c x)).mpr
    ⟨1, one_mem _, _, hl, (one_mul _).symm⟩
  obtain ⟨t, ht⟩ := exists_conj_mem_open_of_limitMap_mem c x
    (isOpenImmersion_cellMul d).base_open.isOpen_range h
  let y := Spec.mapMulEquiv (cocharEval (k := k) c t)
  obtain ⟨u, hu, p, hp, he⟩ := (mem_range_cellMul_iff d (y * x.val * y⁻¹)).mp ht
  have hy : y ∈ dynamicLevi k A d := (killsIdeal_levi_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hc t)
  have hyn : y⁻¹ ∈ dynamicParabolic k A d.neg := by
    rw [← dynamicParabolic_inter_neg] at hy
    exact inv_mem hy.2
  have hyp := dynamicLevi_le_dynamicParabolic _ _ _ hy
  refine ⟨y⁻¹ * u * (y⁻¹)⁻¹, dynamicUnipotent_normal_in_parabolic _ _ _ hyn hu,
    y⁻¹ * p * y, mul_mem (mul_mem (inv_mem hyp) hp) hyp, ?_⟩
  calc
    x.val = y⁻¹ * (y * x.val * y⁻¹) * y := by group
    _ = _ := by rw [he]; group

/-- Every element contracted by c factors in the open cell of d. -/
theorem dynamicUnipotent_exists_cell_factorization
    (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicLeviIdeal k A d) c)
    {x : Points (Spec[k] A) (baseSpec k)} (hx : x ∈ dynamicUnipotent k A c) :
    ∃ u ∈ dynamicUnipotent k A d.neg, ∃ p ∈ dynamicParabolic k A d, x = u * p := by
  obtain ⟨hp, hl⟩ := (mem_dynamicUnipotent_iff _ _ _ x).mp hx
  exact exists_cell_factorization_of_limit_mem c d hc ⟨x, hp⟩ (hl.symm ▸ one_mem _)

end AlgebraicGeometry.GroupScheme
