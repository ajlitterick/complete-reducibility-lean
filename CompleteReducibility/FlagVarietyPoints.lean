import AlgGroups.Structure.GammaPoints
import AlgGroups.Foundations.Quotient
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Reflections
import CompleteReducibility.ReductivePair
import CompleteReducibility.UnipotentConjugacy

/-!
# Rational points of `G/P_λ` and completely reducible subgroups fixing them

Let `G = Spec A` be an affine group scheme of finite type over an algebraically closed field `k`.

* `IsQuotient.exists_kPoints_comp_eq`: every `k`-point of a quotient `G/H` is the image `gH` of
  some `g ∈ G(k)`. The fibre of `G ⟶ G/H` over the point is nonempty and locally of finite type
  over `k`, so it has a `k`-point.
* `exists_cocharacter_le_leviSubgroup_of_conj_le_parSubgroup`: let `G` be reductive and let
  `J ≤ G(k)` be `G`-completely reducible with `g⁻¹Jg ≤ P_λ(k)`, i.e. `J` fixes the point `gP_λ` of
  `G/P_λ`. Then there is a cocharacter `ν` with `P_ν = gP_λg⁻¹` and `J ≤ L_ν(k)`.
* `mem_dynamicParabolicScheme_pointsSubgroup_iff_conj`: if `P_ν = gP_λg⁻¹`, then for every
  `k`-scheme `T` a point `x ∈ G(T)` lies in `P_ν(T)` if and only if `g⁻¹xg ∈ P_λ(T)`.

Here "parabolic subgroup" means a subgroup of the form `P_λ`, for a cocharacter `λ` of `G`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Lifting rational points along a quotient morphism -/

/-- **Rational points of `G/H` lift to `G`.** Let `G` be a group scheme locally of finite type over
an algebraically closed field `k`, and let `π : G ⟶ X` be the quotient by a closed subgroup scheme.
Every `k`-point of `X` is `y ≫ π` for some `y ∈ G(k)`. -/
theorem IsQuotient.exists_kPoints_comp_eq {k : Type u} [Field k] [IsAlgClosed k]
    {G : Over (Spec ↧k)} [GrpObj G] {H : ClosedSubgroupScheme G} {X : Over (Spec ↧k)} {π : G ⟶ X}
    (hq : IsQuotient H π) (x : 𝟙_ (Over (Spec ↧k)) ⟶ X) : ∃ y : kPoints G, y ≫ π = x := by
  have := hq.surjective
  have := hq.locallyOfFinitePresentation
  let x' : Spec ↧k ⟶ X.left := x.left
  have hx' : x' ≫ X.hom = 𝟙 _ := Over.w x
  let f : pullback π.left x' ⟶ Spec ↧k := pullback.snd π.left x'
  have : Surjective f := inferInstanceAs (Surjective (pullback.snd π.left x'))
  have : LocallyOfFiniteType f :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd π.left x'))
  obtain ⟨z₀, -⟩ := f.surjective (IsLocalRing.closedPoint k)
  have := LocallyOfFiniteType.jacobsonSpace f
  have hne : (closedPoints ↥(pullback π.left x')).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    have h1 := closure_inter_closedPoints (isClosed_univ (X := ↥(pullback π.left x')))
    rw [h0, Set.inter_empty, closure_empty] at h1
    exact (h1.symm ▸ Set.mem_univ z₀ : z₀ ∈ (∅ : Set _))
  obtain ⟨z, hz⟩ := hne
  let s := pointOfClosedPoint f z hz
  have hs : s ≫ f = 𝟙 _ := pointOfClosedPoint_comp f z hz
  have hc : (s ≫ pullback.fst π.left x') ≫ π.left = x' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s ≫ f) ≫ x' = x'
    rw [hs, Category.id_comp]
  refine ⟨Over.homMk (s ≫ pullback.fst π.left x') ?_, ?_⟩
  · change (s ≫ pullback.fst π.left x') ≫ G.hom = 𝟙 _
    rw [← Over.w π, ← Category.assoc, hc, hx']
  · ext1
    exact hc

section Parabolic

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-! ### Conjugation on `T`-points -/

section TPoints

attribute [local instance] gammaAlgebra

/-- The constant `T`-point of `G = Spec A` with value `g ∈ G(k)`, as a homomorphism `A → Γ(T)`. -/
private lemma toUnit_comp_eq_pointsEquivGamma (T : Over (Spec ↧k)) (g : WithConv (A →ₐ[k] k)) :
    toUnit T ≫ (baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (R := k) (S := A) (T := k) g =
      pointsEquivGamma T (convPost k A (Algebra.ofId k Γ(T.left, ⊤)) g) := by
  have hg : convPost k A (Algebra.ofId k Γ(T.left, ⊤)) g =
      toConv ((Algebra.ofId k Γ(T.left, ⊤)).comp g.ofConv) := by
    rcases g with ⟨g⟩
    rw [convPost_apply]
  rw [hg]
  ext1
  change T.hom ≫ 𝟙 _ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) =
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.ofConv.toRingHom ≫
      ((Scheme.ΓSpecIso ↧k).inv ≫ T.hom.appTop))
  rw [Category.id_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv_assoc]

/-- `x ∈ (gHg⁻¹)(R)` iff `g⁻¹xg ∈ H(R)`, for a `k`-algebra `R`, `g ∈ G(k)` and the ideal
`comap conj_g I` of `gHg⁻¹`. -/
private lemma killsIdeal_comap_conjAlgEquiv_iff_of_algebra {R : Type u} [CommRing R] [Algebra k R]
    (g : WithConv (A →ₐ[k] k)) (x : WithConv (A →ₐ[k] R)) (I : Ideal A) :
    KillsIdeal k A (I.comap (conjAlgEquiv g).toRingHom) x ↔
      KillsIdeal k A I ((convPost k A (Algebra.ofId k R) g)⁻¹ * x *
        convPost k A (Algebra.ofId k R) g) := by
  set γ := convPost k A (Algebra.ofId k R) g
  have hcomp : ∀ a, (γ⁻¹ * x * γ).ofConv (conjAlgEquiv g a) = x.ofConv a := fun a => by
    have h := AlgHom.congr_fun (comp_conjAlgEquiv_of_algebra (γ⁻¹ * x * γ) g) a
    have he : γ * (γ⁻¹ * x * γ) * γ⁻¹ = x := by group
    rw [he] at h
    exact h
  constructor
  · intro h b hb
    obtain ⟨a, rfl⟩ := (conjAlgEquiv g).surjective b
    rw [hcomp]
    exact h a hb
  · intro h a ha
    rw [← hcomp]
    exact h _ ha

/-- **Conjugate parabolic subgroups on `T`-points.** If `P_ν = gP_λg⁻¹` for some `g ∈ G(k)`, then
for every `k`-scheme `T` and `x ∈ G(T)` we have `x ∈ P_ν(T)` if and only if `g⁻¹xg ∈ P_λ(T)`. This
is the hypothesis of `IsQuotient.translate`. -/
theorem mem_dynamicParabolicScheme_pointsSubgroup_iff_conj
    {c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {g : WithConv (A →ₐ[k] k)}
    (h : dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c))
    (T : Over (Spec ↧k)) (x : Points ((Spec ↧A).asOver (Spec ↧k)) T) :
    x ∈ (dynamicParabolicScheme k A ν).pointsSubgroup T ↔
      (toUnit T ≫ (baseSpecIsoUnit k).inv ≫
          Spec.mapMulEquiv (R := k) (S := A) (T := k) g : Points _ T)⁻¹ * x *
        (toUnit T ≫ (baseSpecIsoUnit k).inv ≫ Spec.mapMulEquiv (R := k) (S := A) (T := k) g) ∈
      (dynamicParabolicScheme k A c).pointsSubgroup T := by
  obtain ⟨y, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective x
  rw [toUnit_comp_eq_pointsEquivGamma, ← map_inv, ← map_mul, ← map_mul, pointsEquivGamma_mem_iff,
    pointsEquivGamma_mem_iff, h, dynamicParabolicIdeal_cocharConj',
    killsIdeal_comap_conjAlgEquiv_iff_of_algebra]

end TPoints

/-! ### Levi subgroups containing a completely reducible subgroup -/

/-- `P_{uλu⁻¹} = P_λ` for `u ∈ P_λ(k)`. -/
private lemma dynamicParabolicIdeal_cocharConj_of_mem
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {u : WithConv (A →ₐ[k] k)}
    (hu : u ∈ parSubgroup k k c) :
    dynamicParabolicIdeal k A (cocharConj u c) = dynamicParabolicIdeal k A c := by
  rw [dynamicParabolicIdeal_cocharConj']
  have h1 := (killsIdeal_parabolic_iff (R := k) (A := A) (c := c) k u).mpr hu
  have h2 := (killsIdeal_parabolic_iff (R := k) (A := A) (c := c) k u⁻¹).mpr (inv_mem hu)
  refine le_antisymm (fun a ha => ?_) (fun a ha => conjAlgEquiv_mem _ h1 ha)
  have h3 := conjAlgEquiv_mem _ h2 (a := conjAlgEquiv u a) ha
  rwa [conjAlgEquiv_inv_conjAlgEquiv] at h3

/-- **A completely reducible subgroup fixing `gP_λ` lies in a Levi subgroup of `gP_λg⁻¹`.** Let
`G = Spec A` be reductive over an algebraically closed field, let `J ≤ G(k)` be `G`-completely
reducible, and let `g ∈ G(k)` satisfy `g⁻¹Jg ≤ P_λ(k)`. Then there is a cocharacter `ν` of `G` with
`P_ν = P_{gλg⁻¹}` and `J ≤ L_ν(k)`.

Proof: put `μ = gλg⁻¹`, so `J ≤ P_μ(k)`. As `J` is `G`-completely reducible there is
`u ∈ R_u(P_μ)(k)` with `uJu⁻¹ ≤ L_μ(k)`; take `ν = u⁻¹μu`. -/
theorem exists_cocharacter_le_leviSubgroup_of_conj_le_parSubgroup [IsAlgClosed k]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (g : WithConv (A →ₐ[k] k))
    (hg : ∀ j ∈ J, g⁻¹ * j * g ∈ parSubgroup k k c) :
    ∃ ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) ∧
        J ≤ leviSubgroup k k ν := by
  have hJP : J ≤ parSubgroup k k (cocharConj g c) := fun j hj => by
    rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
      killsIdeal_parabolic_iff]
    exact hg j hj
  obtain ⟨u, hu, hux⟩ := exists_uniSubgroup_conj_eq_limitMapPoints (cocharConj g c) hred hJP hJ
  have huP : u ∈ parSubgroup k k (cocharConj g c) :=
    (mem_parSubgroup_iff k k _ u).mpr ((mem_uniSubgroup_iff k k _ u).mp hu).1
  refine ⟨cocharConj u⁻¹ (cocharConj g c),
    dynamicParabolicIdeal_cocharConj_of_mem (inv_mem huP), fun j hj => ?_⟩
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff,
    inv_inv, ← hux j hj]
  exact limitMapPoints_mem_leviSubgroup _ _

end Parabolic

end GroupScheme

end AlgebraicGeometry
