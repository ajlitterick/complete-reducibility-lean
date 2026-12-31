import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Isogeny.Root
import AlgGroups.Structure.Lie.Fixed
import AlgGroups.Structure.Lie.WeightSpaceMap

/-!
# Differentials of quotient maps and cocharacter subgroups

The kernel of a quotient by a closed algebraic subgroup is reduced. This
scheme-theoretic condition matters in positive characteristic. Surjectivity
and the kernel on geometric points alone would allow a Frobenius twist.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "d" f:max => PointDerivation.map (k := k) f
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

/-- The kernel of the differential is the tangent space of the scheme kernel. -/
theorem ker_differential (f : B →ₐc[k] A) :
    LinearMap.ker (d f) = Lie (kerIdeal f) := by
  let S : Set A := f.toAlgHom.toRingHom ''
    (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom : Set B)
  have hS (x : A) (hx : x ∈ S) : Coalgebra.counit (R := k) x = 0 := by
    obtain ⟨b,hb,rfl⟩ := hx
    exact (LinearMap.congr_fun f.counit_comp b).trans hb
  ext D
  change (D ∈ LinearMap.ker (d f)) ↔ D ∈ Lie (Ideal.span S)
  rw [LinearMap.mem_ker,mem_pointDerivationKill_span_iff hS]
  constructor
  · rintro h _ ⟨b,_,rfl⟩
    change d f D b = 0
    rw [h]
    rfl
  · intro h
    ext b
    have hb : b - algebraMap k B (Coalgebra.counit (R := k) b) ∈
        RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom := by
      change Bialgebra.counitAlgHom k B _ = 0
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
        Bialgebra.counitAlgHom_apply,sub_self]
    have hz := h _ ⟨_,hb,rfl⟩
    change d f D (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0 at hz
    rw [map_sub,PointDerivation.apply_algebraMap,sub_zero] at hz
    exact hz

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- A surjection of algebraic groups with reduced kernel is surjective
on Lie algebras, by the dimension formula and rank-nullity. -/
theorem differential_surjective [_root_.IsReduced A] [_root_.IsReduced B]
    (f : B →ₐc[k] A) (hs : Function.Surjective (pull f))
    (hr : kerIdeal f = vanishingIdeal k A (pull f).ker) :
    Function.Surjective (d f) := by
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    obtain ⟨z,rfl⟩ := hs y
    change z.ofConv (f x) = 0
    rw [hx,map_zero]
  have hdim := algDim_eq_algDim_ker_add_algDim_image f
  have hker : RingHom.ker f.toAlgHom.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hi
  dsimp only at hdim
  rw [hker,algDim_eq_of_ringEquiv (RingEquiv.quotientBot B)] at hdim
  change algDim (A ⧸ kerIdeal f) + algDim B = algDim A at hdim
  rw [hr] at hdim
  have h := (d f).finrank_range_add_finrank_ker
  rw [ker_differential,hr,finrank_kill_eq_algDim,algDim_eq_finrank_pointDerivation] at h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [algDim_eq_finrank_pointDerivation]
  omega

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- A contracted or expanded weight cannot be lost under the differential
if the scheme kernel centralises the cocharacter. -/
theorem differential_weight_iff (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    (hker : LinearMap.ker (d f) ≤ Lie (dynamicLeviIdeal k A c))
    (x : PointDerivation k A) {n : ℤ} (hn : n ≠ 0) :
    pdWeightProj (Cocharacter.map k (ofBialgHom f) c) n (d f x) = 0 ↔ pdWeightProj c n x = 0 := by
  rw [← pdWeightProj_map]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have hz := (mem_pointDerivationKill_dynamicLevi_iff c _).mp
    (hker (LinearMap.mem_ker.mpr h)) n hn
  rwa [pdWeightProj_comp,ite_eq_left rfl] at hz

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- Pullback of the parabolic and Levi Lie algebras when the cocharacter
acts trivially on the kernel of the differential. -/
theorem differential_preimages (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A))
    (hker : LinearMap.ker (d f) ≤ Lie (dynamicLeviIdeal k A c)) :
    (Lie (dynamicParabolicIdeal k B (Cocharacter.map k (ofBialgHom f) c))).comap (d f) =
      Lie (dynamicParabolicIdeal k A c) ∧
    (Lie (dynamicLeviIdeal k B (Cocharacter.map k (ofBialgHom f) c))).comap (d f) =
      Lie (dynamicLeviIdeal k A c) := by
  constructor
  · ext x
    rw [Submodule.mem_comap,mem_pointDerivationKill_dynamicParabolic_iff,
      mem_pointDerivationKill_dynamicParabolic_iff]
    exact forall_congr' fun _ => forall_congr' fun hn =>
      differential_weight_iff f c hker x (ne_of_lt hn)
  · ext x
    rw [Submodule.mem_comap,mem_pointDerivationKill_dynamicLevi_iff,
      mem_pointDerivationKill_dynamicLevi_iff]
    exact forall_congr' fun _ => forall_congr' fun hn =>
      differential_weight_iff f c hker x hn

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- Lie algebras of the intersections, as subspaces of the ambient Lie algebra. -/
theorem differential_intersections (R : Ideal A) [R.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough R c) :
    (Lie (dynamicParabolicIdeal k (A ⧸ R) (cocharRestrict R c hc))).map
      (subgroupLieMap k R) = Lie (dynamicParabolicIdeal k A c) ⊓ Lie R ∧
    (Lie (dynamicLeviIdeal k (A ⧸ R) (cocharRestrict R c hc))).map
      (subgroupLieMap k R) = Lie (dynamicLeviIdeal k A c) ⊓ Lie R := by
  have hp : Lie (dynamicParabolicIdeal k (A ⧸ R) (cocharRestrict R c hc)) =
      (Lie (dynamicParabolicIdeal k A c)).comap (subgroupLieMap k R) :=
    SetLike.ext fun D => mem_pointDerivationKill_dynamicParabolicIdeal_cocharRestrict_iff R c hc D
  have hl : Lie (dynamicLeviIdeal k (A ⧸ R) (cocharRestrict R c hc)) =
      (Lie (dynamicLeviIdeal k A c)).comap (subgroupLieMap k R) :=
    SetLike.ext fun D => mem_pointDerivationKill_dynamicLeviIdeal_cocharRestrict_iff R c hc D
  rw [hp,hl,Submodule.map_comap_eq,Submodule.map_comap_eq,range_subgroupLieMap]
  exact ⟨inf_comm _ _,inf_comm _ _⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
/-- A quotient by a reduced subgroup centralising c has its differential
kernel in the Levi Lie algebra. -/
theorem ker_differential_le_levi (π : B →ₐc[k] A)
    (hr : kerIdeal π = vanishingIdeal k A (pull π).ker)
    (c : Cocharacter k (Spec[k] A)) (hl : (pull π).ker ≤ leviSubgroup k k c) :
    LinearMap.ker (d π) ≤ Lie (dynamicLeviIdeal k A c) := by
  rw [ker_differential,hr]
  exact pointDerivationKill_anti fun a ha x hx => (killsIdeal_levi_iff k _).mpr (hl hx) a ha

omit [Algebra.FiniteType k A] in
/-- Restriction to a closed subgroup inverts pushforward from that subgroup. -/
theorem restrict_after_inclusion (R : Ideal A) [R.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] (A ⧸ R))) :
    ∃ hc : CocharFactorsThrough R (Cocharacter.map k (ofBialgHom (mkH R)) c),
      cocharRestrict R (Cocharacter.map k (ofBialgHom (mkH R)) c) hc = c := by
  have hc : CocharFactorsThrough R (Cocharacter.map k (ofBialgHom (mkH R)) c) := by
    apply (cocharFactorsThrough_iff_forall_cocharEval R _).mpr
    intro t
    rw [← kPointsPullHom_cocharEval_map]
    exact killsIdeal_kPointsPullHom_mk R _
  refine ⟨hc,cochar_ext_eval fun t => kPointsPullHom_mk_injective R ?_⟩
  rw [kPointsPullHom_cocharEval_cocharRestrict,← kPointsPullHom_cocharEval_map]

end AlgebraicGeometry.GroupScheme
