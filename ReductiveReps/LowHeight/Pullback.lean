import ReductiveReps.Isomorphism.LeviComponentCovers
import ReductiveReps.LowHeight.HeightProperties

/-!
# Restriction of a low-height representation along a root subsystem

Restriction of a character pairs with the new coroots as the original
character pairs with the corresponding old coroots. The height of a
dominant translate can only decrease.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
  {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
  {hr' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J}
  {f : A →ₐc[k] B} {hle : I ≤ J.comap f} {S : Set (rootSet I hT.isTorus)}
local notation "res" => charLatticeRes f I J hle
local notation "pull" => kPointsPullHom (k := k) f

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [IsDomain A] [IsDomain B] [IsDomain (A ⧸ I)] [IsDomain (B ⧸ J)] in
private theorem char_pull (hle : I ≤ J.comap f) (t : WithConv (B →ₐ[k] k))
    (ht : ∀ x ∈ J, t.ofConv x = 0) (μ : X) :
    torusPtChar J t ht (Multiplicative.ofAdd (charLatticeRes f I J hle μ)) =
      torusPtChar I (pull t) (fun a ha => ht (f a) (hle ha)) (Multiplicative.ofAdd μ) := by
  unfold torusPtChar
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul μ).val
  change Ideal.Quotient.liftₐ _ t.ofConv ht (quotLiftBialgHom I _ _ (Additive.toMul μ).val) =
    Ideal.Quotient.liftₐ I (kPointsPullHom (k := k) f t).ofConv
      (fun a ha => ht (f a) (hle ha)) (Additive.toMul μ).val
  rw [← ha]
  rfl

variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {σ : Representation k (WithConv (A →ₐ[k] k)) W}

include hT hT' in
theorem wt_pull (hle : I ≤ J.comap f) (hσ : IsRational σ) {ν : CharLattice k J}
    (hν : wt J (σ.comp (kPointsPullHom (k := k) f)) ν ≠ ⊥) :
    ∃ μ, wt I σ μ ≠ ⊥ ∧ charLatticeRes f I J hle μ = ν := by
  obtain ⟨v,hv,hv0⟩ := (wt J _ ν).ne_bot_iff.mp hν
  obtain ⟨F,w,hw,he⟩ := exists_wt_decomp hT.isTorus hσ v
  obtain ⟨μ,hμ,hn⟩ : ∃ μ ∈ F, w μ ≠ 0 := by
    by_contra! hz
    exact hv0 (he.trans (Finset.sum_eq_zero hz))
  refine ⟨μ,(Submodule.ne_bot_iff _).mpr ⟨_,hw μ,hn⟩,torusVal_injective hT'.isTorus
    (MonoidHom.ext fun t => ?_)⟩
  have hs : ∑ ξ ∈ F, (torusVal (charLatticeRes f I J hle ξ) t - torusVal ν t) • w ξ = 0 := by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,← he,torusVal_apply ν,← hv _ (kills_torusPts t),
      sub_eq_zero,he,map_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [torusVal_apply,char_pull]
    exact (hw ξ _ _).symm
  have hz := eq_zero_of_sum_wt hT.isTorus (ρ := σ)
    (fun ξ _ => Submodule.smul_mem _ _ (hw ξ)) hs hμ
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)

theorem maxHeight_pull (h : IsRootIso f I J hr hr' hT hT' hle S) (μ : X) :
    maxHeight J hr' hT' (res μ) ≤ maxHeight I hr hT μ := by
  classical
  have := finite_rootSet_subtype I hT
  have := finite_rootSet_subtype J hT'
  let := Fintype.ofFinite (rootSet I hT.isTorus)
  let := Fintype.ofFinite (rootSet J hT'.isTorus)
  choose g hg he using fun j : rootSet J hT'.isTorus => h.1.surjOn j.2
  have hinj : Function.Injective g := fun i j hij =>
    Subtype.ext ((he i).symm.trans ((congrArg (fun x : Φ => res x.1) hij).trans (he j)))
  unfold maxHeight
  calc
    _ = ∑ i ∈ Finset.univ.image g, max 0 ((D).coroot i.1 μ) := by
      rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (max 0) (congrArg (fun R : X →+ ℤ => R μ) (h.2 (g j) (hg j) j (he j)).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      le_max_left _ _)

theorem below_pull (h : IsRootIso f I J hr hr' hT hT' hle S)
    (b' : (reductiveRootDatum J hr' hT').Base)
    {p : ℕ} (hσ : IsRational σ) (hp : BelowSerreBound I hr hT b σ p) :
    BelowSerreBound J hr' hT' b' (σ.comp (kPointsPullHom (k := k) f)) p := by
  intro ν hν
  obtain ⟨μ,hμ,rfl⟩ := wt_pull (hT := hT) (hT' := hT') hle hσ hν
  exact (height_le _).trans_lt ((maxHeight_pull h μ).trans_lt (maxHeight_lt hp hμ))

end AlgebraicGeometry.GroupScheme.LowHeight
