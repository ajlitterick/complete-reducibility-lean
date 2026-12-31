import AlgGroups.Structure.Subgroups.SubgroupRankBound
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Separability.TraceModule

/-! # Detecting nondegeneracy of a trace form on the torus

The toral Gram matrix controls the whole trace form. A fundamental
weight detects each simple coroot differential. Invariance then pairs
the two opposite root spaces nontrivially. -/

open CategoryTheory AlgebraicGeometry WithConv ReflectionParabolic
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation:max "L" => PointDerivation k A
local notation:max "H" => pointDerivationKill (k := k) I

omit [IsDomain A] in
private theorem torus_gram (hT : IsMaxTorusIdeal k A I) (B : LinearMap.BilinForm k L)
    {m : ℕ} (x : Fin m → H) (hm : m = Module.finrank ℤ (CharLattice k I))
    (hd : (Matrix.of fun i j => B (x i).1 (x j).1).det ≠ 0)
    (d : L) (hd' : d ∈ H) (hz : ∀ e ∈ H, B d e = 0) : d = 0 := by
  let M := Matrix.of fun i j => B (x i).1 (x j).1
  let t : H →ₗ[k] (Fin m → k) := LinearMap.pi fun i => (B.flip (x i).1).comp (H).subtype
  have hs : Function.Surjective t := by
    intro v
    have hM : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hM v
    refine ⟨∑ i, c i • x i,?_⟩
    rw [← hc,map_sum]
    ext j
    rw [Finset.sum_apply]
    change _ = ∑ i, c i * M i j
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  have he : Module.finrank k (H) = Module.finrank k (Fin m → k) := by
    rw [← (pointDerivationQuotEquiv (k := k) I).finrank_eq,
      algDim_eq_finrank_pointDerivation,Module.finrank_fin_fun,hm,
      finrank_charLattice_eq_algDim I hT.isTorus]
  have hi : Function.Injective t := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  have h : t ⟨d,hd'⟩ = 0 := funext fun i => hz _ (x i).2
  have hzero : (⟨d,hd'⟩ : H) = 0 := hi (h.trans t.map_zero.symm)
  exact congrArg (fun z : H => z.val) hzero

private theorem trace_root_pair (b : (reductiveRootDatum I hred hT).Base)
    (hf : HasFundamental b) (B : LinearMap.BilinForm k L) (hs : B.IsSymm)
    (hi : ∀ g : WithConv (A →ₐ[k] k), ∀ x y, B (Ad g x) (Ad g y) = B x y)
    (ht : ∀ d ∈ H, (∀ e ∈ H, B d e = 0) → d = 0) (α : rootSet I hT.isTorus) :
    ∃ u ∈ pdWeightSpace I hT.isTorus α.1, ∃ v ∈ pdWeightSpace I hT.isTorus (-α.1), B u v ≠ 0 := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  let P := fun a : rootSet I hT.isTorus => ∃ u ∈ pdWeightSpace I hT.isTorus a.1,
    ∃ v ∈ pdWeightSpace I hT.isTorus (-a.1), B u v ≠ 0
  refine RootPairing.Base.induction_reflect (b := b) α (p := P) (fun i ⟨u,hu,v,hv,h⟩ => ?_)
    (fun i h => ?_) fun i j ⟨u,hu,v,hv,h⟩ _ => ?_
  · have he : ((reductiveRootDatum I hred hT).reflectionPerm i i).1 = -i.1 :=
      LatticeReflectionDatum.s_smul_self (D := weylRootDatum I hred hT) i.2
    refine ⟨v,he ▸ hv,u,?_,by rwa [hs.eq] at h⟩
    rw [he,neg_neg]
    exact hu
  · obtain ⟨γ,hγ,eγ⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot i.1)
    obtain ⟨e,he,f,hf',_,_,hef,_⟩ := exists_sl2Triple I hred hT i.2 hγ eγ
    refine ⟨e,he,f,hf',fun he0 => ?_⟩
    have hzero : cocharDer k γ = 0 := by
      apply ht _ (cocharDer_mem_pointDerivationKill I hγ)
      intro d hd
      rw [hs.eq,← hef,← PointDerivation.lie_left_eq_lie_right_of_Ad_invariant B hi,
        lie_eq_dchar_smul hT.isTorus hd he,map_smul,LinearMap.smul_apply,he0,smul_zero]
    obtain ⟨ω,hω⟩ := hf (fun _ => 1)
    have h1 := dchar_cocharDer hγ ω
    rw [hzero,map_zero,eγ,hω ⟨i,h⟩,Int.cast_one] at h1
    exact zero_ne_one h1
  · obtain ⟨n,hn⟩ := QuotientGroup.mk_surjective ((weylRootDatum I hred hT).s j.1)
    have he : ((reductiveRootDatum I hred hT).reflectionPerm j i).1 =
        (QuotientGroup.mk n : WeylGroup k I) • i.1 := by rw [hn]; rfl
    refine ⟨Ad n.1 u,?_,Ad n.1 v,?_,by rwa [hi]⟩
    · rw [he,← map_Ad_pdWeightSpace_smul I hred hT i.2 n]
      exact Submodule.mem_map_of_mem hu
    · rw [he,← smul_neg,← map_Ad_pdWeightSpace_smul I hred hT (neg_mem_rootSet I hred hT i.2) n]
      exact Submodule.mem_map_of_mem hv

theorem trace_nondegenerate (b : (reductiveRootDatum I hred hT).Base)
    (hf : HasFundamental b) {n : ℕ}
    {ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)} (hρ : IsRational ρ)
    {m : ℕ} (y : Fin m → CocharLattice k I) (hm : m = Module.finrank ℤ (CharLattice k I))
    (hd : (Matrix.of fun i j => ((wtGram ρ I (y i) (y j) : ℤ) : k)).det ≠ 0) :
    hρ.traceForm.Nondegenerate := by
  let B := hρ.traceForm
  choose γ hγ eγ using fun i => exists_cocharLatticeOf_eq I hT.isTorus (y i)
  let x : Fin m → H := fun i => ⟨cocharDer k (γ i),cocharDer_mem_pointDerivationKill I (hγ i)⟩
  have he (i j) : B (x i).1 (x j).1 = ((wtGram ρ I (y i) (y j) : ℤ) : k) := by
    change LinearMap.trace k _ (hρ.lie (cocharDer k (γ i)) * hρ.lie (cocharDer k (γ j))) = _
    rw [hρ.trace_lie_cocharDer (hT := hT) (hγ i) (hγ j),eγ,eγ]
  have ht := torus_gram hT B x hm (by simp only [he]; exact hd)
  have hi := hρ.traceForm_Ad
  have hs := hρ.traceForm_isSymm
  have hr := trace_root_pair b hf B hs hi ht
  apply (nondegenerate_iff_of_symm hs).mpr
  intro d hz
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  rw [← torusWeightProj_sum I hT.isTorus hS d]
  apply Finset.sum_eq_zero
  intro β _
  have h : torusWeightProj I hT.isTorus β d ∈ pdWeightSpace I hT.isTorus β := ⟨d,rfl⟩
  by_cases hβ : β = 0
  · subst β
    rw [pdWeightSpace_zero_of_isReductive I hred hT] at h
    apply ht _ h
    intro e he'
    rw [← bilin_eq_bilin_torusWeightProj I hT.isTorus B hi 0 d
      (by rw [neg_zero,pdWeightSpace_zero_of_isReductive I hred hT]; exact he')]
    exact hz e
  by_cases h0 : pdWeightSpace I hT.isTorus β = ⊥
  · rwa [h0,Submodule.mem_bot] at h
  by_contra hne
  obtain ⟨v,_,hv⟩ := exists_bilin_ne_zero_of_torusWeightProj_ne_zero I hT.isTorus B hi
    (hr ⟨β,hβ,h0⟩) (by rw [pdWeightSpace_eq_span_rootDer I hred hT ⟨hβ,h0⟩]
                       exact finrank_span_singleton (rootDer_ne_zero I hred hT _)) hne
  exact hv (hz v)

end AlgebraicGeometry.GroupScheme
