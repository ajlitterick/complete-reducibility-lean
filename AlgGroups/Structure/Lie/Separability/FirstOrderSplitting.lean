import AlgGroups.Structure.Dynamic.DynamicSmooth
import AlgGroups.Structure.Lie.Separability.Basic

/-! # Splitting the first-order correction for relative centralisers

Suppose the image of a tangent vector in Lie G / Lie K is H-fixed.
A reductive pair for H allows its lift to an H-fixed vector in Lie G.
If H is separable in G, the lift belongs to the Lie algebra of the
ordinary centraliser. Work coefficientwise for a square-zero ideal J. -/

open CategoryTheory AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A R : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing R] [Algebra k R] {J : Ideal R}

local notation:max "D₀" => PointDerivation k A
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "L" I:max => pointDerivationKill (k := k) I

variable (K : Ideal A) (H : Subgroup (WithConv (A →ₐ[k] k)))

private theorem split_tangent (hK : AdStable H (L K)) (hp : IsReductivePairFor K H)
    (hs : IsSeparablePts (k := k) (A := A) H) (d : D₀) (hd : ∀ g ∈ H, Ad g d - d ∈ L K) :
    ∃ e : D₀, e ∈ L (centraliserPtsIdeal (k := k) H).radical ∧ d - e ∈ L K := by
  obtain ⟨W,hw,hW⟩ := hp
  have hd' : d ∈ W ⊔ L K := by rw [hw.sup_eq_top]; trivial
  obtain ⟨e,he,f,hf,h⟩ := Submodule.mem_sup.mp hd'
  refine ⟨e,?_,by rwa [← h,add_sub_cancel_left]⟩
  rw [show L (centraliserPtsIdeal (k := k) H).radical = lieFixed H from hs]
  intro g hg
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot k).mp
  apply hw.disjoint.le_bot
  refine ⟨W.sub_mem (hW g hg _ he) he,?_⟩
  have eq : Ad g e - e = (Ad g d - d) - (Ad g f - f) := by
    rw [← h,map_add]
    abel
  rw [eq]
  exact Submodule.sub_mem _ (hd g hg) (Submodule.sub_mem _ (hK g hg _ hf) hf)

-- Every J-valued derivation takes values in the span of its values on
-- the generators, even for infinite-dimensional test algebras R.
private theorem finite_values [Algebra.FiniteType k A] (D : AugDeriv k A J) :
    ∃ W : Submodule k J, Module.Finite k W ∧ ∀ a, D a ∈ W := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let W := Submodule.span k (D '' (s : Set A))
  refine ⟨W,Module.Finite.span_of_finite k (s.finite_toSet.image _),fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set A) := hs.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | algebraMap r => rw [D.map_algebraMap]; exact W.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [D.map_mul_leibniz]
    exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hx)

private noncomputable def componentD (D : AugDeriv k A J)
    (W : Submodule k J) (h : ∀ a, D a ∈ W) (f : W →ₗ[k] k) : D₀ where
  toLinearMap := f.comp (D.toLinearMap.codRestrict W h)
  leibniz a b := by
    let d := D.toLinearMap.codRestrict W h
    have e : d (a*b) = Coalgebra.counit (R := k) a • d b +
        Coalgebra.counit (R := k) b • d a := Subtype.ext (D.map_mul_leibniz a b)
    change f (d (a*b)) = _
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm _ (f (d a))]
    rfl

noncomputable def assembleD {n : ℕ} (v : Fin n → J) (d : Fin n → D₀) :
    AugDeriv k A J where
  toLinearMap := ∑ i, (d i).toLinearMap.smulRight (v i)
  leibniz a b := by
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change d i (a*b) • v i = _
    rw [(d i).apply_mul,add_smul,mul_comm _ (Coalgebra.counit (R := k) b),
      mul_smul,mul_smul]
    rfl

/-- Decompose a J-valued vector into one tangent to the centraliser and
one tangent to K, using the fixedness of its class modulo Lie K. -/
theorem split_augmentation [Algebra.FiniteType k A]
    (hK : AdStable H (L K)) (hp : IsReductivePairFor K H) (hs : IsSeparablePts (k := k) (A := A) H)
    (D : AugDeriv k A J) (hd : ∀ g ∈ H, ∀ a ∈ K, D (conjAlgEquiv (k := k) g a) = D a) :
    ∃ E : AugDeriv k A J, (∀ a ∈ (centraliserPtsIdeal (k := k) H).radical, E a = 0) ∧
      ∀ a ∈ K, (D - E) a = 0 := by
  obtain ⟨W,_,hw⟩ := finite_values D
  let b := Module.finBasis k W
  let v := fun i => (b i).1
  let d := fun i => componentD D W hw (b.coord i)
  have h (i) (g : Pt) (hg : g ∈ H) : Ad g (d i) - d i ∈ L K := by
    intro a ha
    rw [sub_eq_add_neg, PointDerivation.add_apply, PointDerivation.neg_apply, ← sub_eq_add_neg]
    rw [Ad_apply,sub_eq_zero]
    exact congrArg (b.coord i) (Subtype.ext (hd g hg a ha))
  choose e he hy using fun i => split_tangent K H hK hp hs (d i) (h i)
  let E := assembleD v e
  have hE (a : A) : E a = ∑ i, e i a • v i := by
    change (∑ i, (e i).toLinearMap.smulRight (v i)) a = _
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨E,fun a ha => ?_,fun a ha => ?_⟩
  · rw [hE]
    exact Finset.sum_eq_zero fun i _ => by rw [he i a ha,zero_smul]
  · rw [AugDeriv.sub_apply,sub_eq_zero,hE]
    have hdi (i) : e i a = d i a :=
      by
        have h := hy i a ha
        rw [sub_eq_add_neg, PointDerivation.add_apply, PointDerivation.neg_apply, ← sub_eq_add_neg] at h
        exact (sub_eq_zero.mp h).symm
    simp only [hdi]
    have eq := congrArg W.subtype (b.sum_repr ⟨D a,hw a⟩)
    rw [map_sum] at eq
    simp only [map_smul] at eq
    exact eq.symm

end AlgebraicGeometry.GroupScheme
