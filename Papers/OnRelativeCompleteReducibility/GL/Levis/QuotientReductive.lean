import Papers.OnRelativeCompleteReducibility.GL.Flags.Basic
import Papers.OnRelativeCompleteReducibility.Parabolics.Restriction
import AlgGroups.Structure.Classical.OrthogonalReductiveChar2

/-! # Reductivity from an irreducible quotient faithful on geometric points -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

open WithConv

lemma act_spec (p : WithConv (GLHopf k n →ₐ[k] k)) (v : n → k) :
    act (Spec.mapMulEquiv p) v = (pointMatrix p).mulVec v := by
  have he : Spec.mapMulEquiv p = ofMatrix k (GLHopf.pointsEquiv k k n p) :=
    congrArg (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k))
      ((GLHopf.pointsEquiv k k n).symm_apply_apply p).symm
  rw [he, act_matrix]
  rfl

lemma act_pull {A : Type u} [CommRing A] [HopfAlgebra k A]
    (f : GLHopf k n →ₐc[k] A) (p : WithConv (A →ₐ[k] k)) :
    act (Spec.mapMulEquiv (kPointsPullHom f p)) = (stdComodule f).toAutHom p := by
  have he : LinearMap.toMatrix' ((stdComodule f).toAutHom p).toLinearMap =
      pointMatrix (kPointsPullHom f p) := by
    ext i j
    rw [← LinearMap.toMatrix_eq_toMatrix', stdComodule_toMatrix]
    rfl
  apply LinearEquiv.ext
  intro v
  rw [act_spec, ← he, LinearMap.toMatrix'_mulVec]
  rfl

variable (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k]

lemma act_range :
    Set.range (stdComodule (Bialgebra.Quotient.mkBialgHom (R := k) I)).toAutHom =
      act '' ((ClosedSubgroupScheme.ofHopfIdeal k _ I).pointsSubgroup (baseSpec k) : Set _) := by
  rw [← hopfQuotientPoints_range]
  ext u
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨_,⟨Spec.mapMulEquiv p,rfl⟩,?_⟩
    rw [hopfQuotientPoints_apply, act_pull]
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n ⧸ I) (T := k)).surjective g
    exact ⟨p,by rw [hopfQuotientPoints_apply, act_pull]⟩

variable [IsAlgClosed k] [_root_.IsReduced (GLHopf k n ⧸ I)]
  {H : Subgroup (Pt k n)}

/-- The quotient V/R need only be faithful on k-points. The inclusion
R ⊆ V need not split, and the quotient representation may be inseparable. -/
theorem reductive_of_simple_quotient (R : Submodule k (n → k))
    (hH : (ClosedSubgroupScheme.ofHopfIdeal k _ I).pointsSubgroup (baseSpec k) = H)
    (hne : R ≠ ⊤) (hs : Stable H {R})
    (hm : ∀ W, Stable H {W} → R < W → W = ⊤)
    (hf : ∀ g ∈ H, (∀ v, act g v - v ∈ R) → act g = 1) :
    (ClosedSubgroupScheme.ofHopfIdeal k _ I).IsReductive k := by
  change IsReductive k (Spec[k] (GLHopf k n ⧸ I))
  rw [isReductive_iff_unipotentRadical_trivial, ← unipotentRadicalPoints_eq_bot_iff]
  let f := Bialgebra.Quotient.mkBialgHom (R := k) I
  let ρ := stdComodule f
  have hi := stdComodule_faithful f Ideal.Quotient.mk_surjective
  have hr : Set.range ρ.toAutHom = act '' (H : Set _) := by rw [← hH]; exact act_range I
  have hR (g) : ∀ w ∈ R, ρ.toAutHom g w ∈ R := by
    obtain ⟨x,hx,hg⟩ : ρ.toAutHom g ∈ act '' (H : Set _) := hr ▸ Set.mem_range_self g
    rw [← hg]
    exact hs R rfl x hx
  refine bot_unique fun g hg => ?_
  rw [Subgroup.mem_bot]
  apply hi
  rw [map_one]
  obtain ⟨x,hx,he⟩ : ρ.toAutHom g ∈ act '' (H : Set _) := hr ▸ Set.mem_range_self g
  change ρ.toAutHom g = 1
  rw [← he]
  apply hf x hx
  rw [he]
  refine unipotentRadicalPoints_trivial_mod ρ hi R hne hR ?_ g hg
  rintro W hw hle ⟨v,hv,hn⟩
  refine hm W ?_ (lt_of_le_not_ge hle fun h => hn (h hv))
  rintro _ rfl y hy
  obtain ⟨p,hp⟩ : act y ∈ Set.range ρ.toAutHom := hr.symm ▸ Set.mem_image_of_mem act hy
  rw [← hp]
  exact hw p

end AlgebraicGeometry.GroupScheme.«GL»
