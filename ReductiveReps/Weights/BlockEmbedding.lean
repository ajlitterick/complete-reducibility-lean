import AlgGroups.Structure.Classical.Linear
import ReductiveReps.Weights.LinearCoordinates

/-! # Closed linear embeddings detected on one summand -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "L" => GLHopf k (Fin d)

variable {m : ℕ} (b : W ≃ₗ[k] (Fin m → k)) (e : X ≃ₗ[k] (Fin d → k))
local notation "B" => GLHopf k (Fin m)

lemma coord_rational : IsRational (linear (coord b).toMonoidHom) := by
  apply (isRational_stdRep (BialgHom.id k B)).of_surjective b.symm.toLinearMap b.symm.surjective
  intro g x
  simp [coord_std]

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

lemma coeff_mem (e : X ≃ₗ[k] (Fin d → k)) {p : Pt A →* (X ≃ₗ[k] X)} {f : L →ₐc[k] A}
    (hf : ∀ g, coord e (pull f g) = p g) (b : A) (l : X →ₗ[k] k) (x : X)
    (h : ∀ g, l (p g x) = g.ofConv b) : b ∈ f.toAlgHom.range := by
  obtain ⟨a,ha⟩ := coord_rational e l x
  refine ⟨a,?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_ofConv (k := k)
  intro g
  rw [map_sub, sub_eq_zero, ← h, ← hf]
  exact (ha (pull f g)).symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma surj_range (f : L →ₐc[k] A) (l : A →ₐ[k] f.toAlgHom.range)
    (hl : f.toAlgHom.range.val.comp l = AlgHom.id k A) : Function.Surjective f := by
  intro a
  obtain ⟨b,hb⟩ := (l a).property
  exact ⟨b,hb.trans (DFunLike.congr_fun hl _)⟩

/-- The original representation can be recovered as a matrix block
of the new one. -/
structure BlockEmbedding (p : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X)) : Prop where
  rational : IsRational (linear (p.comp (coord b).toMonoidHom))
  retract : ∃ (i : W →ₗ[k] X) (r : X →ₗ[k] W), ∀ g x, r (p g (i x)) = g x

namespace BlockEmbedding

variable {p : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X)} {b : W ≃ₗ[k] (Fin m → k)} (h : BlockEmbedding b p)
include h

omit [IsAlgClosed k] in
lemma injective : Function.Injective p := by
  obtain ⟨i,r,hr⟩ := h.retract
  exact fun x y hxy => LinearEquiv.ext fun v => by rw [← hr x, hxy, hr]

set_option maxHeartbeats 600000 in
private lemma surj (f : L →ₐc[k] B) (hf : ∀ g, coord e (pull f g) = p (coord b g)) :
    Function.Surjective f := by
  obtain ⟨i,r,hr⟩ := h.retract
  let J := RingHom.ker f.toAlgHom.toRingHom
  have _ : J.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  have _ : J.IsPrime := RingHom.ker_isPrime _
  have _ : IsDomain (L ⧸ J) := Ideal.Quotient.isDomain _
  let a := (coord e).toMonoidHom.comp (inc J)
  have ha : IsRational (linear a) := by
    apply (isRational_stdRep (mkH J)).of_surjective e.symm.toLinearMap e.symm.surjective
    intro g x
    simp [a,coord_pull]
  let t : Pt (L ⧸ J) → W →ₗ[k] W := fun g => r.comp ((a g).toLinearMap.comp i)
  have ht (g : Pt (L ⧸ J)) (u : W ≃ₗ[k] W) (he : a g = p u) :
      t g = u.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp [t,he,hr]
  have hall (g : Pt (L ⧸ J)) : ∃ u, a g = p u := by
    obtain ⟨x,hx⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker f (killsIdeal_kPointsPullHom_mk J g)
    exact ⟨_,(congrArg (coord e) hx.symm).trans (hf x)⟩
  let τ : Representation k (Pt (L ⧸ J)) W :=
    { toFun := t
      map_one' := ht 1 1 (by simp)
      map_mul' x y := by
        obtain ⟨u,hu⟩ := hall x
        obtain ⟨v,hv⟩ := hall y
        rw [ht _ u hu, ht _ v hv, ht _ (u*v) (by rw [map_mul,hu,hv,map_mul])]
        rfl }
  have ht' : IsRational τ := by
    intro l x
    exact ha (l.comp r) (i x)
  obtain ⟨s,hs⟩ := coords_of_rational b ht'
  intro x
  obtain ⟨y,hy⟩ := (show Function.Surjective (mkH J) from Ideal.Quotient.mk_surjective) (s x)
  refine ⟨y, sub_eq_zero.mp (eq_zero_of_forall_ofConv (k := k) ?_)⟩
  intro g
  have hk : KillsIdeal k L J (pull f g) := fun z hz => by
    change g.ofConv (f z) = 0
    rw [show f z = 0 from hz,map_zero]
  obtain ⟨z,hz⟩ := exists_kPointsPullHom_mk_eq J hk
  have he : pull s z = g := by
    apply (coord b).injective
    rw [hs]
    apply LinearEquiv.ext
    intro w
    change t z w = _
    rw [ht _ (coord b g) ((congrArg (coord e) hz).trans (hf g))]
    rfl
  rw [map_sub,sub_eq_zero]
  change (pull f g).ofConv y = _
  rw [← hz]
  change z.ofConv ((mkH J) y) = _
  rw [hy]
  exact congrArg (fun p : Pt B => p.ofConv x) he

/-- The map is a closed immersion of group schemes. -/
lemma closed_embedding :
    ∃ f : L →ₐc[k] B, Function.Surjective f ∧ ∀ g, coord e (pull f g) = p (coord b g) := by
  obtain ⟨f,hf⟩ := coords_of_rational e h.rational
  rw [action_linear] at hf
  exact ⟨f,h.surj e f hf,hf⟩

end BlockEmbedding

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
