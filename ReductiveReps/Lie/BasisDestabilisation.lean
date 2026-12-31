import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Kempf.RationalPullback
import AlgGroups.Structure.Kempf.RelativeOptimalParabolic
import ReductiveReps.GIT.BasisTupleBoundary
import ReductiveReps.GIT.VectorOrbitCriterion

/-!
# Optimal destabilisation of the Lie algebra of a normalising subgroup

The action on tuples is restricted to the connected actor. The change
of basis preserves the boundary functions needed to compare the least
weights of a cocharacter and its conjugates by H.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
open VectorOrbit

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [IsAlgClosed k] [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" J:max => Bialgebra.Quotient.mkBialgHom (R := k) J
local notation:max "inc" J:max => kPointsPullHom (k := k) (mkH J)

variable {Y : Submodule k (PointDerivation k A)} {I : Type} (e : Module.Basis I k Y)
  (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
  (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation "b" => (fun i => (e i : PointDerivation k A))
local notation "ρJ" => (MonoidHom.comp (adjoint k A I) (inc J) :
  Representation k (Pt (A ⧸ J)) (I → PointDerivation k A))
local notation:max "push" c:max => cocharPush (mkH J) c

private theorem preserves_leastWeight
    (hn : H ≤ normaliserPoints k J)
    (hy : ∀ g ∈ H, ∀ y ∈ Y, AdRep k A g y ∈ Y)
    {W : Type u} [AddCommGroup W] [Module k W]
    (σ : Representation k (Pt (A ⧸ J)) W) (ev : (I → PointDerivation k A) → W)
    (he : ∀ g x, σ g (ev x) = ev (ρJ g x))
    (ht : ∀ T : Module.End k (I → PointDerivation k A),
      Set.MapsTo T (boundary ρJ b) (boundary ρJ b) →
      ∀ l : Module.Dual k W, ∃ f : Module.Dual k W, ∀ x, l (ev (T x)) = f (ev x))
    (g : Pt A) (hg : g ∈ H) (c : Cocharacter k (Spec[k] (A ⧸ J))) :
    ∃ d, push d = cocharConj g (push c) ∧ leastWeight σ d (ev b) = leastWeight σ c (ev b) := by
  have hcmp (z : Pt A) (hz : z ∈ H) (u w : Cocharacter k (Spec[k] (A ⧸ J)))
      (hw : push w = cocharConj z (push u)) (n : ℤ)
      (h : WeightGE σ u n (ev b)) : WeightGE σ w n (ev b) := by
    obtain ⟨T,hT,hact⟩ := boundary_change_basis e J H hn hy z hz
    intro l
    obtain ⟨f,hf⟩ := ht T hT l
    obtain ⟨q,hq⟩ := h f
    refine ⟨q,fun t => ?_⟩
    rw [← hq t,he,he,← hf]
    change l (ev (adjoint k A I (inc J (cocharEval w t)) b)) =
      l (ev (T (adjoint k A I (inc J (cocharEval u t)) b)))
    rw [hact,← push_eval,← push_eval,hw,cocharEval_cocharConj]
  have hf : CocharFactorsThrough J (cocharConj g (push c)) := by
    apply (cocharFactorsThrough_iff_forall_cocharEval J _).mpr
    intro t
    rw [cocharEval_cocharConj,push_eval]
    exact ((mem_normaliserPoints_iff J g).mp (hn hg) _ (killsIdeal_kPointsPullHom_mk J _)).1
  let d := cocharRestrict J (cocharConj g (push c)) hf
  have hd : push d = cocharConj g (push c) := restrict_push J _ hf
  have hc : push c = cocharConj g⁻¹ (push d) := by
    rw [hd,cocharConj_cocharConj,inv_mul_cancel,cocharConj_one]
  refine ⟨d,hd,?_⟩
  unfold leastWeight
  congr 1
  ext n
  exact ⟨hcmp _ (inv_mem hg) d c hc n,hcmp _ hg c d hd n⟩

/-- If a basis tuple fails the conjugacy test, there is a parabolic
containing H, none of whose actor-conjugate Levis contains the tuple
in its Lie algebra. -/
theorem destabilising_basis [Finite I] (hG : IsReductive k (Spec[k] A))
    (hJ : IsReductive k (Spec[k] (A ⧸ J))) (hn : H ≤ normaliserPoints k J)
    (hy : ∀ g ∈ H, ∀ y ∈ Y, AdRep k A g y ∈ Y) (h : ¬ Correctable ρJ b) :
    ∃ c : Cocharacter k (Spec[k] (A ⧸ J)), H ≤ parSubgroup k k (push c) ∧
      ∀ p ∈ parSubgroup k k c, ¬ ∀ i, b i ∈ pointDerivationKill (k := k)
        (dynamicLeviIdeal k A (push (cocharConj p c))) := by
  have := isReduced_of_isReductive hG
  have hρ : IsRational ρJ := IsRational.comp_pull rational_adjoint (mkH J)
  obtain ⟨W,_,_,_,σ,ev,hσ,he,hr,hv,hb,ht⟩ := boundary_rep hρ b
  obtain ⟨d,x,hl,hx⟩ := boundary_limit hρ h
  obtain ⟨T,hT⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ J)
  have := hT.isHopfIdeal
  have := hT.isDomain
  have hm := isStateFunction_leastWeight T hT.isTorus hσ hv
  have hd := boundary_positive hσ ev he hr hv (hb x hx) hl
  obtain ⟨c,hc,hp⟩ := optimal_parabolic J T hG hJ hT _ hm ⟨d,hd⟩ H
    (preserves_leastWeight e J H hn hy σ ev he ht)
  refine ⟨c,hp,fun p hp' hL => ?_⟩
  have hf := (fixed_adjoint_iff _ _).mpr hL
  have hfix (t : kˣ) : σ (cocharEval (cocharConj p c) t) (ev b) = ev b := by
    rw [he]
    have hh := hf t
    rw [push_eval] at hh
    exact congrArg ev hh
  have hz := (hm.eq_cocharConj hp').symm.trans (leastWeight_eq_zero_of_fixed σ hv hfix)
  exact hc.ne hz.symm

end AlgebraicGeometry.GroupScheme
