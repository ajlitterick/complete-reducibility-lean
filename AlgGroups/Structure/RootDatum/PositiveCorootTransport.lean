import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.Structure.RootDatum.BialgEquivTransport
import AlgGroups.Structure.RootDatum.PositiveCorootSum

/-! # Invariance of the positive coroot sum under automorphisms preserving the torus -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] (T : Ideal A) [T.IsHopfIdeal k]
    [IsDomain (A ⧸ T)] (hr : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A T)

local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "Pt" => WithConv (A →ₐ[k] k)

variable (e : A ≃ₐc[k] A) (he : ∀ a, a ∈ T ↔ e a ∈ T)

include hT

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ T)] in
private lemma fixed_through_iff (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough T c) :
    (∀ t : kˣ, pull e.toBialgHom (cocharEval c t) = cocharEval c t) ↔
      ∀ χ, cocharLatticeOf T c hc (charLatticeEquivOfIff e T T he χ) =
        cocharLatticeOf T c hc χ := by
  let f := e.toBialgHom
  have ht : T ≤ T.comap f := fun a ha => (he a).mp ha
  have eq := cocharLatticeOf_map ht hc
  constructor
  · intro h
    have hp : Cocharacter.map k (ofBialgHom f) c = c :=
      cochar_ext_eval fun t => (kPointsPullHom_cocharEval_map f c t).symm.trans (h t)
    have heq : cocharLatticeOf T (Cocharacter.map k (ofBialgHom f) c)
        (cocharFactorsThrough_map ht hc) = cocharLatticeOf T c hc := by
      simp only [hp]
    intro χ
    exact DFunLike.congr_fun (eq.symm.trans heq) χ
  · intro h t
    rw [kPointsPullHom_cocharEval_map]
    have hh : Cocharacter.map k (ofBialgHom f) c = c :=
      cocharLatticeOf_injective T hT.isTorus (cocharFactorsThrough_map ht hc) hc
        (eq.trans (AddMonoidHom.ext h))
    exact congrArg (fun a => cocharEval a t) hh

include hr

private lemma positiveCorootSum_invariant (y : CocharLattice k T)
    (hy : ∀ χ, y (charLatticeEquivOfIff e T T he χ) = y χ) (χ : CharLattice k T) :
    positiveCorootSum T hr hT y (charLatticeEquivOfIff e T T he χ) =
      positiveCorootSum T hr hT y χ := by
  classical
  have := finite_rootSet_subtype T hT
  let := Fintype.ofFinite (rootSet T hT.isTorus)
  let ψ := charLatticeEquivOfIff e T T he
  let s := rootSetEquivOfIff e T T he hT hT
  let f (i : rootSet T hT.isTorus) :=
    if 0 < y i.1 then (weylRootDatum T hr hT).coroot i.1 (ψ χ) else 0
  have hp : positiveCorootSum T hr hT y (ψ χ) = ∑ i, f i := by
    unfold positiveCorootSum
    rw [AddMonoidHom.finsetSum_apply, Finset.sum_filter]
  rw [hp, ← Equiv.sum_comp s f]
  unfold positiveCorootSum
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (s i).1 = ψ i.1 := rfl
  have hv := weylRootDatum_coroot_charLatticeEquivOfIff e T T he hr hT hr hT i.2 (ψ χ)
  rw [show (charLatticeEquivOfIff e T T he).symm (ψ χ) = χ from ψ.symm_apply_apply χ] at hv
  unfold f
  rw [hi]
  unfold ψ
  rw [hy,hv]

include he in
/-- An automorphism preserving T and fixing c fixes the corresponding
sum of positive coroots. -/
theorem positiveCorootSum_fixed_of_stable
    (c d : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough T c) (hd : CocharFactorsThrough T d)
    (hy : cocharLatticeOf T d hd = positiveCorootSum T hr hT (cocharLatticeOf T c hc))
    (h : ∀ t : kˣ, pull e.toBialgHom (cocharEval c t) = cocharEval c t) :
    ∀ t : kˣ, pull e.toBialgHom (cocharEval d t) = cocharEval d t := by
  rw [fixed_through_iff T hT e he d hd, hy]
  exact positiveCorootSum_invariant T hr hT e he _ ((fixed_through_iff T hT e he c hc).mp h)

end AlgebraicGeometry.GroupScheme
