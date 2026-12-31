import ReductiveReps.Clifford
import ReductiveReps.LowHeight.FactorCover
import ReductiveReps.LowHeight.LinkedSections
import ReductiveReps.ScalarExtension
import ReductiveReps.SimpleFactors
import ReductiveReps.Weights.Linearise

/-!
# Reduction to simply connected groups of simple type

Use the simply connected cover of the derived subgroup of a Levi
subgroup for each component. The image contains the simple factor.
Clifford's theorem therefore gives the required semisimplicity for
that factor.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "Φ" => rootSet I hT.isTorus

/-- The induction step allows all groups with at most `n` roots. -/
def SimpleCase (k : Type u) [Field k] [IsAlgClosed k] (p n : ℕ) : Prop :=
  ∀ {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
    {hr' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J},
    IsSimplyConnected J hr' hT' → ∀ {t : SimpleDynkinType}, t.IsCanonical →
    IsOfDynkinType J hr' hT' t → Nat.card (rootSet J hT'.isTorus) ≤ n →
    ∃ b' : (reductiveRootDatum J hr' hT').Base, NoLinks b' p

/-- Induction hypothesis for a proper Levi subgroup. -/
def Smaller (k : Type u) [Field k] [IsAlgClosed k] (p n : ℕ) : Prop :=
  ∀ {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
    {hr' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J},
    Nat.card (rootSet J hT'.isTorus) < n →
    ∀ b' : (reductiveRootDatum J hr' hT').Base, NoLinks b' p

local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem noLinks_of_simple {p n : ℕ} (hs : SimpleCase k p n)
    (hn : Nat.card (rootSet I hT.isTorus) ≤ n) : NoLinks b p := by
  refine noLinks_of_semisimple fun m σ hσ hp => ?_
  let e := Module.finBasis k (Fin m → k)
  obtain ⟨s,he⟩ := exists_glHopf hσ e
  have hf : (stdComodule s).rep.IsSemisimpleRepresentation := by
    refine Comodule.isSemisimpleRepresentation_of_simpleFactors I hr hT _ fun C => ?_
    obtain ⟨α,hα,rfl⟩ := rootCompOf_surjective C
    let i : Φ := ⟨α,hα⟩
    obtain ⟨B,_,_,_,_,hr',J,_,_,hT',f,hle,hsc,⟨t,ht,hD⟩,hiso,hle'⟩ := exists_factor_cover
      (hr := hr) (hT := hT) i
    have hb : Nat.card (rootSet J hT'.isTorus) ≤ n := by
      have := finite_rootSet_subtype I hT
      rw [← Nat.card_congr (hiso.1.equiv _)]
      exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hn
    obtain ⟨b',hb'⟩ := hs hsc ht hD hb
    let τ : Representation k (WithConv (B →ₐ[k] k)) (Fin m → k) := σ.comp (pull f)
    have hτ : IsRational τ := by
      intro l v
      obtain ⟨a,ha⟩ := hσ l v
      exact ⟨f a,fun x => ha (pull f x)⟩
    have hss := semisimple_of_noLinks hb' hτ (below_pull hiso b' hσ hp)
    let Y := simpleFactorPoints I hr hT (rootCompOf I hr hT hα)
    have : (Y.comap (pull f)).Normal := (simpleFactorPoints_normal I hr hT _).comap _
    have hy : (σ.restrict Y).IsSemisimpleRepresentation := by
      refine (hss.restrict_normal (Y.comap (pull f))).of_same_operators
        (fun x => ⟨⟨pull f x,x.2⟩,rfl⟩) fun y => ?_
      obtain ⟨x,hx⟩ := hle' y.2
      exact ⟨⟨x,show pull f x ∈ Y from hx.symm ▸ y.2⟩,congrArg σ hx⟩
    exact hy.of_injective e.equivFun.symm.toLinearMap e.equivFun.symm.injective
      fun g v => (equivariant_symm e.equivFun he g v).symm
  exact hf.of_injective e.equivFun.toLinearMap e.equivFun.injective fun g v => (he g v).symm

end AlgebraicGeometry.GroupScheme.LowHeight
