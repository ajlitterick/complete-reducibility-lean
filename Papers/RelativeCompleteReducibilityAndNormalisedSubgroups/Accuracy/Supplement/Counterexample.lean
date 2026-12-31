import Mathlib.FieldTheory.RatFunc.Degree
import CompleteReducibility.DoubleCentraliser
import CompleteReducibility.Relative.Descent.Conjugacy
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Supplement.FiniteSubgroups

/-! # Obstruction to Lemma 7.1 with a reduced F-defined supplement

Take the actor K to be the identity component of the ambient group G.
Then N = G and C = K. In characteristic two, for a nonsquare parameter
a, every reduced finite F-defined subgroup lies in the identity component.
Any supplement with finite intersection with C would be finite.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct Pointwise
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

open Obstruction

private theorem finite_of_inf {G : Type u} [Group G] (H K : Subgroup G) [K.FiniteIndex]
    (h : Finite (H ⊓ K : Subgroup G)) : Finite H := by
  apply (finite_iff_finite_and_finiteIndex (K.subgroupOf H)).mpr
  refine ⟨?_,inferInstance⟩
  let f : K.subgroupOf H → (H ⊓ K : Subgroup G) :=
    fun z => ⟨z.val.val,z.val.property,z.property⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : (H ⊓ K : Subgroup G) => z.val) he))

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  [IsAlgClosed k] [CharP k 2] (a : Fˣ)
local notation:max "Gr" => (k ⊗[F] Coords a)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "Z" I:max => killSubgroup (k := k) I
local notation "K" => identityComponentIdeal k (k ⊗[F] Coords a)

private theorem no_reduced_supplement (ha : ∀ b : F, b^2 ≠ a.val) :
    ¬∃ M : Subgroup (Pt Gr),
      IsDefinedOver F (M.map (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).toMonoidHom) ∧
      Finite (M ⊓ Z K : Subgroup (Pt Gr)) ∧
      (⊤ : Subgroup (Pt Gr)) = (M ⊔ Z K) := by
  rintro ⟨M,hm,hf,he⟩
  have : (Z K).FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  have := finite_of_inf M (Z K) hf
  obtain ⟨J,hJ⟩ := hm.2
  rw [algPoints,comap_map_eq_self_of_injective Spec.mapMulEquiv.injective] at hJ
  have hl := finite_defined_le a M ha ⟨J,hJ⟩
  rw [sup_of_le_right hl] at he
  have ho : g a (true,(1 : kˣ),1) ∈ Z K := he.le (mem_top _)
  exact (by decide : true ≠ false) ((g_mem a _).mp ho)

/-- Counterexample to Lemma 7.1. The hypotheses of the lemma hold.
There is no F-defined reduced closed supplement even if we drop
reductivity and the prescription of the identity component. -/
theorem lemma_7_1_obstruction (ha : ∀ b : F, b^2 ≠ a.val) :
    let I := (identityComponentIdeal k (Gr ⧸ K)).comap (Ideal.Quotient.mk K)
    let N := normaliserPoints k I
    let C := centraliserPoints k I
    let e := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).toMonoidHom
    IsReductive k (Spec[k] Gr) ∧ IsReductive k (Spec[k] (Gr ⧸ K)) ∧
      IsDefinedOver F ((ClosedSubgroupScheme.ofHopfIdeal k Gr K).pointsSubgroup (baseSpec k)) ∧
      I = K ∧ N = ⊤ ∧ C = Z K ∧ IsDefinedOver F (N.map e) ∧ IsDefinedOver F (C.map e) ∧
      ¬∃ M : Subgroup (Pt Gr), IsDefinedOver F (M.map e) ∧
        Finite (M ⊓ C : Subgroup (Pt Gr)) ∧
        (N : Set (Pt Gr)) = (M : Set (Pt Gr)) * (C : Set (Pt Gr)) := by
  intro I N C e
  have hi : I = K := by
    have hz := (connectedSpace_spec_iff_identityComponentIdeal_eq_bot k (Gr ⧸ K)).mp
      ((connectedSpace_spec_iff_isDomain k (Gr ⧸ K)).mpr inferInstance)
    ext x
    rw [Ideal.mem_comap,hz,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
  have hn : N = ⊤ := by rw [show N = normaliserPoints k I from rfl,hi,normaliser]
  have hc : C = Z K := by rw [show C = centraliserPoints k I from rfl,hi,centraliser]
  have hr := reductive (k := k) a
  have hd := component_defined (k := k) a
  refine ⟨hr,isReductive_quotient_identityComponentIdeal hr,hd,hi,hn,hc,?_,?_,?_⟩
  · rw [hn,map_top_of_surjective _ Spec.mapMulEquiv.surjective]
    have h := defined_top (F := F) hr
    rwa [ClosedSubgroupScheme.top_pointsSubgroup] at h
  · rw [hc,← algPoints_ofHopf K,algPoints,map_comap_eq_self_of_surjective
      Spec.mapMulEquiv.surjective]
    exact hd
  · rw [hn,hc]
    rintro ⟨M,hm,hf,he⟩
    apply no_reduced_supplement (k := k) a ha
    refine ⟨M,hm,hf,top_unique ?_ |>.symm⟩
    intro x hx
    have h : x ∈ (M : Set (Pt Gr)) * (Z K : Set (Pt Gr)) := he ▸ hx
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    exact mul_mem (mem_sup_left hp) (mem_sup_right hq)

/-- Explicit ground field and parameter. -/
theorem lemma_7_1_parameter :
    CharP (AlgebraicClosure (RatFunc (ZMod 2))) 2 ∧
    ∃ a : (RatFunc (ZMod 2))ˣ, ∀ b : RatFunc (ZMod 2), b^2 ≠ a.val := by
  refine ⟨inferInstance,?_⟩
  refine ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero,fun b h => ?_⟩
  change b^2 = RatFunc.X at h
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at h
    exact RatFunc.X_ne_zero h.symm
  have ht := congrArg RatFunc.intDegree h
  rw [sq,RatFunc.intDegree_mul hb hb,RatFunc.intDegree_X] at ht
  omega

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
