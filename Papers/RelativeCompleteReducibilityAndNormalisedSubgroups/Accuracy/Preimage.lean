import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Component

/-! # The four printed equalities of Lemma 6.1(1)–(2) at the trivial cocharacter -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk T) (identityComponentIdeal k (A ⧸ T))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "Cₙ" => Subgroup.comap (inc Rₙ) (centraliserPoints k I₀)
local notation:max "V₀" B:max => killSubgroup (k := k) (identityComponentIdeal k B)
local notation "qₙ" => Bialgebra.Quotient.mkBialgHom (R := k) Rₙ

variable (k) in
/-- In the SL₂ example, P and L record the parts of the two ambient identity
components in N, using the trivial cocharacter. Both images are too large,
and both inverse images are too small. -/
theorem lemma_6_1_1_2_counterexample :
    IsDomain A ∧ IsReductive k (Spec[k] A) ∧ IsMaxTorusIdeal k A T ∧
    IsReductive k (Spec[k] (A ⧸ T)) ∧
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] (A ⧸ Rₙ)),
      Function.Surjective (pull π) ∧ (pull π).ker = Cₙ ∧
      kerIdeal π = vanishingIdeal k (A ⧸ Rₙ) (pull π).ker ∧
      let c := trivialCocharacter k (Spec[k] (A ⧸ Rₙ))
      let P := (parSubgroup k k (cocharPush qₙ c) ⊓ V₀ A).comap (inc Rₙ)
      let L := (leviSubgroup k k (cocharPush qₙ c) ⊓ V₀ A).comap (inc Rₙ)
      let P' := parSubgroup k k (cocharPush π c) ⊓ V₀ B
      let L' := leviSubgroup k k (cocharPush π c) ⊓ V₀ B
      (∀ t, inc Rₙ (cocharEval c t) ∈ D) ∧
      P' < P.map (pull π) ∧ L' < L.map (pull π) ∧
      P'.comap (pull π) < P ∧ L'.comap (pull π) < L := by
  obtain ⟨hG,hT,hK,_,_,_,B,_,_,_,_,π,_,hs,hk,hi,_,hidx,_⟩ :=
    theorem_4_3_1_counterexample k
  refine ⟨inferInstance,hG,hT,hK,B,inferInstance,inferInstance,inferInstance,inferInstance,
    π,hs,hk,hi,?_⟩
  intro c P L P' L'
  have hc (t : kˣ) : cocharEval c t = 1 := cocharEval_trivialCocharacter t
  have hz := (connectedSpace_spec_iff_identityComponentIdeal_eq_bot k A).mp
    ((connectedSpace_spec_iff_isDomain k A).mpr inferInstance)
  have ha (x : Npts) : x ∈ L := by
    refine ⟨(mem_leviSubgroup_iff_commute _ _).mpr fun t => ?_,(mem_killSubgroup_iff _ _).mpr ?_⟩
    · rw [push_eval,hc,map_one,one_mul,mul_one]
    · intro a ha
      rw [hz,Ideal.mem_bot] at ha
      rw [ha,map_zero]
  have hl : L = ⊤ := top_unique fun x _ => ha x
  have hp : P = ⊤ := top_unique fun x _ =>
    ⟨leviSubgroup_le_parSubgroup _ _ (ha x).1,(ha x).2⟩
  have hm : (⊤ : Subgroup Npts).map (pull π) = ⊤ := by
    rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
  have hlt : V₀ B < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    have hx := relIndex_eq_one.mpr (show (⊤ : Subgroup Npts).map (pull π) ≤ V₀ B by rw [h];exact le_top)
    exact (by decide : (2 : ℕ) ≠ 1) (hidx.symm.trans hx)
  have hpre : (V₀ B).comap (pull π) < ⊤ :=
    lt_top_iff_ne_top.mpr fun h => hlt.not_ge (hm ▸ map_le_iff_le_comap.mpr h.ge)
  rw [hp,hl,hm]
  exact ⟨fun t => by rw [hc,map_one];exact one_mem _,lt_of_le_of_lt inf_le_right hlt,
    lt_of_le_of_lt inf_le_right hlt,lt_of_le_of_lt (comap_mono inf_le_right) hpre,
    lt_of_le_of_lt (comap_mono inf_le_right) hpre⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
