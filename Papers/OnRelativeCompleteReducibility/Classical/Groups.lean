import Papers.OnRelativeCompleteReducibility.Classical.FormIdeals

/-! # The classical acting groups as closed subgroup schemes -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {J : ClassicalForm k (Fin d → k)} {m l : ℤ}
open Submodule

variable (B : LinearMap.BilinForm k (Fin d → k)) (Qq : QuadraticForm k (Fin d → k))

omit [IsAlgClosed k] in
lemma cochar_spIdeal_iff [Infinite k] :
    CocharFactorsThrough (spIdeal k _ B) c ↔
      ∀ t v w, B (act (atUnit c t) v) (act (atUnit c t) w) = B v w := by
  rw [cocharFactorsThrough_iff_eval_of_infinite]
  apply forall_congr'
  intro t
  unfold atUnit
  generalize cocharEval c t = x
  obtain ⟨g, rfl⟩ := (GLHopf.pointsEquiv k k (Fin d)).symm.surjective x
  change KillsIdeal k _ (spIdeal k _ B) (GLHopf.glPoint g) ↔
    ∀ v w, B (act (ofMatrix k g) v) (act (ofMatrix k g) w) = B v w
  simp only [act_matrix, kills_spIdeal_iff]

omit [IsAlgClosed k] in
lemma cochar_oIdeal_iff [Infinite k] :
    CocharFactorsThrough (oIdeal k _ Qq) c ↔
      ∀ t v, Qq (act (atUnit c t) v) = Qq v := by
  rw [cocharFactorsThrough_iff_eval_of_infinite]
  apply forall_congr'
  intro t
  unfold atUnit
  generalize cocharEval c t = x
  obtain ⟨g, rfl⟩ := (GLHopf.pointsEquiv k k (Fin d)).symm.surjective x
  change KillsIdeal k _ (oIdeal k _ Qq) (GLHopf.glPoint g) ↔
    ∀ v, Qq (act (ofMatrix k g) v) = Qq v
  simp only [act_matrix, kills_oIdeal_iff]

omit [IsAlgClosed k] in
lemma classicalActions_of_iff (I : Ideal (GLHopf k (Fin d))) [I.IsHopfIdeal k]
    (he : ∀ c, CocharFactorsThrough I c ↔ PreservesForm J c) :
    ClassicalActions J (ClosedSubgroupScheme.ofHopfIdeal k _ I) := by
  constructor
  · intro a
    apply (he _).mp
    exact (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff I _).mp ⟨a, rfl⟩
  · intro U W hp c hc
    rw [ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff, he]
    exact fun t => hp.isometry (hc t)

omit [IsAlgClosed k] in
theorem classicalActions_sp [Infinite k] (ha : B.IsAlt) (hn : B.Nondegenerate) :
    ClassicalActions (ClassicalForm.symplectic B ha hn)
      (ClosedSubgroupScheme.ofHopfIdeal k _ (spIdeal k _ B)) := by
  apply classicalActions_of_iff
  intro c
  rw [cochar_spIdeal_iff]
  exact ⟨fun h t => ⟨h t, fun _ => rfl⟩, fun h t => (h t).1⟩

omit [IsAlgClosed k] in
theorem preservesForm_iff_quadratic [Infinite k] (hq : RegularQuadratic Qq) :
    CocharFactorsThrough (oIdeal k _ Qq) c ↔
      PreservesForm (ClassicalForm.quadratic Qq hq) c := by
  rw [cochar_oIdeal_iff]
  refine ⟨fun h t => ⟨?_, h t⟩, fun h t => (h t).2⟩
  intro x y
  change Qq.polarBilin _ _ = Qq.polarBilin x y
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h]

omit [IsAlgClosed k] in
theorem classicalActions_o [Infinite k] (hq : RegularQuadratic Qq) :
    ClassicalActions (ClassicalForm.quadratic Qq hq)
      (ClosedSubgroupScheme.ofHopfIdeal k _ (oIdeal k _ Qq)) :=
  classicalActions_of_iff _ fun _ => preservesForm_iff_quadratic _ hq

theorem classicalActions_so (hq : RegularQuadratic Qq) :
    ClassicalActions (ClassicalForm.quadratic Qq hq)
      (ClosedSubgroupScheme.ofHopfIdeal k _ (soIdeal k _ Qq)) :=
  classicalActions_of_iff _ fun c =>
    (cochar_soIdeal_iff Qq c).trans (preservesForm_iff_quadratic _ hq)

end AlgebraicGeometry.GroupScheme.«GL»
