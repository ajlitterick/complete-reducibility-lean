import Papers.OnRelativeCompleteReducibility.G2.Flags.Invariant
import Papers.OnRelativeCompleteReducibility.GL.Levis.QuotientReductive

/-! # Reductivity of the split form stabiliser in every characteristic -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

open Submodule

lemma radical_ne_top : perp (⊤ : Space k) ≠ ⊤ := by
  intro h
  have hm : axis k 0 ∈ perp ⊤ := h.symm ▸ mem_top
  simpa using congrFun ((polar_radical _).mp hm).1 0

lemma radical_anisotropic (hr : x ∈ perp ⊤) (hq : q x = 0) : x = 0 := by
  have he := ((polar_radical _).mp hr).1
  rw [he,q_smul] at hq
  have h3 : x 3 = 0 := by simpa [q] using hq
  rw [he,h3,zero_smul]

lemma Preserves.eq_of_sub_mem_radical {u : Transform k} (hu : Preserves u)
    (h : u x - x ∈ perp ⊤) : u x = x := by
  have he := h x mem_top
  rw [polar,add_comm x,sub_add_cancel,hu.quad] at he
  exact sub_eq_zero.mp (radical_anisotropic h (by linear_combination -he))

lemma Invariant.le_radical (h : Invariant U) (ht : U ≠ ⊤) : U ≤ perp ⊤ :=
  fun _ hx => (polar_radical _).mpr (h.middle ht hx)

/-- The natural module modulo its polar radical is simple and detects
every geometric point. This covers characteristic two uniformly. -/
theorem splitGroup_reductive [IsAlgClosed k] : (splitGroup k).IsReductive k := by
  refine reductive_of_simple_quotient (formIdeal k) (perp ⊤) rfl radical_ne_top ?_ ?_ ?_
  · rintro _ rfl g hg x hx
    rwa [((splitGroup_points k g).mp hg).fix_radical hx]
  · intro W hw hle
    by_contra ht
    exact hle.not_ge (((splitGroup_points k).stable_iff.mp hw).le_radical ht)
  · intro g hg h
    exact LinearEquiv.ext fun v =>
      ((splitGroup_points k g).mp hg).eq_of_sub_mem_radical (h v)

end SplitG2
