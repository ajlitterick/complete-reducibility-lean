import AlgGroups.Foundations.Specialisation.SpreadSeparable

/-! # A simultaneous separable specialisation -/

open Polynomial

universe u

namespace FrobeniusDescent

variable {F k K L : Type u} [Field F] [Field k] [Algebra F k] [Field K] [Algebra F K]
  [Field L] [Algebra K L]

variable [Algebra F L] [IsScalarTower F K L] [IsAlgClosed k]

theorem specialise_family [Algebra.IsSeparable K L]
    (hD : ∀ D : Subalgebra F K, D.FG → Nonempty (D →ₐ[F] F)) (s : Finset L) :
    ∃ B : Subalgebra F L, (s : Set L) ⊆ B ∧
      ∃ g : B →ₐ[F] k, ∀ x : B, x.val ∈ s → IsSeparable F (g x) := by
  classical
  choose t ht using fun x : s => spread_root F (Algebra.IsSeparable.isSeparable K x.val)
  let u : Finset K := Finset.univ.biUnion t
  let D := Algebra.adjoin F (u : Set K)
  have hd : D.FG := ⟨u,rfl⟩
  have : Algebra.FiniteType F D := D.fg_iff_finiteType.mp hd
  have he (x : s) : (t x : Set K) ⊆ D :=
    fun a ha => Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,ha⟩)
  obtain ⟨f⟩ := hD D hd
  let B := Algebra.adjoin D (s : Set L)
  have hi : Algebra.IsIntegral D B := by
    apply Algebra.IsIntegral.adjoin
    intro x hx
    obtain ⟨q,hm,_,hz⟩ := ht ⟨x,hx⟩ D (he _)
    exact ⟨q,hm,hz⟩
  have : Algebra.FiniteType F B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType F D)
      (inferInstance : Algebra.FiniteType D B)
  obtain ⟨g,hg⟩ := extend_integral (B := B) (k := k) f
  refine ⟨B.restrictScalars F,(Algebra.subset_adjoin (R := ↥D) (s := (s : Set L))),g,?_⟩
  suffices h : ∀ x : B, x.val ∈ s → IsSeparable F (g x) from fun x hx => h x hx
  intro x hx
  obtain ⟨q,_,hs,hz⟩ := ht ⟨x,hx⟩ D (he _)
  apply specialise_root f g hg hs
  exact Subtype.ext ((aeval_subalgebra_coe q B x).trans hz)

end FrobeniusDescent
