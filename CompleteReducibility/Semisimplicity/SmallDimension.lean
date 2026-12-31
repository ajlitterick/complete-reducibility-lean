import CompleteReducibility.Semisimplicity.Derived

/-! # Bate–Herpel–Martin–Röhrle, Theorem 1.3, from Serre's height theorem

Jantzen's theorem gives semisimplicity for the ambient connected group
in dimension at most p. Split off simple summands and apply the result
for simple modules to each of them. This removes the condition on the
number of components of the subgroup in the averaging proof. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "ev" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

private theorem split_small (hr : IsReductive k (Spec[k] A))
    (Y : Subgroup Pt) (hc : IsGCompletelyReducible k A (Y.map (ev).toMonoidHom))
    {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k Pt W) (hρ : IsRational ρ) (hd : Module.finrank k W ≤ p) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  generalize he : Module.finrank k W = d at hd
  induction d using Nat.strong_induction_on generalizing W with
  | ind d ih =>
    rcases subsingleton_or_nontrivial W with hw | hw
    · refine Representation.isSemisimpleRepresentation_of_exists_projection fun U _ =>
        ⟨0,fun _ => U.zero_mem, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
    by_cases hs : NoSub ρ
    · exact simple_reductive hr ρ hρ hs (he.le.trans hd) Y hc
    unfold NoSub at hs
    push Not at hs
    obtain ⟨U,hU,h0,h1⟩ := hs
    let S : Subrepresentation ρ := ⟨U,hU⟩
    obtain ⟨T,hT⟩ := (hρ.semisimple_small p hr (he.le.trans hd)).exists_isCompl S
    have htop : T.toSubmodule ≠ ⊤ := by
      intro hz
      have hi : U ⊓ T.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
      rw [hz,inf_top_eq] at hi
      exact h0 hi
    have hh (R : Subrepresentation ρ) (hR : R.toSubmodule ≠ ⊤) :
        ((subRepOf R).restrict Y).IsSemisimpleRepresentation := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hR)
      rw [finrank_top,he] at hlt
      exact ih _ hlt _ (isRational_subRepOf hρ R) rfl (hlt.le.trans hd)
    refine semisimple_of_sum (hh S h1) (hh T htop) S.toSubmodule.subtype T.toSubmodule.subtype
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro w
    have hsum : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule hT.sup_eq_top
    obtain ⟨x,hx,y,hy,he'⟩ := Submodule.mem_sup.mp (hsum.ge (show w ∈ (⊤ : Submodule k W) from trivial))
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,he'⟩

/-- **BHMR Theorem 1.3**. The module and the field can lie in different universes. -/
theorem small_dimension (hr : IsReductive k (Spec[k] A))
    {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k Pt W) (hρ : IsRational ρ) (hd : Module.finrank k W ≤ p)
    (Y : Subgroup Pt) (hc : IsGCompletelyReducible k A (Y.map (ev).toMonoidHom)) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  let b := Module.finBasis k W
  obtain ⟨f,hf⟩ := exists_glHopf hρ b
  have hs := split_small hr Y hc (stdRep f) (isRational_stdRep _) (by simpa using hd)
  exact hs.of_injective b.equivFun.toLinearMap b.equivFun.injective fun y w => (hf y.val w).symm

end AlgebraicGeometry.GroupScheme.BHMR
