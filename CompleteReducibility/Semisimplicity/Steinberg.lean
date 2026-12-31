import CompleteReducibility.Semisimplicity.Frobenius
import CompleteReducibility.Semisimplicity.Tensor

/-! # BHMR Theorem 1.3 on a simple module for the simply connected cover

Remove a nontrivial Frobenius-twisted restricted factor by Steinberg's
tensor product theorem. Its height bound gives semisimplicity on Y.
The remaining factor has smaller dimension, so induction applies. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "ev" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

theorem simple (hf : HasFundamental b)
    (Y : Subgroup Pt) (hc : IsGCompletelyReducible k A (Y.map (ev).toMonoidHom))
    {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k Pt W) (hρ : IsRational ρ) (hs : NoSub ρ)
    {lam} (hl : IsHighest b ρ lam) (hd : Module.finrank k W ≤ p) :
    (ρ.restrict Y).IsSemisimpleRepresentation := by
  generalize hd' : Module.finrank k W = d at hd
  induction d using Nat.strong_induction_on generalizing W lam with
  | ind d ih =>
    by_cases h0 : ∀ i ∈ b.support, (weylRootDatum I hr hT).coroot i.1 lam = 0
    · have hres : Restricted b p lam := by
        intro i hi
        rw [h0 i hi]
        exact ⟨le_rfl,by exact_mod_cast (Fact.out : p.Prime).pos⟩
      exact hρ.semisimple_restrict_of_belowSerreBound (LowHeight.restricted_bound hρ hl hres (hd'.le.trans hd)) hc
    push Not at h0
    obtain ⟨s,mu,nu,m,n,R,S,_,⟨hR,_,hmu,hres,hnz⟩,⟨hS,hS',hnu⟩,e,he⟩ :=
      hf.exists_equiv_twist_tprod p hρ hs hl h0
    have hm : 2 ≤ m := by simpa using two_le_of_label hmu hnz
    have hn : 0 < n := by
      obtain ⟨w,_,hw⟩ := (Submodule.ne_bot_iff _).mp hnu.ne_bot
      have : Nontrivial (Fin n → k) := ⟨w,0,hw⟩
      simpa using (Module.finrank_pos (R := k) (M := Fin n → k))
    have heq : d = m * n := by
      rw [← hd',e.finrank_eq,Module.finrank_tensorProduct,finrank_twist]
      simp
    have hm' : m ≤ p := by nlinarith
    have hn' : n < d := by nlinarith
    have ht := twisted_restricted hR hmu hres (by simpa using hm') Y hc s
    have hs' := ih n hn' S hS hS' hnu (by simp) (by omega)
    have ht' := tensor ht hs' (by simpa [finrank_twist] using hm)
      (by simpa using hn) (by simpa [finrank_twist,← heq] using hd)
    exact ht'.of_injective e.toLinearMap e.injective fun g x => (he g.val x).symm

end AlgebraicGeometry.GroupScheme.BHMR
