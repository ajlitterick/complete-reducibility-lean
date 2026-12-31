import AlgGroups.Foundations.NormalForms
import AlgGroups.Structure.Classical.OrthogonalReductive
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction

/-! # Special orthogonal specialisation of Example 3.10 -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

open ClassicalForms

variable {D : ClassicalForm k W} (e : W ≃ₗ[k] (Fin d → k))

private lemma so_normal (hq : D.B = D.Q.polarBilin) {n : Type} [Fintype n] [DecidableEq n]
    (q : QuadraticForm k (n → k)) (f : (n → k) ≃ₗ[k] W) (hf : ∀ x, D.Q (f x) = q x)
    (hg : ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k _ (soIdeal k n q) (GLHopf.glPoint g) → g ∈ oGroup k n q)
    (hs : ∀ U : Submodule k (n → k), Orth.SOStable q U → U ≠ ⊥ → U = ⊤) :
    NoSub (natural D e) := by
  let I := soIdeal k n q
  let ρ := stdRep (mkH I)
  let σ := transport f ρ
  have hρ : IsRational σ := transport_rational f (isRational_stdRep _)
  have hp (g : Pt (GLHopf k n ⧸ I)) (x : W) : D.Q (σ g x) = D.Q x := by
    obtain ⟨y,rfl⟩ := f.surjective x
    let m := GLHopf.pointsEquiv k k n (inc I g)
    have hk : KillsIdeal k _ I (GLHopf.glPoint m) := by
      change KillsIdeal k _ I ((GLHopf.pointsEquiv k k n).symm (GLHopf.pointsEquiv k k n (inc I g)))
      rw [MulEquiv.symm_apply_apply]
      exact killsIdeal_kPointsPullHom_mk _ _
    rw [show σ g (f y) = f (m.val.mulVec y) by simp [σ, ρ, stdRep_eq_mulVec, m], hf, hf]
    exact (Orth.mem_oGroup_iff q m).mp (hg m hk) y
  have hc : (action σ).range ≤ classical D e := by
    apply rational_le_component e hρ
    intro g
    refine ⟨?_,hp g⟩
    intro x y
    change D.B (σ g x) (σ g y) = _
    simp only [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hp]
  intro U hu
  obtain ⟨U,rfl⟩ := (Submodule.orderIsoMapComap f).surjective U
  have hσ : Stable σ (Submodule.orderIsoMapComap f U) := by
    intro g x hx
    obtain ⟨p,hp'⟩ := (natural_range D e).ge (hc ⟨g,rfl⟩)
    change action σ g x ∈ _
    rw [← hp']
    exact hu p x hx
  have hU : Orth.SOStable q U := by
    intro x hx v hv
    obtain ⟨g,rfl⟩ := exists_kPointsPullHom_mk_eq I hx
    have hv' := (stable_transport.mp hσ) g v hv
    unfold ρ at hv'
    rw [stdRep_eq_mulVec] at hv'
    exact hv'
  by_cases hb : U = ⊥
  · exact Or.inl (by simp [hb])
  · exact Or.inr (by rw [hs U hU hb]; simp)

omit [IsAlgClosed k] in
private lemma not_two_of_qB (hd : D.B.Nondegenerate) (hq : D.B = D.Q.polarBilin)
    {n : ℕ} (f : (Option (Fin n ⊕ Fin n) → k) ≃ₗ[k] W)
    (hf : ∀ x, D.Q (f x) = qB (Fin n) k x) : (2:k) ≠ 0 := by
  intro h₂
  let v : Option (Fin n ⊕ Fin n) → k := Pi.single none 1
  have hv : (qB (Fin n) k).polarBilin v = 0 :=
    (polarBilin_qB_eq_zero_iff _ _ _).mpr (by simp [v, h₂])
  have h : f v = 0 := by
    apply hd.1
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    have he := DFunLike.congr_fun hv x
    simpa only [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add,
      hf, LinearMap.zero_apply] using he
  have hv' := f.injective (h.trans f.map_zero.symm)
  simpa [v] using congrFun hv' none

lemma noSub_orthogonal [FiniteDimensional k W] (hq : D.B = D.Q.polarBilin)
    (hd : D.B.Nondegenerate) (hn : 3 ≤ Module.finrank k W) : NoSub (natural D e) := by
  have hq' : D.Q.IsNonsingular := by
    intro v hv h
    exact D.regular _ hv fun y => by rw [hq,h,LinearMap.zero_apply]
  obtain ⟨m, ⟨hm, f, hf⟩|⟨hm,f,hf⟩⟩ := exists_linearEquiv_qD_or_qB hq'
  · exact so_normal e hq _ f hf (Orth.mem_oGroup_of_kills_D k)
      (fun _ => Orth.soStable_eq_top_D (by omega))
  · exact so_normal e hq _ f hf (Orth.mem_oGroup_of_kills_B k)
      (fun _ => Orth.soStable_eq_top_B (not_two_of_qB hd hq f hf))

/-- The natural special orthogonal module in dimension at least three,
with nondegenerate polar form, satisfies the hypotheses of the example. -/
theorem orthogonal_action [FiniteDimensional k W] [Nontrivial W]
    (hq : D.B = D.Q.polarBilin) (hd : D.B.Nondegenerate) (hn : 3 ≤ Module.finrank k W) :
    SimpleAction D (natural D e) := by
  have hs := noSub_orthogonal e hq hd hn
  refine ⟨hd,natural_rational D e,natural_preserves D e,hs,?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have ht := hs (k ∙ x) (by intro g y hy; rwa [h]) |>.resolve_left (by
    rw [Submodule.span_singleton_eq_bot]
    exact hx)
  have he := finrank_span_singleton (K := k) hx
  rw [ht, finrank_top] at he
  omega

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
