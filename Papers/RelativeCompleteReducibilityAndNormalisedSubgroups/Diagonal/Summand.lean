import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.BlockTest
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Normaliser

/-! # An orthogonal summand and the action of its normaliser -/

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

open Subgroup

variable {Y : Type*} [AddCommGroup Y] [Module k Y]
  {D : ClassicalForm k W} {E : ClassicalForm k X} {J : ClassicalForm k Y}
  {m : ℕ} {b : W ≃ₗ[k] (Fin m → k)} {a : (W × X) ≃ₗ[k] Y}

/-- An orthogonal splitting with a distinguished first summand. The
two orders of the summands give the groups K₁ and K₂. -/
structure Summand (D : ClassicalForm k W) (E : ClassicalForm k X)
    (J : ClassicalForm k Y) (a : (W × X) ≃ₗ[k] Y) : Prop where
  nd : E.B.Nondegenerate
  bil : ∀ z t, J.B (a z) (a t) = D.B z.1 t.1 + E.B z.2 t.2
  quad : ∀ z, J.Q (a z) = D.Q z.1 + E.Q z.2

/-- The block inclusion into GL of the whole space. -/
def block (a : (W × X) ≃ₗ[k] Y) : (W ≃ₗ[k] W) →* (Y ≃ₗ[k] Y) where
  toFun g := rebase a (g.prodCongr (LinearEquiv.refl k X))
  map_one' := (rebase a).map_one
  map_mul' x y := (rebase a).map_mul (x.prodCongr (LinearEquiv.refl k X))
    (y.prodCongr (LinearEquiv.refl k X))

omit [IsAlgClosed k] in
@[simp] lemma block_apply (g : W ≃ₗ[k] W) (z : W × X) :
    block a g (a z) = a (g z.1,z.2) := by
  change a (g (a.symm (a z)).1,(a.symm (a z)).2) = _
  rw [a.symm_apply_apply]

lemma block_embedding (b : W ≃ₗ[k] (Fin m → k)) (a : (W × X) ≃ₗ[k] Y) :
    BlockEmbedding b (block a) := by
  refine ⟨transport_rational a (prod_rational (coord_rational b)
    (trivial_rational (W := X))),a.toLinearMap.comp (LinearMap.inl k W X),
    (LinearMap.fst k W X).comp a.symm.toLinearMap,?_⟩
  intro g x
  simp

namespace Summand
variable (h : Summand D E J a) (s : SimpleAction D (natural D b))

include h

omit [IsAlgClosed k] in
lemma block_isometry {g : W ≃ₗ[k] W} (hg : g ∈ isometries D) : block a g ∈ isometries J := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    rw [LinearEquiv.coe_toLinearMap,block_apply,block_apply,h.bil,h.bil]
    exact congrArg (· + E.B x.2 y.2) (hg.1 _ _)
  · intro x
    obtain ⟨x,rfl⟩ := a.surjective x
    rw [LinearEquiv.coe_toLinearMap,block_apply,h.quad,h.quad]
    exact congrArg (· + E.Q x.2) (hg.2 _)

lemma block_le (b : W ≃ₗ[k] (Fin m → k)) (e : Y ≃ₗ[k] (Fin d → k)) :
    (classical D b).map (block a) ≤ classical J e := by
  let ρ := natural D b
  let τ := (block a).comp (action ρ)
  have ht : IsRational (linear τ) := transport_rational a (prod_rational
    (natural_rational D b) (trivial_rational (W := X)))
  have hh := rational_le_component e ht (S := isometries J) (fun g =>
    h.block_isometry (natural_preserves D b g))
  rw [action_linear] at hh
  rw [← natural_range,← MonoidHom.range_comp]
  exact hh

omit h in
lemma fixed_zero (s : SimpleAction D (natural D b))
    {x : W} (hv : ∀ g ∈ classical D b, g x = x) : x = 0 := by
  let K := classical D b
  let F : Submodule k W :=
    { carrier := {x | ∀ g ∈ K, g x = x}
      zero_mem' := fun g _ => g.map_zero
      add_mem' := fun hx hy g hg => by rw [map_add,hx g hg,hy g hg]
      smul_mem' := fun r _ hx g hg => by rw [map_smul,hx g hg] }
  have he (g : Pt (classicalRing D b)) (x : W) (hx : x ∈ F) :
      natural D b g x = x := hx _ ((natural_range D b).le ⟨g,rfl⟩)
  have hF : F = ⊥ := by
    refine (s.simple F (fun g x hx => (he g x hx).symm ▸ hx)).resolve_right ?_
    intro ht
    obtain ⟨g,y,hy⟩ := s.moves
    exact hy (he g y (by rw [ht]; exact mem_top))
  exact (Submodule.mem_bot _).mp (show x ∈ (⊥ : Submodule k W) from hF ▸ (show x ∈ F from hv))

include s

omit h in
lemma fixed_complement {n : Y ≃ₗ[k] Y}
    (hn : n ∈ normalizer ((classical D b).map (block a) : Set _)) (y : X) :
    ∃ z : X, n (a (0,y)) = a (0,z) := by
  obtain ⟨⟨u,v⟩,hu⟩ := a.surjective (n (a (0,y)))
  have he : u = 0 := by
    apply fixed_zero s
    intro g hg
    obtain ⟨g',_,hg'⟩ := (mem_normalizer_iff.mp
      ((normalizer _).inv_mem hn) _).mp (show block a g ∈ (classical D b).map (block a)
        from ⟨g,hg,rfl⟩)
    have h₁ : block a g * n = n * block a g' := by rw [hg']; group
    have h₂ := DFunLike.congr_fun h₁ (a (0,y))
    rw [mul_apply_eq_comp,mul_apply_eq_comp,← hu,block_apply,block_apply] at h₂
    have he' : a (g u,v) = a (u,v) := by simpa [hu] using h₂
    exact congrArg Prod.fst (a.injective he')
  subst u
  exact ⟨v,hu.symm⟩

lemma active {n : Y ≃ₗ[k] Y} (hi : n ∈ isometries J)
    (hn : n ∈ normalizer ((classical D b).map (block a) : Set _)) (x : W) :
    ∃ z : W, n (a (x,0)) = a (z,0) := by
  obtain ⟨⟨u,v⟩,hu⟩ := a.surjective (n (a (x,0)))
  have hv : v = 0 := by
    apply h.nd.1
    intro y
    obtain ⟨t,ht⟩ := fixed_complement s ((normalizer _).inv_mem hn) y
    have he := hi.1 (a (x,0)) (a (0,t))
    have ht' := (n.symm_apply_eq.mp ht).symm
    rw [LinearEquiv.coe_toLinearMap, ← hu,ht'] at he
    simpa [h.bil] using he
  subst v
  exact ⟨u,hu.symm⟩

end Summand

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
