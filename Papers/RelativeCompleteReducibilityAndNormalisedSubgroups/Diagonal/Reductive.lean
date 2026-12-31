import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Embeddings

/-! # Reductivity of the ambient classical group in Example 3.10 -/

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

variable {D : ClassicalForm k W} {E : ClassicalForm k X}

omit [IsAlgClosed k] in
lemma axis_compl : IsCompl (0 : W →ₗ[k] X).graph (vertical k W X) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · exact fun x hx hy => Prod.ext hy hx
  · exact fun z _ => Submodule.mem_sup.mpr ⟨(z.1,0), rfl, (0,z.2), rfl, by simp⟩

omit [IsAlgClosed k] in
lemma vertical_orthogonal (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E) :
    (orthSum hd he h).B.orthogonal (vertical k W X) = (0 : W →ₗ[k] X).graph := by
  ext z
  constructor
  · intro hz
    apply he.2
    intro x
    simpa using BilinForm.mem_orthogonal_iff.mp hz (0,x) rfl
  · intro hz x hx
    change D.B x.1 z.1 + E.B x.2 z.2 = 0
    simp [mem_vertical.mp hx, show z.2 = 0 from hz]

omit [IsAlgClosed k] in
lemma horizontal_orthogonal (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E) :
    (orthSum hd he h).B.orthogonal (0 : W →ₗ[k] X).graph = vertical k W X := by
  ext z
  constructor
  · intro hz
    apply hd.2
    intro x
    simpa using BilinForm.mem_orthogonal_iff.mp hz (x,0) rfl
  · intro hz x hx
    change D.B x.1 z.1 + E.B x.2 z.2 = 0
    simp [mem_vertical.mp hz, show x.2 = 0 from hx]

omit [IsAlgClosed k] in
lemma orthogonal_stable {S : Subgroup (W ≃ₗ[k] W)} (h : S ≤ isometries D)
    {U : Submodule k W} (hs : ∀ g ∈ S, ∀ x ∈ U, g x ∈ U) :
    ∀ g ∈ S, ∀ x ∈ D.B.orthogonal U, g x ∈ D.B.orthogonal U := by
  intro g hg x hx y hy
  have hxy : D.B (g.symm y) x = 0 := hx _ (hs _ (S.inv_mem hg) _ hy)
  simpa [hxy] using (h hg).1 (g.symm y) x

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {σ : Representation k (WithConv (A →ₐ[k] k)) X}

theorem sum_reductive (e : (W × X) ≃ₗ[k] (Fin d → k)) (hd : D.B.Nondegenerate)
    (he : E.B.Nondegenerate) (h : SameKind D E)
    (hr : IsRational ρ) (hs : IsRational σ) (hρ : ∀ g, Preserves D (ρ g))
    (hσ : ∀ g, Preserves E (σ g)) (h₁ : NoSub ρ) (h₂ : NoSub σ)
    (hne : ∃ g x, ρ g x ≠ x) : ClassicalReductive (orthSum hd he h) e := by
  apply reductive_of_complements
  intro U hU
  by_cases hb : U = ⊥
  · exact ⟨⊤, hb.symm ▸ isCompl_bot_top, fun _ _ _ _ => mem_top⟩
  by_cases ht : U = ⊤
  · subst U
    refine ⟨⊥, isCompl_top_bot, ?_⟩
    intro g _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  have hu : Stable (ρ.prod σ) U :=
    fun g => hU _ (prod_le e hd he h hr hs hρ hσ ⟨g,rfl⟩)
  refine ⟨_, ?_, orthogonal_stable (classical_le _ _) hU⟩
  rcases vertical_or_graph h₁ h₂ hu hb ht with rfl|⟨f,rfl,hf⟩
  · rw [vertical_orthogonal]
    exact axis_compl.symm
  by_cases hf₀ : f = 0
  · subst f
    rw [horizontal_orthogonal]
    exact axis_compl
  obtain ⟨g,x,hgx⟩ := hne
  have hfix : f x = f (ρ g x) := hU _ (left_le e hd he h hr hρ g) (x,f x) rfl
  exact (hgx ((bijective_of_intertwine h₁ h₂ hf hf₀).1 hfix.symm)).elim

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
