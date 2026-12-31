import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Full
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.SymmetryPlane

/-! # The missing normaliser element in Example 3.10(2) -/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Symmetry

open ClassicalGroups

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
  {m d : ℕ} {D : ClassicalForm k W} (b : W ≃ₗ[k] (Fin m → k))
  (e : (W × W) ≃ₗ[k] (Fin d → k)) (s : SimpleAction D (natural D b))
  {r : W ≃ₗ[k] W}

local notation "σ" => natural D b
local notation "K₀" => MonoidHom.range (action (Representation.prod σ σ))
local notation "n" => repeatMap k W r

omit [FiniteDimensional k W] [Nontrivial W] in
/-- The shear factor cannot change the action on the diagonal. -/
private lemma misses_product (ho : r ∉ classical D b) :
    ¬ ∃ g t, n = action (Representation.prod σ σ) g * shear W t := by
  rintro ⟨g, t, h⟩
  apply ho
  apply (natural_range D b).le
  refine ⟨g, LinearEquiv.ext fun x => ?_⟩
  have hx := congrArg (fun f : (W × W) ≃ₗ[k] (W × W) => (f (x,x)).1) h
  simpa [repeat_apply, shear_apply] using hx.symm

private lemma obstruction (h₂ : (2 : k) = 0) (hr : r ∈ isometries D) (ho : r ∉ classical D b) :
    n ∈ s.N e ∧
    (¬ ∃ g t, n = action (Representation.prod σ σ) g * shear W t) ∧
    n ∉ K₀ ⊔ s.C e := by
  have hn := misses_product b ho
  refine ⟨(s.full_normaliser b e h₂ _).mpr ⟨r, hr, 0, by simp⟩, hn, ?_⟩
  have hc : s.C e ≤ Subgroup.normalizer (K₀ : Set _) :=
    inf_le_left.trans (Subgroup.centralizer_le_normalizer _)
  change n ∉ ((↑(K₀ ⊔ s.C e)) : Set _)
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hc]
  rintro ⟨_, ⟨g,rfl⟩, y, hy, h⟩
  have he : s.C e = (shearHom W (k := k)).range :=
    even_centraliser e s.nd s.simple h₂
  obtain ⟨t, ht⟩ := he.le hy
  exact hn ⟨g, t.toAdd, by rw [h.symm, ← ht]; rfl⟩

end

/-- The natural SO₄-action meets the simple-module and form hypotheses of (2). -/
theorem simple (k : Type u) [Field k] [IsAlgClosed k]
    {m : ℕ} (b : Space k ≃ₗ[k] (Fin m → k)) :
    SimpleAction (form k) (natural (form k) b) := by
  have hn : 3 ≤ Module.finrank k (Space k) := by simp [Space]
  have hd : (form k).B.Nondegenerate := nd k
  exact orthogonal_action (D := form k) b rfl hd hn

/-- A double pair swap in SO₈ normalises the diagonal SO₄. It lies outside
the printed product with the shears and outside the product with the whole
centraliser. Its class in N/C therefore lies outside the image of K₀. -/
theorem doubled_symmetry (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) = 0) :
    let b := (Module.finBasis k (Space k)).equivFun
    let e := (Module.finBasis k (Space k × Space k)).equivFun
    let σ := natural (form k) b
    let n := repeatMap k (Space k) (swapPair k)
    n ∈ (simple k b).N e ∧
    (¬ ∃ g t, n = action (σ.prod σ) g * shear (Space k) t) ∧
    n ∉ (action (σ.prod σ)).range ⊔ (simple k b).C e := by
  intro b e σ n
  exact obstruction b e (simple k b) h₂ (swapPair_isometry k) (swapPair_not_classical k b)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Symmetry
