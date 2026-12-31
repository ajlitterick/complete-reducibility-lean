import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.BlockTest
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Normaliser

/-! # Example 3.10(2), relative complete reducibility via the action on W₀ -/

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

open Subgroup

variable {D : ClassicalForm k W} {m : ℕ} (b : W ≃ₗ[k] (Fin m → k))
  (e : (W × W) ≃ₗ[k] (Fin d → k))

lemma repeat_embedding : BlockEmbedding b (repeatMap k W) :=
  ⟨prod_rational (coord_rational b) (coord_rational b),
    LinearMap.inl k W W,LinearMap.fst k W W,fun _ _ => rfl⟩

namespace SimpleAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W} (s : SimpleAction D ρ)

/-- Every subgroup of the centraliser is relatively completely reducible. -/
lemma relative_centraliser {H : Subgroup ((W × W) ≃ₗ[k] (W × W))} (hh : H ≤ s.C e) :
    Relative s.sum e (action (ρ.prod ρ)).range H := by
  have hdiag := s.diagonal_le e
  rw [relative_iff _ _ (s.reductive e) (rational_closed e (prod_rational s.rational s.rational))
    hdiag (hh.trans inf_le_right)]
  intro c hc _
  refine ⟨1,Subgroup.one_mem _,Subgroup.one_mem _,?_⟩
  intro x hx
  rw [inv_one,one_mul,mul_one,mem_leviSubgroup_iff_commute]
  intro t
  apply (coord e).injective
  rw [map_mul,map_mul]
  exact (hh hx).1 _ (hc t)

variable [FiniteDimensional k W] [Nontrivial W]

/-- The example is a nontrivial unipotent subgroup of G which is
relatively G-completely reducible with respect to K₀. -/
theorem unipotent_relative (h₂ : (2:k) = 0) :
    s.C e ≠ ⊥ ∧ (∀ x ∈ s.C e, IsUnipotentElem x) ∧
      Relative s.sum e (action (ρ.prod ρ)).range (s.C e) := by
  refine ⟨?_,?_,s.relative_centraliser e le_rfl⟩
  · intro hc
    rw [C,sum,even_centraliser e s.nd s.simple h₂] at hc
    have hg : shear W (1:k) ∈ (shearHom W).range :=
      ⟨Multiplicative.ofAdd 1,rfl⟩
    rw [hc,Subgroup.mem_bot, ← shear_zero (k := k)] at hg
    exact one_ne_zero (shear_injective hg)
  · rw [C,sum,even_centraliser e s.nd s.simple h₂]
    rintro _ ⟨t,rfl⟩
    exact ⟨2,shear_square_zero t.toAdd⟩

end SimpleAction

variable [FiniteDimensional k W] [Nontrivial W]
  (s : SimpleAction D (natural D b))
  (h₂ : (2:k) = 0) {H : Subgroup ((W × W) ≃ₗ[k] (W × W))}

/-- Restrict the normalising subgroup to the invariant diagonal. -/
def onDiagonal (hh : H ≤ s.N e) : H →* (W ≃ₗ[k] W) :=
  (s.fixes e h₂).restrict.comp (Subgroup.inclusion hh)

lemma onDiagonal_action (hh : H ≤ s.N e) (x : H) (v : W) :
    x.val (v,v) = (onDiagonal b e s h₂ hh x v,onDiagonal b e s h₂ hh x v) :=
  (s.fixes e h₂).acts (Subgroup.inclusion hh x) v

/-- The criterion on W₀. This retains any outer action on SO(W).
No assumption of inner action or separability is needed. -/
theorem relative_iff_diagonal (hh : H ≤ s.N e) :
    Relative s.sum e (action ((natural D b).prod (natural D b))).range H ↔
      NullTest D (linear (onDiagonal b e s h₂ hh).range.subtype) := by
  have hK := s.diagonal_le e
  rw [repeat_range,natural_range] at hK ⊢
  apply BlockEmbedding.relative_iff_action e (repeat_embedding b) D s.sum (s.reductive e) hK
    (hh.trans inf_le_right) _ (fun x => s.acts_by_isometry e h₂ (Subgroup.inclusion hh x))
  intro x
  obtain ⟨t,ht⟩ := s.decomposition e h₂ (Subgroup.inclusion hh x)
  change x.val = repeatMap k W (onDiagonal b e s h₂ hh x) * shear W t at ht
  rw [ht, inv_mul_cancel_left, ← natural_range D b, ← repeat_range]
  exact shear_commutes _ _

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
