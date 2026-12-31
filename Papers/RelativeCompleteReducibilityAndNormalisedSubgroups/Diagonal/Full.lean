import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Instance
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Radical

/-! # The characteristic-two normaliser including the orthogonal outer action -/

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

open Subgroup ClassicalGroups.SplitPair

variable {D : ClassicalForm k W} {m : ℕ} (b : W ≃ₗ[k] (Fin m → k))

private lemma conjugate_mem {u g : W ≃ₗ[k] W} (hu : u ∈ isometries D)
    (hg : g ∈ classical D b) : u * g * u⁻¹ ∈ classical D b := by
  obtain ⟨x,rfl⟩ := (natural_range D b).ge hg
  have h (z) : action (transport u (natural D b)) z =
      u * action (natural D b) z * u⁻¹ := rfl
  rw [← h]
  apply rational_le_component b (transport_rational u (natural_rational D b)) (S := isometries D)
  · intro y
    rw [h]
    exact (isometries D).mul_mem ((isometries D).mul_mem hu (natural_preserves D b y))
      ((isometries D).inv_mem hu)
  exact ⟨x,rfl⟩

lemma isometry_normalises {u : W ≃ₗ[k] W} (hu : u ∈ isometries D) :
    u ∈ normalizer (classical D b : Set (W ≃ₗ[k] W)) := by
  refine mem_normalizer_iff.mpr fun g => ⟨conjugate_mem b hu,fun hg => ?_⟩
  simpa [mul_assoc] using conjugate_mem b ((isometries D).inv_mem hu) hg

variable [FiniteDimensional k W] [Nontrivial W]
  (e : (W × W) ≃ₗ[k] (Fin d → k))

/-- In characteristic two *every* repeated isometry belongs to the
connected ambient classical group, even if the isometry was outside SO. -/
lemma repeat_mem (hd : D.B.Nondegenerate) (h₂ : (2:k) = 0)
    {r : W ≃ₗ[k] W} (hr : r ∈ isometries D) :
    repeatMap k W r ∈ classical (orthSum hd hd (same D)) e := by
  obtain ⟨F⟩ := exists_frame hd h₂
  let h := F.splitPair h₂
  let E := orthSum hd hd (same D)
  let u := repeatMap k W r * (h.generalLinear r)⁻¹
  have hi : u ∈ isometries E := (isometries E).mul_mem (repeat_isometry hd hr)
    ((isometries E).inv_mem (h.generalLinear_isometry r))
  have hf (x) (hx : x ∈ plus F.e) : u x = x := by
    obtain ⟨⟨y,z⟩,rfl⟩ := F.e.surjective x
    have hz : z = 0 := mem_plus.mp hx
    subst z
    rw [show u = _ from rfl, mul_apply_eq_comp, ← map_inv, generalLinear_left]
    simp [F.first]
  have hn (x) : u x - x ∈ plus F.e := by
    rw [← h.orthogonal_plus]
    intro y hy
    rw [map_sub,sub_eq_zero]
    have he : E.B (u y) (u x) = E.B y x := hi.1 _ _
    rwa [hf _ hy] at he
  have hu := unipotent_mem e h.null_plus hi hn hf
  have hv := (classical E e).mul_mem hu (SplitPair.generalLinear_le h e ⟨r,rfl⟩)
  rwa [show u = _ from rfl,inv_mul_cancel_right] at hv

namespace SimpleAction

variable (s : SimpleAction D (natural D b))

/-- The full normaliser in characteristic two. It is the product of
the diagonal full isometry group with the one-dimensional shear group. -/
theorem full_normaliser (h₂ : (2:k) = 0) (n : (W × W) ≃ₗ[k] (W × W)) :
    n ∈ s.N e ↔ ∃ r ∈ isometries D, ∃ t : k, n = repeatMap k W r * shear W t := by
  refine ⟨s.factor_two e h₂ n,?_⟩
  rintro ⟨r,hr,t,rfl⟩
  apply (s.N e).mul_mem
  · refine ⟨?_,repeat_mem e s.nd h₂ hr⟩
    rw [repeat_range,natural_range]
    exact Subgroup.le_normalizer_map (repeatMap k W) ⟨_,isometry_normalises b hr,rfl⟩
  · apply centraliser_le_normaliser
    rw [sum, even_centraliser e s.nd s.simple h₂]
    exact ⟨Multiplicative.ofAdd t,rfl⟩

end SimpleAction

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
