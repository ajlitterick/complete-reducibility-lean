import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import AlgGroups.LinearAlgebra.FilteredOperators.Basic

/-! # Products modulo a higher term of the filtration

In the associated graded algebra multiplication becomes addition
on a layer of the filtered group of unipotent operators.
-/
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
    {F : ℤ → Submodule k W} {d : ℤ} {ι : Type*}

theorem list_step (hF : Antitone F) (hd : 0 ≤ d) (s : List ι)
    (f : ι → Module.End k W) (hf : ∀ i, f i - 1 ∈ raises F d) :
    (s.map f).prod - 1 ∈ raises F d := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.prod_cons]
    exact unit_mul hF hd (hf i) ih

private theorem diff_step (hF : Antitone F) {f g c : Module.End k W}
    (hc : c ∈ raises F d) (h : f - g - c ∈ raises F (d+1)) : f - g ∈ raises F d := by
  have hh := (raises F d).add_mem (raises_mono hF (by omega : d ≤ d+1) h) hc
  rwa [sub_add_cancel] at hh

theorem list_difference (hF : Antitone F) (s : List ι) (f g c : ι → Module.End k W)
    (hf : ∀ i, f i - 1 ∈ raises F 1) (hg : ∀ i, g i - 1 ∈ raises F 1)
    (hc : ∀ i, c i ∈ raises F d)
    (h : ∀ i, f i - g i - c i ∈ raises F (d+1)) :
    (s.map f).prod - (s.map g).prod - (s.map c).sum ∈ raises F (d+1) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hs : (s.map c).sum ∈ raises F d :=
      List.sum_induction (fun f => f ∈ raises F d) (fun _ _ => add_mem) (zero_mem _) (fun _ hv => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
        exact hc j)
    have h₁ := raises_mul (hf i) (diff_step hF hs ih)
    rw [add_comm] at h₁
    have h₂ := raises_mul (diff_step hF (hc i) (h i)) (list_step hF (by decide) s g hg)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    convert (raises F (d+1)).add_mem (add_mem h₁ h₂) (add_mem (h i) ih) using 1
    noncomm_ring

end AlgebraicGeometry.GroupScheme.LowHeight
