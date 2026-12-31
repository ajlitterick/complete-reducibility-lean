import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Tactic.NoncommRing

/-! # Operators that raise a filtration by a prescribed amount

Endomorphisms of a filtered vector space used in the proof of Serre 5.4.
-/
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

/-- Endomorphisms raising the given filtration by at least d. -/
def raises (F : ℤ → Submodule k W) (d : ℤ) : Submodule k (Module.End k W) where
  carrier := {f | ∀ (r : ℤ), ∀ v ∈ F r, f v ∈ F (r+d)}
  zero_mem' := fun _ _ _ => zero_mem _
  add_mem' hf hg r v hv := add_mem (hf r v hv) (hg r v hv)
  smul_mem' a _ hf r v hv := Submodule.smul_mem _ a (hf r v hv)

variable {F : ℤ → Submodule k W} {d e : ℤ} {f g : Module.End k W}

theorem raises_apply (hf : f ∈ raises F d) (r : ℤ) {v : W} (hv : v ∈ F r) :
    f v ∈ F (r+d) := hf r v hv

theorem raises_mono (hF : Antitone F) (hle : d ≤ e) : raises F e ≤ raises F d :=
  fun _ hf r v hv => hF (add_le_add_right hle r) (hf r v hv)

theorem raises_one (F : ℤ → Submodule k W) : (1 : Module.End k W) ∈ raises F 0 := by
  intro r v hv
  simpa using hv

theorem raises_mul (hf : f ∈ raises F d) (hg : g ∈ raises F e) : f * g ∈ raises F (d+e) := by
  intro r v hv
  rw [add_comm d e,← add_assoc]
  exact hf _ _ (hg _ _ hv)

theorem raises_pow (hf : f ∈ raises F d) (n : ℕ) : f ^ n ∈ raises F (n*d) := by
  induction n with
  | zero => simpa using raises_one F
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact raises_mul ih hf

theorem unit_mul (hF : Antitone F) (hd : 0 ≤ d)
    (hf : f - 1 ∈ raises F d) (hg : g - 1 ∈ raises F d) : f * g - 1 ∈ raises F d := by
  rw [show f * g - 1 = (f - 1) * (g - 1) + (f - 1) + (g - 1) by noncomm_ring]
  exact add_mem (add_mem (raises_mono hF (by omega) (raises_mul hf hg)) hf) hg

end AlgebraicGeometry.GroupScheme.LowHeight
