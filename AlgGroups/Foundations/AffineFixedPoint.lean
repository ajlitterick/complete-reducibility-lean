/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Fixed points of affine actions of `Z · ⁅J, J⁆` on the line

Let `J` be a subgroup of a group `G` with `J = Z · ⁅J, J⁆`, where `Z ≤ J` is commutative and
`p`-divisible and `⁅J, J⁆` is perfect (`Subgroup.IsDivisibleAbelianMulPerfect`). If `J` acts on a
field `k` of characteristic `p` by affine maps `x ↦ a_g x + b_g`, then the action has a common
fixed point. The derived subgroup acts trivially (the affine group of the line is metabelian), and
the commutative group `Z` either contains an element with `a_z ≠ 1`, whose unique fixed point is
then fixed by all of `Z`, or acts by translations, which vanish by `p`-divisibility.

This is the group-theoretic step in lifting fixed vectors of top weight
(`AlgGroups.Structure.Transporter.Lift`), where `J` is connected
reductive, `Z = Z(J)°(k)` and `⁅J, J⁆ = [J, J](k)`.

## Main results

* `Subgroup.IsDivisibleAbelianMulPerfect`: the hypothesis on `J`.
* `Subgroup.IsDivisibleAbelianMulPerfect.exists_affine_fixed`: the common fixed point.
-/

namespace Subgroup

variable {G : Type*} [Group G]

/-- `J = Z · ⁅J, J⁆` with `Z ≤ J` commutative and `p`-divisible (inside `Z`), and with `⁅J, J⁆`
perfect. For a connected reductive group `J`, take `Z = Z(J)°(k)`. -/
def IsDivisibleAbelianMulPerfect (p : ℕ) (J : Subgroup G) : Prop :=
  ∃ Z : Subgroup G, Z ≤ J ∧ (∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x) ∧ (∀ x ∈ Z, ∃ y ∈ Z, y ^ p = x) ∧
    (∀ g ∈ J, ∃ z ∈ Z, ∃ d ∈ ⁅J, J⁆, g = z * d) ∧ ⁅⁅J, J⁆, ⁅J, J⁆⁆ = ⁅J, J⁆

/-- **Affine actions of `Z · ⁅J, J⁆` on the line have a fixed point.** Let `char k = p` and let
`e : G → k → k` restrict to an action of `J` by affine maps. If `J = Z · ⁅J, J⁆` with `Z`
commutative and `p`-divisible and `⁅J, J⁆` perfect, then the action of `J` has a fixed point. -/
theorem IsDivisibleAbelianMulPerfect.exists_affine_fixed {p : ℕ} {J : Subgroup G}
    (hJ : J.IsDivisibleAbelianMulPerfect p) {k : Type*} [Field k] [CharP k p] (e : G → k → k)
    (he1 : ∀ x, e 1 x = x) (hmul : ∀ g ∈ J, ∀ h ∈ J, ∀ x, e (g * h) x = e g (e h x))
    (haff : ∀ g ∈ J, ∃ a b : k, ∀ x, e g x = a * x + b) :
    ∃ x : k, ∀ g ∈ J, e g x = x := by
  classical
  obtain ⟨Z, hZJ, hZc, hZp, hJZ, hperf⟩ := hJ
  choose! a b hab using haff
  have h1J : (1 : G) ∈ J := J.one_mem
  have ha1 : a 1 = 1 := by
    have h0 := hab 1 h1J 0
    have h1 := hab 1 h1J 1
    rw [he1] at h0 h1
    linear_combination -h1 + h0
  have hb1 : b 1 = 0 := by
    have h0 := hab 1 h1J 0
    rw [he1] at h0
    linear_combination -h0
  have hamul : ∀ g ∈ J, ∀ h ∈ J, a (g * h) = a g * a h := by
    intro g hg h hh
    have h0 := hmul g hg h hh 0
    have h1 := hmul g hg h hh 1
    rw [hab _ (J.mul_mem hg hh), hab g hg, hab h hh] at h0 h1
    linear_combination h1 - h0
  have hbmul : ∀ g ∈ J, ∀ h ∈ J, b (g * h) = a g * b h + b g := by
    intro g hg h hh
    have h0 := hmul g hg h hh 0
    rw [hab _ (J.mul_mem hg hh), hab g hg, hab h hh] at h0
    linear_combination h0
  have hainv : ∀ g ∈ J, a g⁻¹ * a g = 1 := by
    intro g hg
    rw [← hamul _ (J.inv_mem hg) _ hg, inv_mul_cancel, ha1]
  -- the derived subgroup acts with `a = 1`
  let Ka : Subgroup G :=
    { carrier := {g | g ∈ J ∧ a g = 1}
      mul_mem' := fun {g h} hg hh => ⟨J.mul_mem hg.1 hh.1, by rw [hamul g hg.1 h hh.1, hg.2, hh.2,
        one_mul]⟩
      one_mem' := ⟨h1J, ha1⟩
      inv_mem' := fun {g} hg => ⟨J.inv_mem hg.1, by simpa [hg.2] using hainv g hg.1⟩ }
  have hDa : ⁅J, J⁆ ≤ Ka := by
    rw [commutator_le]
    intro g hg h hh
    refine ⟨J.mul_mem (J.mul_mem (J.mul_mem hg hh) (J.inv_mem hg)) (J.inv_mem hh), ?_⟩
    rw [commutatorElement_def, hamul _ (J.mul_mem (J.mul_mem hg hh) (J.inv_mem hg)) _ (J.inv_mem hh),
      hamul _ (J.mul_mem hg hh) _ (J.inv_mem hg), hamul _ hg _ hh]
    linear_combination (a h⁻¹ * a h) * hainv g hg + hainv h hh
  have hDJ : ⁅J, J⁆ ≤ J := fun g hg => (hDa hg).1
  -- on the derived subgroup `b` is additive, so it vanishes on the (perfect) derived subgroup
  let Kb : Subgroup G :=
    { carrier := {g | g ∈ ⁅J, J⁆ ∧ b g = 0}
      mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, by
        rw [hbmul g (hDJ hg.1) h (hDJ hh.1), hg.2, hh.2, (hDa hg.1).2]; ring⟩
      one_mem' := ⟨one_mem _, hb1⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, by
        have := hbmul g⁻¹ (J.inv_mem (hDJ hg.1)) g (hDJ hg.1)
        rw [inv_mul_cancel, hb1, hg.2, mul_zero, zero_add] at this
        exact this.symm⟩ }
  have hbinv : ∀ g ∈ ⁅J, J⁆, b g⁻¹ = -b g := by
    intro g hg
    have := hbmul g⁻¹ (J.inv_mem (hDJ hg)) g (hDJ hg)
    rw [inv_mul_cancel, hb1, (hDa (inv_mem hg)).2] at this
    linear_combination -this
  have hbadd : ∀ g ∈ ⁅J, J⁆, ∀ h ∈ ⁅J, J⁆, b (g * h) = b g + b h := by
    intro g hg h hh
    rw [hbmul g (hDJ hg) h (hDJ hh), (hDa hg).2]; ring
  have hDb : ⁅⁅J, J⁆, ⁅J, J⁆⁆ ≤ Kb := by
    rw [commutator_le]
    intro g hg h hh
    refine ⟨?_, ?_⟩
    · rw [← hperf]; exact commutator_mem_commutator hg hh
    · rw [commutatorElement_def, hbadd _ (mul_mem (mul_mem hg hh) (inv_mem hg)) _ (inv_mem hh),
        hbadd _ (mul_mem hg hh) _ (inv_mem hg), hbadd _ hg _ hh, hbinv g hg, hbinv h hh]
      ring
  have hDtriv : ∀ d ∈ ⁅J, J⁆, ∀ x, e d x = x := by
    intro d hd x
    have hd' : d ∈ Kb := hDb (hperf.symm ▸ hd)
    rw [hab d (hDJ hd), (hDa hd).2, hd'.2]; ring
  -- reduce to `Z`
  suffices hZfix : ∃ x : k, ∀ z ∈ Z, e z x = x by
    obtain ⟨x, hx⟩ := hZfix
    refine ⟨x, fun g hg => ?_⟩
    obtain ⟨z, hz, d, hd, rfl⟩ := hJZ g hg
    rw [hmul z (hZJ hz) d (hDJ hd), hDtriv d hd, hx z hz]
  by_cases hA : ∃ z₀ ∈ Z, a z₀ ≠ 1
  · obtain ⟨z₀, hz₀, ha₀⟩ := hA
    have hne : 1 - a z₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha₀)
    refine ⟨b z₀ / (1 - a z₀), fun z hz => ?_⟩
    have hfix : ∀ y, e z₀ y = y → y = b z₀ / (1 - a z₀) := by
      intro y hy
      rw [hab z₀ (hZJ hz₀)] at hy
      field_simp
      linear_combination -hy
    apply hfix
    have h0 : e z₀ (b z₀ / (1 - a z₀)) = b z₀ / (1 - a z₀) := by
      rw [hab z₀ (hZJ hz₀)]
      field_simp
      ring
    rw [← hmul z₀ (hZJ hz₀) z (hZJ hz), hZc z₀ hz₀ z hz, hmul z (hZJ hz) z₀ (hZJ hz₀), h0]
  · push Not at hA
    refine ⟨0, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hZp z hz
    have hpow : ∀ n : ℕ, b (w ^ n) = n * b w := by
      intro n
      induction n with
      | zero => simp [hb1]
      | succ n ih =>
        rw [pow_succ, hbmul _ (hZJ (pow_mem hw n)) _ (hZJ hw), hA _ (pow_mem hw n), ih]
        push_cast; ring
    rw [hab _ (hZJ (pow_mem hw p)), hpow, CharP.cast_eq_zero]
    ring

end Subgroup
