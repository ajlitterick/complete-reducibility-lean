/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalType
import AlgGroups.Structure.Classical.Linear

/-!
# `SO_{2n}` for small `n`

* `soIdeal_qD_one`: `SO_2` is its diagonal torus, in every characteristic.
* `isReductive_soD_all`: `SO_{2n}` is reductive for every `n ≥ 0`.
* `isOfDynkinType_soD_two_le`: `SO_{2n}` has type `D_n` for every `n ≥ 2`. For `n = 2` the Cartan
  matrix of `.D 2` is `2I`, so the type is `A₁ × A₁`; for `n = 3` it is that of `A₃` up to
  renumbering.
-/

universe u

open Matrix QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms ClassicalRoots

namespace AlgebraicGeometry.GroupScheme.Orth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

variable {k : Type u} [Field k] [IsAlgClosed k]

section Two

/-- In `k[SO_2]` the off-diagonal coordinates vanish. -/
lemma glX_mem_soD_one {a b : Fin 1 ⊕ Fin 1} (hab : a ≠ b) :
    glX k (Fin 1 ⊕ Fin 1) a b ∈ soD k 1 := by
  have hba : b = a.swap := by
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> simp at hab ⊢
  -- `x_{ab} x_{bb} = 0` on `SO_2`, since `q(g e_b) = q(e_b) = 0`
  have h1 : glX k (Fin 1 ⊕ Fin 1) a b * glX k (Fin 1 ⊕ Fin 1) b b ∈ soD k 1 := by
    refine matrixGroupIdeal_le_matrixIdentityIdeal k _ _ ?_
    rw [matrixGroupIdeal, mem_vanishingIdeal_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [map_mul]
    change (GLHopf.glPoint g).ofConv _ * (GLHopf.glPoint g).ofConv _ = 0
    rw [glPoint_ofConv_glX, glPoint_ofConv_glX]
    have h := (mem_oGroup_iff (qD (Fin 1) k) g).1 hg (Pi.single b 1)
    rw [qD_apply, qD_apply, Matrix.mulVec_single_one] at h
    subst hba
    rcases a with a | a <;> fin_cases a <;> simpa [mul_comm] using h
  have hp : (soD k 1).IsPrime := by
    unfold soD soIdeal; exact RingHom.ker_isPrime _
  refine (hp.mem_or_mem h1).resolve_right fun h2 => ?_
  -- `x_{bb}` takes the value `1` at the identity
  have h3 := (mem_wtTorusIdeal k _ _).1 (soIdeal_qD_le_wtTorusIdeal.{u} k 1 h2)
  rw [wtBialgHom_glX', ite_eq_left rfl] at h3
  have h4 := congrArg (chiChar (1 : kˣ) (0 : Fin 1)) h3
  rw [chiChar_single, map_zero] at h4
  simp at h4

/-- **`SO_2` is its diagonal torus.** -/
theorem soIdeal_qD_one : soD k 1 = wtTorusIdeal.{u} k (orthWeightsD 1) := by
  refine le_antisymm (soIdeal_qD_le_wtTorusIdeal k 1) fun f hf => ?_
  refine mem_of_forall_killsIdeal (k := k) _ fun x hx => ?_
  obtain ⟨g, rfl⟩ : ∃ g, GLHopf.glPoint g = x := ⟨_, glPoint_pointsEquiv x⟩
  have hoff : ∀ a b, a ≠ b → (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) a b = 0 :=
    fun a b hab => by
      rw [← glPoint_ofConv_glX]; exact hx _ (glX_mem_soD_one hab)
  have hinv := diag_pair_D k g (mem_oGroup_of_kills_D k g hx) hoff
  refine killsIdeal_wtTorusIdeal_of_diagonal hoff
    (fun i => Units.mk0 _ (left_ne_zero_of_mul_eq_one (hinv i))) (fun a => ?_) f hf
  rw [prod_orthD]
  rcases a with i | i
  · simp
  · simpa using eq_inv_of_mul_eq_one_right (hinv i)

end Two

section Reductive

variable {n : Type} [Fintype n] [DecidableEq n]

omit [IsAlgClosed k] in
/-- A subspace stable under diagonal operators separating the coordinates has a coordinate complement,
which is stable under every diagonal operator. -/
lemma exists_isCompl_of_sep {W : Submodule k (n → k)}
    (hsep : ∀ a b, a ≠ b → ∃ d : n → k, (∀ v ∈ W, (fun x => d x * v x) ∈ W) ∧ d a ≠ d b) :
    ∃ W' : Submodule k (n → k), IsCompl W W' ∧
      ∀ d : n → k, ∀ v ∈ W', (fun x => d x * v x) ∈ W' := by
  classical
  let W' : Submodule k (n → k) :=
    { carrier := {v | ∀ a, (Pi.single a (1 : k) : n → k) ∈ W → v a = 0}
      add_mem' := fun hv hw a ha => by simp [hv a ha, hw a ha]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv a ha => by simp [hv a ha] }
  have hsingle : ∀ (a : n) (c : k), (Pi.single a c : n → k) = c • Pi.single a (1 : k) := by
    intro a c; rw [← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨W', ⟨?_, ?_⟩, fun d v hv a ha => ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    funext a
    by_contra ha
    exact ha (hv' a (single_one_mem ha (single_mem_of_sep hsep hv a)))
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : (Pi.single a (1 : k) : n → k) ∈ W
    · rw [hsingle]; exact Submodule.mem_sup_left (W.smul_mem _ ha)
    · refine Submodule.mem_sup_right fun b hb => ?_
      have : b ≠ a := fun h => ha (h ▸ hb)
      simp [this]
  · change d a * v a = 0
    rw [hv a ha, mul_zero]

/-- **`SO_{2n}` is reductive for every `n ≥ 0`**, in every characteristic. -/
theorem isReductive_soD_all (n : ℕ) :
    IsReductive k (Spec[k] (GLHopf k (Fin n ⊕ Fin n) ⧸ soD.{u} k n)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  swap
  · exact isReductive_soD' n hn
  refine isReductive_of_semisimple_natural (soD k n) fun W hW => ?_
  obtain ⟨W', hc, hd⟩ := exists_isCompl_of_sep
    (sep_of_weights (q := qD (Fin n) k) hW (orthWeightsD n) (soIdeal_qD_le_wtTorusIdeal k n)
      (orthWeightsD_injective n))
  refine ⟨W', hc, fun g hg v hv => ?_⟩
  have hoff : ∀ a b, a ≠ b → pointMatrix g a b = 0 := by
    interval_cases n
    · intro a; rcases a with a | a <;> exact a.elim0
    · intro a b hab; exact hg _ (glX_mem_soD_one hab)
  have h1 : pointMatrix g *ᵥ v = fun x => pointMatrix g x x * v x := by
    funext x
    conv_lhs => rw [eq_diagonal_of_off k _ hoff]
    rw [Matrix.mulVec_diagonal]
  rw [h1]; exact hd _ v hv

end Reductive

/-- The Cartan matrix of `.D n` is nonsingular for `n ≥ 2`. -/
lemma det_DBourbaki_ne_zero {n : ℕ} (hn : 2 ≤ n) : (CartanMatrix.DBourbaki n).det ≠ 0 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · rw [det_D h]; norm_num

/-- **`SO_{2n}` has type `D_n` for `n ≥ 2`** (`D_2 = A₁ × A₁`, `D_3 = A₃`). -/
theorem isOfDynkinType_soD_two_le (n : ℕ) (hn : 2 ≤ n) :
    IsOfDynkinType (torusIdealD k n) (isReductive_soD_all n)
      (isMaxTorusIdeal_torusIdealD k n) (SimpleDynkinType.D n) :=
  isOfDynkinType_of_model _ _ _ (Model.ofD n hn (det_DBourbaki_ne_zero hn)) (charEquivD k n)
    image_rootSet_qD

end AlgebraicGeometry.GroupScheme.Orth
