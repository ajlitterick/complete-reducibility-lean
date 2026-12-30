import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-!
# A group of invertible block matrices

Label the basis of a free module by elements of an additive group. An
invertible matrix is allowed when all nonzero entries shift the label
by the same element. Over an algebraically closed field the reduced
closure is reductive. Its connected component is block diagonal. The
blocks need not have the same size.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u v

namespace AlgebraicGeometry.GroupScheme.BlockShift

variable {n : ℕ} {D : Type v} [AddGroup D] {b : Fin n → D}

section Matrices

variable {R : Type u} [CommRing R] {g h : Matrix.GeneralLinearGroup (Fin n) R}
  {p q : D}

def HasShift (b : Fin n → D) (g : Matrix.GeneralLinearGroup (Fin n) R) (p : D) : Prop :=
  ∀ i j, b i + p ≠ b j → g.val i j = 0

theorem HasShift.mul (hg : HasShift b g p) (hh : HasShift b h q) :
    HasShift b (g * h) (p + q) := by
  intro i j hij
  change (g.val * h.val) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : b i + p = b a
  · rw [hh _ j (by rwa [← ha, add_assoc]), mul_zero]
  · rw [hg i a ha, zero_mul]

/-- Mask the entries that would violate the inverse shift. Left
multiplication by g kills this matrix. -/
theorem HasShift.inv (hg : HasShift b g p) : HasShift b g⁻¹ (-p) := by
  classical
  let M : Matrix (Fin n) (Fin n) R := fun i j =>
    if b i + -p = b j then 0 else g.inv i j
  have hz : g.val * M = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases he : b i = b j
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : b i + p = b l
      · simp [M, ← hl, he]
      · rw [hg i l hl, zero_mul]
    · have ht := congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) g.val_inv
      change (g.val * g.inv) i j = (1 : Matrix (Fin n) (Fin n) R) i j at ht
      rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_apply_ne b he)] at ht
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) ht
      by_cases hl : b i + p = b l
      · simp [M, ← hl, he]
      · rw [hg i l hl, zero_mul, zero_mul]
  have he : M = 0 := by rw [← one_mul M, ← g.inv_val, mul_assoc, hz, mul_zero]
  intro i j hij
  have ht := congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) he
  change g.inv i j = 0
  simpa only [M, ite_eq_right hij, Matrix.zero_apply] using ht

def matrices (R : Type u) [CommRing R] (b : Fin n → D) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | ∃ p, HasShift b g p}
  one_mem' := by
    refine ⟨0, fun i j h => ?_⟩
    rw [add_zero] at h
    exact Matrix.one_apply_ne (ne_of_apply_ne b h)
  mul_mem' := by
    rintro g h ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨_, hp.mul hq⟩
  inv_mem' := by
    rintro g ⟨p, hp⟩
    exact ⟨_, hp.inv⟩

lemma row_ne_zero [Nontrivial R] (g : Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) :
    ∃ j, g.val i j ≠ 0 := by
  by_contra! h
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i i) g.val_inv
  simp [Matrix.mul_apply, h] at h1

lemma col_ne_zero [Nontrivial R] (g : Matrix.GeneralLinearGroup (Fin n) R) (j : Fin n) :
    ∃ i, g.val i j ≠ 0 := by
  by_contra! h
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) R => M j j) g.inv_val
  simp [Matrix.mul_apply, h] at h1

/-- Apply a block diagonal matrix on the labelled block and the
identity on the other blocks. -/
noncomputable def block (b : Fin n → D) (p : D) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R := by
  classical
  exact fun i j => if b i = p then g.val i j else (1 : Matrix (Fin n) (Fin n) R) i j

theorem block_mul (p : D) (hg : HasShift b g 0) (h : Matrix.GeneralLinearGroup (Fin n) R) :
    block b p g * block b p h = block b p (g * h) := by
  classical
  ext i j
  by_cases hi : b i = p
  · simp only [Matrix.mul_apply, block, ite_eq_left hi, Units.val_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : b l = p
    · rw [ite_eq_left hl]
    · rw [hg i l (by rw [hi, add_zero]; exact Ne.symm hl), zero_mul, zero_mul]
  · calc
      _ = ((1 : Matrix (Fin n) (Fin n) R) * block b p h) i j := by
        simp only [Matrix.mul_apply, block, ite_eq_right hi]
      _ = _ := by rw [one_mul]; simp [block, hi]

/-- Factor out the action of g on one block. If x moves the block,
both the remaining factor and the conjugate of the extracted factor
act trivially on that block. -/
theorem HasShift.exists_factor {p q : D} (hg : HasShift b g 0)
    (hh : HasShift b h q) (hne : q ≠ 0) :
    ∃ a : Matrix.GeneralLinearGroup (Fin n) R, HasShift b a 0 ∧
      (∀ i j, b i = p → (g * a⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧
      (∀ i j, b i = p → (h * a * h⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) R) i j) := by
  classical
  have h1 : block b p (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 := by
    ext i j
    simp [block]
  let a : Matrix.GeneralLinearGroup (Fin n) R :=
    ⟨block b p g, block b p g⁻¹, by rw [block_mul p hg, mul_inv_cancel, h1],
      by rw [block_mul p (show HasShift b g⁻¹ 0 by simpa using hg.inv), inv_mul_cancel, h1]⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    rw [add_zero] at hij
    change block b p g i j = 0
    simp [block, hg i j (by rwa [add_zero]), Matrix.one_apply_ne (ne_of_apply_ne b hij)]
  · intro i j hi
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) a.val_inv
    refine Eq.trans ?_ he
    change (g.val * block b p g⁻¹) i j = (block b p g * block b p g⁻¹) i j
    simp only [Matrix.mul_apply, block, ite_eq_left hi]
  · intro i j hi
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) h.val_inv
    change (h.val * block b p g * h.inv) i j = _
    refine Eq.trans ?_ he
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => congrArg (· * h.inv l j) ?_
    calc
      _ = (h.val * (1 : Matrix (Fin n) (Fin n) R)) i l := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : b z = p
        · rw [hh i z (by rw [hi, hz]; exact fun e => hne (add_left_cancel (e.trans (add_zero p).symm))),
            zero_mul, zero_mul]
        · simp [block, hz]
      _ = _ := by rw [mul_one]

end Matrices

variable {k : Type u} [Field k]

noncomputable abbrev ideal (k : Type u) [Field k] (b : Fin n → D) :=
  matrixGroupIdeal k (Fin n) (matrices k b)

/-- Entries with incompatible shifts cannot both be nonzero. -/
lemma cross_mem (i j a z : Fin n) (h : ∀ p, b i + p = b j → b a + p ≠ b z) :
    glX k (Fin n) i j * glX k (Fin n) a z ∈ ideal k b := by
  apply (mem_vanishingIdeal_iff k _ _ _).mpr
  rintro g ⟨x, ⟨p, hp⟩, rfl⟩
  change (GLHopf.glPoint x).ofConv _ = _
  rw [map_mul, ← pointsEquiv_apply_entry k, ← pointsEquiv_apply_entry k,
    GLHopf.pointsEquiv_glPoint]
  by_cases he : b i + p = b j
  · rw [hp a z (h p he), mul_zero]
  · rw [hp i j he, zero_mul]

theorem kills_ideal_iff (x : WithConv (GLHopf k (Fin n) →ₐ[k] k)) :
    KillsIdeal k _ (ideal k b) x ↔ GLHopf.pointsEquiv k k _ x ∈ matrices k b := by
  constructor
  · intro hx
    rcases isEmpty_or_nonempty (Fin n) with he | ha
    · exact ⟨0, fun i => isEmptyElim i⟩
    obtain ⟨a⟩ := ha
    obtain ⟨l, hl⟩ := row_ne_zero (GLHopf.pointsEquiv k k _ x) a
    refine ⟨-b a + b l, fun i j hij => ?_⟩
    have ht := hx _ (cross_mem a l i j (fun p hp => by rwa [← hp, neg_add_cancel_left] at hij))
    rw [map_mul, ← pointsEquiv_apply_entry k, ← pointsEquiv_apply_entry k] at ht
    exact (mul_eq_zero.mp ht).resolve_left hl
  · intro h
    simpa only [glPoint_pointsEquiv] using killsIdeal_matrixGroupIdeal_of_mem h

/-- Distinct blocks cannot communicate on any connected reduced subgroup. -/
theorem glX_mem_of_prime (I : Ideal (GLHopf k (Fin n))) [I.IsPrime] [I.IsHopfIdeal k]
    (hI : ideal k b ≤ I) {i j : Fin n} (hij : b i ≠ b j) :
    glX k (Fin n) i j ∈ I := by
  have hn : glX k (Fin n) i i ∉ I := by
    intro h
    have h1 := killsIdeal_one (k := k) I _ h
    rw [← pointsEquiv_apply_entry k, map_one] at h1
    simp at h1
  have hp := hI (cross_mem i i i j (fun _ h => by rw [h]; exact hij))
  exact (inferInstance : I.IsPrime).mem_or_mem hp |>.resolve_left hn

/-- The diagonal torus associated to any spanning weights is contained
in the group of matrices shifting the block labels. -/
theorem ideal_le_wtTorusIdeal [IsAlgClosed k] {r : ℕ} (b : Fin n → D) {w : Fin n → Fin r → ℤ}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) :
    ideal k b ≤ wtTorusIdeal k w := by
  have := (isTorusIdeal_wtTorusIdeal k hw).isDomain
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  have h : GLHopf.pointsEquiv k k _ x ∈ matrices k b := by
    refine ⟨0, fun i j hij => ?_⟩
    rw [add_zero] at hij
    exact eq_zero_of_killsIdeal_wtTorusIdeal
      (by rw [glPoint_pointsEquiv]; exact hx : KillsIdeal k _ (wtTorusIdeal k w)
        (GLHopf.glPoint (GLHopf.pointsEquiv k k _ x))) (ne_of_apply_ne b hij)
  simpa only [glPoint_pointsEquiv] using killsIdeal_matrixGroupIdeal_of_mem h

variable [IsAlgClosed k] {w : Fin n → ℤ}

theorem ideal_le_levi (hb : ∀ i j, b i = b j ↔ w i = w j) :
    ideal k b ≤ dynamicLeviIdeal k _ (GL.cocharOfWeights k w) := by
  have := isDomain_glHopf k n
  have := isDomain_dynamicLevi (GL.cocharOfWeights k w)
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  have h : GLHopf.pointsEquiv k k _ x ∈ matrices k b := by
    refine ⟨0, fun i j hij => ?_⟩
    rw [add_zero, ne_eq, hb] at hij
    exact (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff w x).mp hx i j hij
  simpa only [glPoint_pointsEquiv] using killsIdeal_matrixGroupIdeal_of_mem h

/-- On a connected subgroup, diagonal entries are nonzero functions
because they are nonzero at the identity. This forces zero shift. -/
theorem levi_le_of_prime (hb : ∀ i j, b i = b j ↔ w i = w j)
    (I : Ideal (GLHopf k (Fin n))) [I.IsPrime] [I.IsHopfIdeal k] (hI : ideal k b ≤ I) :
    dynamicLeviIdeal k _ (GL.cocharOfWeights k w) ≤ I := by
  have := (Ideal.Quotient.isDomain_iff_prime I).mpr (inferInstance : I.IsPrime)
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  rw [killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff]
  intro i j hij
  exact hx _ (glX_mem_of_prime I hI (mt (hb i j).mp hij))

theorem reductive_of_weights (hb : ∀ i j, b i = b j ↔ w i = w j) :
    IsReductive k (Spec[k] (GLHopf k (Fin n) ⧸ ideal k b)) := by
  have := isDomain_glHopf k n
  have := isDomain_dynamicLevi (GL.cocharOfWeights k w)
  exact isReductive_quotient_of_forall_isPrime_le (ideal_le_levi hb) (levi_le_of_prime hb)
    (isReductive_dynamicLevi_of_isReductive (glHopf_isReductive k n) _)

theorem reductive (k : Type u) [Field k] [IsAlgClosed k] (b : Fin n → D) :
    IsReductive k (Spec[k] (GLHopf k (Fin n) ⧸ ideal k b)) := by
  obtain ⟨f, hf⟩ := (Set.finite_range b).countable.exists_injective_nat
  let e (i : Fin n) : Set.range b := ⟨b i, Set.mem_range_self i⟩
  refine reductive_of_weights (w := fun i => (f (e i) : ℤ)) fun i j => ?_
  rw [Int.ofNat_inj, hf.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end AlgebraicGeometry.GroupScheme.BlockShift
