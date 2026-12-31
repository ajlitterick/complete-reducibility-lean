import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Orthogonal

/-! # The additive centraliser of the diagonal in characteristic two -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

/-- The unipotent one-parameter subgroup in Example 3.10(2). In the
splitting by the diagonal and the first factor it adds a multiple of the
second coordinate to the first. -/
def shear (W : Type v) [AddCommGroup W] [Module k W] (s : k) :
    (W × W) ≃ₗ[k] (W × W) where
  toFun z := (z.1 + s • (z.1 - z.2), z.2 + s • (z.1 - z.2))
  map_add' z t := by simp [add_sub_add_comm, smul_add, add_add_add_comm]
  map_smul' a z := by simp [smul_sub, smul_add, smul_comm a s]
  invFun z := (z.1 - s • (z.1 - z.2), z.2 - s • (z.1 - z.2))
  left_inv z := by simp
  right_inv z := by simp

lemma shear_apply (s : k) (x y : W) :
    shear W s (x, y) = (x + s • (x - y), y + s • (x - y)) := rfl

lemma shear_split (s : k) (x y : W) :
    shear W s ((x,x) + (y,0)) = ((x + s • y),(x + s • y)) + (y,0) := by
  simp [shear_apply, add_right_comm]

@[simp] lemma shear_zero : shear W (0 : k) = 1 := by
  ext z <;> simp [shear]

lemma shear_add (a b : k) : shear W (a + b) = shear W a * shear W b := by
  apply LinearEquiv.ext
  rintro ⟨x,y⟩
  simp [shear_apply, add_smul]
  constructor <;> abel

lemma shear_injective [Nontrivial W] : Function.Injective (shear W (k := k)) := by
  intro a b h
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  have he := congrArg (fun f : (W × W) ≃ₗ[k] (W × W) => (f (x,0)).2) h
  exact smul_left_injective k hx (by simpa [shear_apply] using he)

lemma shear_square_zero (s : k) :
    (((shear W s).toLinearMap - 1 : Module.End k (W × W)) ^ 2) = 0 := by
  rw [pow_two]
  apply LinearMap.ext
  rintro ⟨x,y⟩
  simp [shear_apply]

lemma shear_commutes (ρ : Representation k Γ W) (s : k) :
    shear W s ∈ commutant (ρ.prod ρ) := by
  rw [mem_commutant]
  intro g x
  simp [shear]

lemma twice_zero (h₂ : (2 : k) = 0) (x : k) : x + x = 0 := by rw [← two_mul, h₂, zero_mul]

lemma neg_self (h₂ : (2 : k) = 0) (x : k) : -x = x :=
  (eq_neg_of_add_eq_zero_left (twice_zero h₂ x)).symm

lemma shear_blocks (h₂ : (2 : k) = 0) (s : k) (z : W × W) :
    shear W s z = blocks (1+s) s s (1+s) z := by
  have h : -z.2 = z.2 := by
    simpa using congrArg (· • z.2) (neg_self h₂ 1)
  change (_,_) = _
  simp only [sub_eq_add_neg, h]
  simp [blocks, add_smul, smul_add, add_assoc, add_left_comm]

lemma shear_isometry [Nontrivial W] (hd : D.B.Nondegenerate) (h₂ : (2 : k) = 0) (s : k) :
    shear W s ∈ isometries (orthSum hd hd (same D)) := by
  rw [isometry_blocks_iff hd (shear_blocks h₂ s)]
  have he : (1+s) ^ 2 + s ^ 2 = 1 := by
    rw [add_sq, h₂, zero_mul, zero_mul, add_zero, add_assoc, twice_zero h₂, add_zero, one_pow]
  exact ⟨he, by rw [add_comm]; exact he, by rw [mul_comm s]; exact twice_zero h₂ _⟩

private lemma column (h₂ : (2 : k) = 0) {a b : k} (ha : a ^ 2 + b ^ 2 = 1) :
    a = 1 + b := by
  have h : (a+b) ^ 2 = 1 := by rw [add_sq,h₂,zero_mul,zero_mul,add_zero,ha]
  have h' : a+b = 1 := (sq_eq_one_iff.mp h).elim id fun e => e.trans (neg_self h₂ 1)
  rw [← h', add_assoc, twice_zero h₂, add_zero]

/-- The centraliser inside the full isometry group in characteristic two. -/
theorem centraliser_two [IsAlgClosed k] [FiniteDimensional k W] [Nontrivial W]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) (h₂ : (2 : k) = 0)
    (f : (W × W) ≃ₗ[k] (W × W)) :
    f ∈ commutant (ρ.prod ρ) ⊓ isometries (orthSum hd hd (same D)) ↔
    ∃ s : k, f = shear W s := by
  constructor
  · rintro ⟨hc,hi⟩
    obtain ⟨a,b,c,d,hf⟩ := blocks_of_commutant hr hc
    obtain ⟨ha,hb,he⟩ := (isometry_blocks_iff hd hf).mp hi
    have h₁ := column h₂ ha
    have h₂' := column h₂ (show d ^ 2 + b ^ 2 = 1 by rw [add_comm,hb])
    rw [h₁, h₂', add_mul, mul_add c, one_mul, mul_one, add_add_add_comm, twice_zero h₂,
      add_zero] at he
    have hc' := (eq_neg_of_add_eq_zero_right he).trans (neg_self h₂ _)
    refine ⟨b, LinearEquiv.ext fun z => ?_⟩
    rw [hf, h₁, h₂', hc', shear_blocks h₂]
  · rintro ⟨s,rfl⟩
    exact ⟨shear_commutes ρ s, shear_isometry hd h₂ s⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
