import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Permutation

/-! # Embedding the generators in the normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample

variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "N" => normaliserPoints k K
local notation "C" => centraliserPoints k K
local notation "Rₙ" => vanishingIdeal k A N
local notation "Npts" => WithConv ((A ⧸ Rₙ) →ₐ[k] k)
local notation "mat" => GLHopf.pointsEquiv k k n

noncomputable def transv : Pt :=
  (MulEquiv.symm mat) (Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.transvection (show (0 : n) ≠ 1 by decide) 1))

omit [IsAlgClosed k] in
theorem mat_transv : (mat transv).val = Matrix.transvection 0 1 1 := by
  rw [transv,MulEquiv.apply_symm_apply]
  rfl

omit [IsAlgClosed k] in
theorem transv_levi : (transv : Pt) ∈ V K := by
  rw [mem_levi]
  intro i j hij
  have h : i ≠ j := fun h => hij (congrArg _ h)
  have h' : ¬ (0 = i ∧ 1 = j) := by
    rintro ⟨rfl,rfl⟩
    exact hij rfl
  simp [mat_transv,Matrix.transvection,h,h']

omit [IsAlgClosed k] in
theorem transv_comm {σ : Equiv.Perm n} (hσ : tail σ) :
    Commute (perm σ : Pt) transv := by
  apply (mul_inv_eq_iff_eq_mul (b := (perm σ : Pt))).mp
  apply (MulEquiv.injective mat)
  apply Units.ext
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul]
  ext i j
  rw [perm_conj,mat_transv,Matrix.transvection,Matrix.add_apply,Matrix.add_apply,
    Matrix.one_apply,Matrix.one_apply,Matrix.single_apply,Matrix.single_apply]
  simp only [Equiv.Perm.eq_inv_iff_eq,show σ (σ⁻¹ i) = i from σ.apply_symm_apply i,hσ.1,hσ.2]

omit [IsAlgClosed k] in
theorem transv_cube [CharP k 3] : (transv : Pt)^3 = 1 := by
  apply MulEquiv.injective mat
  apply Units.ext
  rw [map_pow,map_one,pow_succ,sq,Units.val_mul,Units.val_mul,mat_transv,
    Matrix.transvection_mul_transvection_same _ _ (by decide),
    Matrix.transvection_mul_transvection_same _ _ (by decide)]
  have h : 1 + 1 + 1 = (0 : k) := by
    simpa only [Nat.cast_succ,Nat.cast_zero,zero_add] using (CharP.cast_eq_zero k 3)
  rw [h,Matrix.transvection_zero]
  rfl

noncomputable def turn : Pt := perm cycle * transv

theorem turn_normalises : (turn : Pt) ∈ N :=
  Subgroup.mul_mem _ (perm_normalises cycle cycle_tail) (levi_le transv_levi)

omit [IsAlgClosed k] in
theorem turn_cube [CharP k 3] : (turn : Pt)^3 = 1 := by
  have hc : cycle ^ 3 = 1 := by apply Equiv.ext; exact (show ∀ i, (cycle ^ 3) i = i by decide)
  rw [turn,(transv_comm cycle_tail).mul_pow,transv_cube,mul_one,← map_pow,hc,map_one]

def klein₁ := cycle * klein * cycle⁻¹
def klein₂ := cycle⁻¹ * klein * cycle

omit [IsAlgClosed k] in
theorem turn_klein :
    (turn : Pt) * perm klein * turn⁻¹ = perm klein₁ := by
  rw [turn,mul_inv_rev,klein₁,map_mul,map_mul,map_inv]
  rw [mul_assoc (perm cycle), (transv_comm klein_tail).symm.eq]
  group

omit [IsAlgClosed k] in
theorem inv_turn_klein :
    (turn : Pt)⁻¹ * perm klein * turn = perm klein₂ := by
  have h : (turn : Pt) = transv * perm cycle := transv_comm cycle_tail
  rw [h,mul_inv_rev,klein₂,map_mul,map_mul,map_inv]
  rw [mul_assoc (perm cycle)⁻¹, (transv_comm (k := k) klein_tail).symm.inv_left.eq]
  group

omit [IsAlgClosed k] in
theorem klein_square : (perm klein : Pt)^2 = 1 := by
  have hc : klein ^ 2 = 1 := by apply Equiv.ext; exact (show ∀ i, (klein ^ 2) i = i by decide)
  rw [← map_pow,hc,map_one]

omit [IsAlgClosed k] in
theorem klein_product : (perm klein : Pt) * perm klein₁ = perm klein₂ := by
  have hc : klein * klein₁ = klein₂ := by apply Equiv.ext; exact (show ∀ i, (klein * klein₁) i = klein₂ i by decide)
  rw [← map_mul,hc]

noncomputable def t : Npts := (normaliser_image.ge turn_normalises).choose
noncomputable def v : Npts := (normaliser_image.ge (perm_normalises klein klein_tail)).choose

theorem inc_t : inc Rₙ t = turn := (normaliser_image.ge turn_normalises).choose_spec
theorem inc_v : inc Rₙ v = perm klein :=
  (normaliser_image.ge (perm_normalises klein klein_tail)).choose_spec

noncomputable def subgroup : Subgroup Npts := Subgroup.closure {t,v}

theorem subgroup_image :
    Subgroup.map (inc Rₙ) subgroup = Subgroup.closure {turn,perm klein} := by
  rw [subgroup,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,inc_t,inc_v]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
