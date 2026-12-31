import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Converse.Augmentation

/-! # The two block conditions are intrinsic to the Levi -/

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

local notation "𝔤" => PointDerivation k A
local notation "E" => PointDerivation.glToMatrix
local notation:max "m" x:max => Units.val (mat x)

omit [IsAlgClosed k] in
theorem tail_zero {g : Pt} (hg : g ∈ V K) {i j : n} (hi : i ≠ 0) (hi' : i ≠ 1)
    (hij : i ≠ j) : m g i j = 0 :=
  (mem_levi _).mp hg i j ((show ∀ i j, i ≠ 0 → i ≠ 1 → i ≠ j →
    block i ≠ block j by decide) i j hi hi' hij)

omit [IsAlgClosed k] in
private theorem tail_mul {g : Pt} (hg : g ∈ V K) {i : n} (hi : i ≠ 0) (hi' : i ≠ 1)
    (a : Pt) (j : n) : m (g * a) i j = m g i i * m a i j := by
  rw [map_mul,Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · intro b _ hb
    rw [tail_zero hg hi hi' hb.symm,zero_mul]
  · simp

omit [IsAlgClosed k] in
theorem plane_symm {x : 𝔤} (hx : x ∈ plane) {g a : Pt} (hg : g ∈ V K) (ha : a ∈ V K) :
    E x * m (g * a) = E x * m (a * g) := by
  rw [plane_diag hx]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul,Matrix.diag_apply]
  by_cases h : i = 0
  · rw [h,hx.2.1,zero_mul,zero_mul]
  by_cases h' : i = 1
  · rw [h',hx.2.2.1,zero_mul,zero_mul]
  rw [tail_mul hg h h',tail_mul ha h h']
  by_cases hij : i = j
  · subst j
    rw [mul_comm (m g i i)]
  · rw [tail_zero hg h h' hij,tail_zero ha h h' hij,mul_zero,mul_zero,mul_zero,mul_zero]

private theorem diagonal_of_comm {X : M}
    (hX : ∀ g ∈ V K, X * m g = m g * X) (i j : n) (hij : i ≠ j) : X i j = 0 := by
  obtain ⟨u,hu⟩ := (Set.finite_singleton (1 : k) |>.insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu
  obtain ⟨hu,hu'⟩ := hu
  let r := Units.mk0 u hu
  have hr : r ≠ 1 := fun h => hu' (congrArg Units.val h)
  let d (a : n) := if a = i then r else 1
  let g := (MulEquiv.symm mat) (Matrix.GeneralLinearGroup.diagonal d)
  have he : m g = Matrix.diagonal (fun a => (d a : k)) := by
    rw [show g = (MulEquiv.symm mat) _ from rfl,MulEquiv.apply_symm_apply]
    exact Matrix.GeneralLinearGroup.coe_diagonal_apply d
  have hg : g ∈ V K := (mem_levi _).mpr fun l b hb => by
    rw [he,Matrix.diagonal_apply_ne _ (fun h => hb (congrArg _ h))]
  have h := congrArg (fun Z : M => Z i j) (hX g hg)
  simp only [he,Matrix.diagonal_mul,Matrix.mul_diagonal,d,ite_eq_right hij.symm,
    Units.val_one,mul_one] at h
  by_contra hne
  exact hr (Units.ext (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)))

omit [IsAlgClosed k] in
private theorem swap_products :
    let a : Pt := perm (Equiv.swap 0 1)
    m (a * transv) 0 0 = 0 ∧ m (transv * a) 0 0 = 1 ∧
    m (a * transv) 1 1 = 1 ∧ m (transv * a) 1 1 = 0 := by
  intro a
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul,mat_transv]
  unfold a
  rw [mat_perm,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.transvection,Matrix.submatrix_apply]

theorem plane_of_comm {x : 𝔤}
    (hc : ∀ g ∈ V K, E x * m g = m g * E x)
    (hs : ∀ g ∈ V K, ∀ a ∈ V K, E x * m (g * a) = E x * m (a * g))
    (ht : (E x).trace = 0) : x ∈ plane := by
  have hd := diagonal_of_comm hc
  have he : E x = Matrix.diagonal (Matrix.diag (E x)) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diag_apply]
    · exact (hd i j h).trans (Matrix.diagonal_apply_ne _ h).symm
  have h := hs _ swap_levi _ transv_levi
  rw [he] at h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := swap_products (k := k)
  refine ⟨hd,?_,?_,ht⟩
  · have h' := congrArg (fun Z : M => Z 0 0) h
    simpa only [Matrix.diagonal_mul,Matrix.diag_apply,h₀,h₁,mul_zero,mul_one] using h'.symm
  · have h' := congrArg (fun Z : M => Z 1 1) h
    simpa only [Matrix.diagonal_mul,Matrix.diag_apply,h₂,h₃,mul_zero,mul_one] using h'

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.ReverseExample
