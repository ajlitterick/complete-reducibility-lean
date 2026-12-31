import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.SL
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.Monomial

/-! # The two cosets in the normaliser of the diagonal torus of SL₂ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T

theorem regular_diagonal :
    ∃ (x : Pt) (a b : k), a ≠ b ∧ x ∈ D ∧ (mat x).val = !![a,0;0,b] := by
  obtain ⟨t,ht⟩ := PGLTwo.exists_unit_ne_one k
  let g := Matrix.GeneralLinearGroup.diagonal ![t,t⁻¹]
  have he : g.val = !![(t : k),0;0,(t : k)⁻¹] := by
    change Matrix.diagonal (fun i => (![t,t⁻¹] i : kˣ).val) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨x,hx⟩ := exists_point g (by rw [he,Matrix.det_fin_two];simp)
  refine ⟨x,t,(t : k)⁻¹,?_,?_,(congrArg Units.val hx).trans he⟩
  · intro h
    have h₂ : (t : k) * t = 1 := by simpa only [← h] using mul_inv_cancel₀ t.ne_zero
    rcases mul_self_eq_one_iff.mp h₂ with h'|h'
    · exact ht (Units.ext h')
    · exact ht (Units.ext (h'.trans (CharTwo.neg_eq _)))
  · rw [diagonal,hx,he]
    exact ⟨rfl,rfl⟩

theorem row_zero {x : Pt} (hx : x ∈ normalizer (D : Set Pt)) (i : Fin 2) :
    (mat x).val i 0 = 0 ∨ (mat x).val i 1 = 0 := by
  obtain ⟨t,a,b,hab,ht,hm⟩ := regular_diagonal (k := k)
  let y := x * t * x⁻¹
  have hy : y ∈ D := (mem_normalizer_iff.mp hx _).mp ht
  obtain ⟨h₀,h₁⟩ := (diagonal y).mp hy
  have he : x * t = y * x := by simp [y]
  have hc (j : Fin 2) :
      (mat x).val i 0 * (mat t).val 0 j + (mat x).val i 1 * (mat t).val 1 j =
      (mat y).val i i * (mat x).val i j := by
    have h := congrArg (fun z : Pt => (mat z).val i j) he
    fin_cases i <;> simpa [Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁] using h
  have ha := hc 0
  have hb := hc 1
  simp [hm] at ha hb
  by_cases h : (mat x).val i 1 = 0
  · exact .inr h
  have hyi : (mat y).val i i = b := mul_right_cancel₀ h (hb.symm.trans (mul_comm _ _))
  rw [hyi] at ha
  exact .inl (by_contra fun h' => hab (mul_left_cancel₀ h' (ha.trans (mul_comm _ _))))

theorem swap_normalizer :
    ∃ s ∈ normalizer (D : Set Pt), (mat s).val = !![(0 : k),1;1,0] := by
  let g := GLHopf.pointsEquiv k k (Fin 2) (PGLTwo.swap k)
  have he : g.val = !![(0 : k),1;1,0] := PGLTwo.swap_val
  obtain ⟨s,hs⟩ := exists_point g (by rw [he,Matrix.det_fin_two];simp [CharTwo.neg_eq])
  have hss : s*s = 1 := mat_injective (by
    rw [map_mul,hs,map_one]
    exact (map_mul (GLHopf.pointsEquiv k k (Fin 2)) _ _).symm.trans
      (by rw [PGLTwo.swap_sq,map_one]))
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
  refine ⟨s,mem_normalizer_iff.mpr (fun x => ?_),(congrArg Units.val hs).trans he⟩
  · rw [diagonal,diagonal,hsi,map_mul,map_mul,hs,Units.val_mul,Units.val_mul,he]
    simp [Matrix.mul_apply,Matrix.vecMul,Fin.sum_univ_two]
    exact and_comm

theorem two_cosets :
    ∃ s ∈ normalizer (D : Set Pt), s ∉ D ∧
      ∀ x ∈ normalizer (D : Set Pt), x ∈ D ∨ x*s ∈ D := by
  obtain ⟨s,hs,he⟩ := swap_normalizer (k := k)
  refine ⟨s,hs,?_,?_⟩
  · rw [diagonal,he]
    simp
  · intro x hx
    have hdet : (mat x).val.det ≠ 0 := (Matrix.isUnit_det_of_invertible _).ne_zero
    rw [Matrix.det_fin_two] at hdet
    rcases row_zero hx 0 with ha|hb <;> rcases row_zero hx 1 with hc|hd
    · simp [ha,hc] at hdet
    · right
      rw [diagonal,map_mul,Units.val_mul,he]
      simp [Matrix.mul_apply,Fin.sum_univ_two,ha,hd]
    · exact .inl ((diagonal x).mpr ⟨hb,hc⟩)
    · simp [hb,hd] at hdet

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
