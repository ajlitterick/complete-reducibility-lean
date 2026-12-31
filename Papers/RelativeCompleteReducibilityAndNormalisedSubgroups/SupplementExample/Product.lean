import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Ring

/-! # The inverse-transpose action and the nonsplit multiplication law -/

open AlgebraicGeometry WithConv
open scoped TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S]

theorem transpose_mul (m n : SL R) :
    (m * n).transpose = n.transpose * m.transpose :=
  Subtype.ext (Matrix.transpose_mul _ _)

theorem transpose_inv (m : SL R) : (m⁻¹).transpose = m.transpose⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← transpose_mul,mul_inv_cancel]; exact Subtype.ext Matrix.transpose_one)

noncomputable def twist (i : Bool) (m : SL R) : SL R :=
  if i then (m⁻¹).transpose else m

theorem twist_one (i : Bool) : twist i (1 : SL R) = 1 := by
  cases i
  · rfl
  simp only [twist,ite_true,inv_one]
  exact Subtype.ext Matrix.transpose_one

theorem twist_mul (i : Bool) (m n : SL R) : twist i (m*n) = twist i m * twist i n := by
  cases i <;> simp [twist,transpose_mul]

theorem twist_twist (i j : Bool) (m : SL R) : twist i (twist j m) = twist (xor i j) m := by
  cases i <;> cases j <;> try rfl
  change ((m⁻¹).transpose⁻¹).transpose = m
  rw [← transpose_inv,inv_inv]
  rfl

theorem twist_inv (i : Bool) (m : SL R) : twist i m⁻¹ = (twist i m)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← twist_mul,inv_mul_cancel,twist_one])

noncomputable def op (a : R) (p q : Data R) : Data R :=
  (xor p.1 q.1,p.2.1 * twist p.1 q.2.1,p.2.2 + q.2.2 + (if p.1 && q.1 then a else 0))

noncomputable def rev (a : R) (p : Data R) : Data R :=
  (p.1,twist p.1 p.2.1⁻¹,-p.2.2 - (if p.1 then a else 0))

theorem op_assoc (a : R) (p q r : Data R) :
    op a (op a p q) r = op a p (op a q r) := by
  refine Prod.ext (Bool.xor_assoc ..) (Prod.ext ?_ ?_)
  · simp only [op,twist_mul,twist_twist,mul_assoc]
  · rcases p with ⟨i,m,x⟩
    rcases q with ⟨j,n,y⟩
    rcases r with ⟨l,t,z⟩
    cases i <;> cases j <;> cases l <;> simp [op,add_comm,add_left_comm]

theorem op_left (a : R) (p : Data R) : op a (false,1,0) p = p := by simp [op,twist]
theorem op_right (a : R) (p : Data R) : op a p (false,1,0) = p := by simp [op,twist_one]

theorem rev_left (a : R) (p : Data R) : op a (rev a p) p = (false,1,0) := by
  simp only [op,rev,twist_inv,inv_mul_cancel]
  cases h : p.1 <;> simp [sub_eq_add_neg,add_comm]

theorem rev_right (a : R) (p : Data R) : op a p (rev a p) = (false,1,0) := by
  rcases p with ⟨i,m,x⟩
  simp only [op,rev,twist_twist]
  cases i <;> simp [twist,sub_eq_add_neg,add_comm]

variable [Algebra k R] [Algebra k S]

theorem send_twist (f : R →ₐ[k] S) (i : Bool) (m : SL R) :
    Matrix.SpecialLinearGroup.map f.toRingHom (twist i m) =
      twist i (Matrix.SpecialLinearGroup.map f.toRingHom m) := by
  cases i
  · rfl
  simp only [twist,ite_true,← map_inv]
  rfl

theorem send_op (f : R →ₐ[k] S) (a : R) (p q : Data R) :
    send f (op a p q) = op (f a) (send f p) (send f q) := by
  simp only [send,op,map_mul,send_twist,map_add]
  by_cases h : (p.1 && q.1) = true <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,map_zero]

theorem send_rev (f : R →ₐ[k] S) (a : R) (p : Data R) :
    send f (rev a p) = rev (f a) (send f p) := by
  simp only [send,rev,send_twist,map_inv,map_sub,map_neg]
  by_cases h : p.1 = true <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,map_zero]

theorem send_comp {T : Type u} [CommRing T] [Algebra k T] (f : S →ₐ[k] T) (g : R →ₐ[k] S)
    (p : Data R) : send f (send g p) = send (f.comp g) p := rfl

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
