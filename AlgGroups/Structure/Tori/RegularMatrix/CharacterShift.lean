import AlgGroups.Structure.Tori.RegularMatrix.RootFunction

/-! # The linear functional associated to a function on the character lattice -/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

section Polynomial

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

theorem functional_eval (L : B →ₗ[k] k) (ε : B →ₐ[k] k) (z : B) (hz : ε z = 1) (c : k)
    (hL : ∀ b, L (z*b) = L b + c * ε b)
    (s : k) (b : B) (p : Polynomial k) :
    L (aeval (s • z) p * b) = p.eval s * L b + c * s * (derivative p).eval s * ε b := by
  have he (q : Polynomial k) : ε (aeval (s • z) q) = q.eval s := by
    rw [← aeval_algHom_apply,map_smul,hz,smul_eq_mul,mul_one]
    rfl
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,← Algebra.smul_def,map_smul,smul_eq_mul,eval_C,derivative_C,eval_zero,
      mul_zero,zero_mul,add_zero]
  | add p q hp hq =>
    rw [map_add,add_mul,map_add,hp,hq,eval_add,map_add,eval_add]
    ring
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul (aeval (s • z)),aeval_X,mul_comm _ (s • z),smul_mul_assoc,smul_mul_assoc,
      mul_assoc,map_smul,hL,h,map_mul ε,he,smul_eq_mul,derivative_mul (g := X),derivative_X,eval_add]
    simp only [eval_mul,eval_X,eval_one]
    ring

end Polynomial

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  (I : Ideal A) [I.IsHopfIdeal k] (ht : IsTorus k (Spec[k] (A ⧸ I)))
  (f : CharLattice k I → k)
local notation "Xₜ" => CharLattice k I
local notation "T" => (A ⧸ I)
local notation "e" => torusCharEquiv I ht

noncomputable def functional : T →ₗ[k] k :=
  Finsupp.linearCombination k f ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
    (e).toAlgEquiv.toLinearMap

theorem functional_char (x : Xₜ) :
    functional I ht f (Additive.toMul x).val = f x := by
  unfold functional
  simp only [LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,BialgEquiv.coe_toAlgEquiv]
  rw [torusCharEquiv_groupLike]
  change Finsupp.linearCombination k f (Finsupp.single x 1) = f x
  rw [Finsupp.linearCombination_single,one_smul]

theorem functional_shift (α : Xₜ) (c : k) (h : ∀ x, f (x + α) = f x + c) (b : T) :
    functional I ht f ((Additive.toMul α).val * b) = functional I ht f b +
      c * Bialgebra.counitAlgHom k T b := by
  obtain ⟨p,rfl⟩ : ∃ p,(e).symm p = b := (e).symm.surjective b
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,mul_add,map_add,hx,hy,map_add,map_add,mul_add]
    ring
  | single x r =>
    have hx : (e).symm (AddMonoidAlgebra.single x r) = r • (Additive.toMul x).val := by
      apply (show Function.Injective (e) from (e).injective)
      rw [BialgEquiv.apply_symm_apply,map_smul,torusCharEquiv_groupLike,
        AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      rfl
    have hm : (Additive.toMul α).val * (Additive.toMul x).val =
        (Additive.toMul (x+α)).val := by rw [add_comm]; rfl
    have hc : Bialgebra.counitAlgHom k T (Additive.toMul x).val = 1 :=
      (Additive.toMul x).isGroupLikeElem_val.counit_eq_one
    rw [hx,mul_smul_comm,hm,map_smul,map_smul,map_smul,hc,
      functional_char,functional_char,h,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring

end AlgebraicGeometry.GroupScheme.StableTorus
