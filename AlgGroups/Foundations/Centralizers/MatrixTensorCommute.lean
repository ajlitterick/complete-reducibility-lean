import AlgGroups.Foundations.Centralizers.TensorProductTests

/-! # Matrix commutation after independent changes of coefficients -/

namespace Matrix

open TensorProduct
open scoped TensorProduct

variable {k T S : Type*} [Field k] [CommRing T] [Algebra k T]
    [CommRing S] [Algebra k S] {l m n : Type*} [Fintype m]

local notation "ι₁" => Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := T) (B := S)
local notation "ι₂" => Algebra.TensorProduct.includeRight (R := k) (A := T) (B := S)

lemma testPair_left_right (P : Matrix l m T) (Q : Matrix m n S)
    (f : Module.Dual k T) (g : Module.Dual k S) :
    (P.map ι₁ * Q.map ι₂).map (testPair f g) = P.map f * Q.map g := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul,testPair_tmul]

lemma testPair_right_left (Q : Matrix l m S) (P : Matrix m n T)
    (f : Module.Dual k T) (g : Module.Dual k S) :
    (Q.map ι₂ * P.map ι₁).map (testPair f g) = Q.map g * P.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul,testPair_tmul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem tensor_commute_iff [DecidableEq m] (P : Matrix m m T) (Q : Matrix m m S) :
    Commute (P.map ι₁) (Q.map ι₂) ↔ ∀ (f : Module.Dual k T) (g : Module.Dual k S),
      Commute (P.map f) (Q.map g) := by
  simp only [Commute,SemiconjBy]
  constructor
  · intro h f g
    rw [← testPair_left_right,← testPair_right_left,h]
  intro h
  ext i j
  apply testPair_ext
  intro f g
  exact congrArg (fun M => M i j) (((testPair_left_right P Q f g).trans
    (h f g)).trans (testPair_right_left Q P f g).symm)

theorem map_commute (P : Matrix m m T) (Q : Matrix m m S) [DecidableEq m]
    (h : ∀ (f : Module.Dual k T) (g : Module.Dual k S), Commute (P.map f) (Q.map g))
    {U : Type*} [CommRing U] [Algebra k U] (a : T →ₐ[k] U) (b : S →ₐ[k] U) :
    Commute (P.map a) (Q.map b) := by
  let φ := Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  have hp : (P.map ι₁).map φ = P.map a := by
    ext i j
    simp [φ,Algebra.TensorProduct.lift_tmul]
  have hq : (Q.map ι₂).map φ = Q.map b := by
    ext i j
    simp [φ,Algebra.TensorProduct.lift_tmul]
  rw [← hp,← hq]
  show _ * _ = _ * _
  rw [← Matrix.map_mul,← Matrix.map_mul,((tensor_commute_iff P Q).mpr h).eq]

end Matrix
