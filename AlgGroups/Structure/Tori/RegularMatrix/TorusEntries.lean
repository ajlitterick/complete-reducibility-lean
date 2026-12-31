import AlgGroups.Structure.Tori.RegularMatrix.CharacterShift
import AlgGroups.Structure.Tori.RegularMatrix.RootPolynomial

/-! # Applying a character functional to torus matrices -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup Polynomial
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k]
local notation "M" => ptMatrix m
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "T" => (A ⧸ I)
local notation "V" => killSubgroup (k := k) I
local notation "inc" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

noncomputable def entry (i j : n) : T := Ideal.Quotient.mk I (m (glX k n i j))

theorem entry_point (x : WithConv (T →ₐ[k] k)) (i j : n) :
    x.ofConv (entry m I i j) = M (inc x) i j := rfl

theorem entry_one (i j : n) :
    Bialgebra.counitAlgHom k T (entry m I i j) = (1 : Matrix n n k) i j := by
  change (1 : WithConv (T →ₐ[k] k)).ofConv _ = _
  rw [entry_point,map_one,ptMatrix_one]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain (A ⧸ I)]
  (ht : IsMaxTorusIdeal k A I)
  (f : CharLattice k I → k)

noncomputable def direction : Matrix n n k :=
  Matrix.of fun i j => functional I ht.isTorus f (entry m I i j)

theorem direction_fixed (t : Pt) (ht' : t ∈ V) :
    act m t (direction m I ht f) = direction m I ht f := by
  rw [act_fixed]
  ext i j
  have h : ∑ l, M t i l • entry m I l j = ∑ l, M t l j • entry m I i l := by
    apply eq_of_forall_point (k := k)
    intro x
    have hv : inc x ∈ V := (mem_killSubgroup_iff _ _).mpr (killsIdeal_kPointsPullHom_mk I x)
    let e := torusPointsEquiv I ht.isTorus
    have he : t * inc x = inc x * t := congrArg Subtype.val (e.injective
      (show e (⟨t,ht'⟩ * ⟨inc x,hv⟩) = e (⟨inc x,hv⟩ * ⟨t,ht'⟩) by
        rw [map_mul,map_mul,mul_comm]))
    simp only [map_sum,map_smul,smul_eq_mul,entry_point]
    simp_rw [mul_comm (M t _ j)]
    rw [← Matrix.mul_apply,← Matrix.mul_apply,← ptMatrix_mul,← ptMatrix_mul,he]
  have he := congrArg (functional I ht.isTorus f) h
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [direction,Matrix.mul_apply,Matrix.of_apply]
  exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [IsDomain A] (hr : IsReductive k (Spec[k] A))
  {α : CharLattice k I} (hα : α ∈ rootSet I ht.isTorus)
local notation "U" => rootPt I hr ht hα

theorem entry_relation (s : k) (i j : n) :
    ∑ l, M (U s) l j • entry m I i l =
    ∑ l, aeval (s • (Additive.toMul α).val) (rootPoly m I hr ht hα i l) * entry m I l j := by
  apply eq_of_forall_point (k := k)
  intro x
  let t := inc x
  have hx : ∀ a ∈ I,t.ofConv a = 0 := killsIdeal_kPointsPullHom_mk I x
  have he : torusPtChar I t hx (Multiplicative.ofAdd α) =
      x.ofConv (Additive.toMul α).val := by
    rw [torusPtChar_ofAdd]
    obtain ⟨a,ha⟩ := (Ideal.Quotient.mk_surjective (Additive.toMul α).val)
    rw [← ha]
    rfl
  have hm := mul_inv_eq_iff_eq_mul.mp (torusPt_mul_rootPt_mul_inv I hr ht hα t hx s)
  rw [he,mul_comm _ s] at hm
  simp only [map_sum,map_smul,smul_eq_mul,entry_point,map_mul,← aeval_algHom_apply,
    coe_aeval_eq_eval,rootPoly_eval]
  simp_rw [mul_comm (M (U s) _ j)]
  rw [← Matrix.mul_apply,← Matrix.mul_apply,← ptMatrix_mul,← ptMatrix_mul]
  exact congrArg (fun g : Pt => M g i j) hm

end AlgebraicGeometry.GroupScheme.StableTorus
