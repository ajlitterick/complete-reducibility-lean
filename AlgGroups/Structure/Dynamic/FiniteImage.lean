import AlgGroups.Structure.CentreQuotient.Basic
import AlgGroups.Structure.Dynamic.LimitPoints
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Weyl.WeylLength

/-! # Finite images of cocharacters -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- A cocharacter taking values in a finite subgroup is trivial. -/
theorem trivial_of_finite_image (c : Cocharacter k (Spec[k] A))
    (S : Subgroup (Pt A)) [Finite S] (h : ∀ t, cocharEval c t ∈ S) :
    c = trivialCocharacter k (Spec[k] A) := by
  apply cochar_ext_eval
  intro t
  have hm : 0 < Nat.card S := Nat.card_pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t.val hm
  have hz' : z ≠ 0 := by
    intro h0
    rw [h0,zero_pow hm.ne'] at hz
    exact t.ne_zero hz.symm
  let y := Units.mk0 z hz'
  have hy : y ^ Nat.card S = t := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  rw [cocharEval_trivialCocharacter,← hy,CentreQuotient.cocharEval_pow]
  exact congrArg (fun g : S => g.val) (pow_card_eq_one' (x := (⟨_,h y⟩ : S)))

variable [Finite (WithConv (A →ₐ[k] k))]

theorem levi_top_of_finite (c : Cocharacter k (Spec[k] A)) : leviSubgroup k k c = ⊤ := by
  rw [trivial_of_finite_image c ⊤ fun _ => mem_top _]
  exact top_unique fun x _ => (mem_leviSubgroup_iff_commute _ x).mpr
    fun t => by rw [cocharEval_trivialCocharacter,one_mul,mul_one]

theorem par_top_of_finite (c : Cocharacter k (Spec[k] A)) : parSubgroup k k c = ⊤ :=
  top_unique ((levi_top_of_finite c).ge.trans (leviSubgroup_le_parSubgroup c k))

end AlgebraicGeometry.GroupScheme
