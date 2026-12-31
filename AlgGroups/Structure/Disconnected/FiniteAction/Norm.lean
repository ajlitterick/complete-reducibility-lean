import AlgGroups.Structure.Disconnected.FiniteAction.Transversal

/-! # Norm across a finite family of transversals -/

open Subgroup
open scoped IsMulCommutative
universe u v
namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction.Family

attribute [local instance] finite nonempty

variable {Γ : Type v} {G : Type u} [Group Γ] [Group G]
  {ρ : FiniteOrbitAction Γ G} {H : Subgroup G} [H.Normal] [IsMulCommutative H]
  (D : Family ρ H)

private def diff (g : G) (i : D.W) : H :=
  ⟨g * D.x i * (D.x (D.perm g i))⁻¹,D.coset _ _⟩

noncomputable def norm (g : G) : H := ∏ i : D.W, D.diff g i

theorem norm_mul (g h : G) :
    D.norm (g*h) = MulAut.conjNormal g (D.norm h) * D.norm g := by
  have he : ∏ i : D.W, D.diff g (D.perm h i) = D.norm g :=
    Fintype.prod_equiv (D.perm h) _ _ fun _ => rfl
  rw [← he,norm,norm,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Subtype.ext
  rw [Subgroup.coe_mul,MulAut.conjNormal_apply]
  change g*h*D.x i * (D.x (D.perm (g*h) i))⁻¹ =
    g * (h * D.x i * (D.x (D.perm h i))⁻¹) * g⁻¹ *
      (g * D.x (D.perm h i) * (D.x (D.perm g (D.perm h i)))⁻¹)
  rw [D.product]
  group

omit [H.Normal] in
theorem norm_on_subgroup (h : H) : D.norm h = h ^ Fintype.card D.W := by
  have he (i : D.W) : D.diff h i = h := Subtype.ext (by
    change h.val * D.x i * (D.x (D.perm h.val i))⁻¹ = h.val
    rw [D.fixed _ h.property,mul_inv_cancel_right])
  simp [norm,he]

omit [H.Normal] in
theorem norm_action (hh : ρ.Stable H) (γ : Γ) (g : G) :
    (ρ.restrict H hh).act γ (D.norm g) = D.norm (ρ.act γ g) := by
  rw [norm,norm,map_prod]
  apply Fintype.prod_equiv (D.change γ)
  intro i
  apply Subtype.ext
  change ρ.act γ (g * D.x i * (D.x (D.perm g i))⁻¹) =
    ρ.act γ g * D.x (D.change γ i) * (D.x (D.perm (ρ.act γ g) (D.change γ i)))⁻¹
  rw [← D.compat,D.natural,D.natural,map_mul,map_mul,map_inv]

def kernel : Subgroup G where
  carrier := {g | D.norm g = 1}
  one_mem' := by
    change D.norm 1 = 1
    exact (D.norm_on_subgroup 1).trans (one_pow _)
  mul_mem' := by
    intro x y hx hy
    change D.norm x = 1 at hx
    change D.norm y = 1 at hy
    change D.norm (x*y) = 1
    rw [norm_mul,hx,hy,map_one,mul_one]
  inv_mem' := by
    intro x hx
    change D.norm x = 1 at hx
    have he := D.norm_mul x⁻¹ x
    rw [inv_mul_cancel,hx,map_one,one_mul] at he
    exact he.symm.trans ((D.norm_on_subgroup 1).trans (one_pow _))

theorem stable_kernel (hh : ρ.Stable H) : ρ.Stable D.kernel := by
  intro γ g hg
  change D.norm g = 1 at hg
  change D.norm (ρ.act γ g) = 1
  rw [← norm_action D hh,hg,map_one]

theorem torsion_kernel (x : G) (hx : x ∈ D.kernel) (hh : x ∈ H) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card D.W,Fintype.card_pos,?_⟩
  exact congrArg Subtype.val ((D.norm_on_subgroup ⟨x,hh⟩).symm.trans
    (show D.norm x = 1 from hx))

theorem kernel_meets (hd : ∀ n : ℕ, 0 < n → Function.Surjective fun x : H => x^n) :
    MeetsCosets H D.kernel := by
  intro g
  obtain ⟨x,hx⟩ := hd (Fintype.card D.W) Fintype.card_pos
    ((MulAut.conjNormal g).symm (D.norm g)⁻¹)
  refine ⟨g * x,?_,by rw [inv_mul_cancel_left];exact x.property⟩
  change D.norm (g * x) = 1
  dsimp only at hx
  rw [norm_mul,norm_on_subgroup,hx,MulEquiv.apply_symm_apply,inv_mul_cancel]

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction.Family
