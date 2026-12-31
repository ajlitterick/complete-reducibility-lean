import AlgGroups.Structure.Products.AffineProductPoints

/-! # Connected reductive parameters and regular functions on products -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.MatrixGroups

variable {k Γ Δ : Type u} [Field k] [IsAlgClosed k] [Group Γ] [Group Δ]

/-- A connected reductive source for a matrix group given by parameters
in Γ. Only surjectivity is required of the parametrisation on k-points. -/
structure Parameter (k Γ : Type u) [Field k] [Group Γ] where
  A : Type u
  [ring : CommRing A]
  [hopf : HopfAlgebra k A]
  [finite : Algebra.FiniteType k A]
  [integral : IsDomain A]
  reductive : IsReductive k (Spec[k] A)
  pt : WithConv (A →ₐ[k] k) →* Γ
  surjective : Function.Surjective pt

attribute [instance] Parameter.ring Parameter.hopf Parameter.finite Parameter.integral

namespace Parameter

def Regular (P : Parameter k Γ) (f : Γ → k) : Prop :=
  ∃ a : P.A, ∀ x, f (P.pt x) = x.ofConv a

variable {P : Parameter k Γ} {f g : Γ → k}
omit [IsAlgClosed k] in
theorem regular_const (P : Parameter k Γ) (a : k) : P.Regular fun _ => a :=
  ⟨algebraMap k P.A a,fun x => (x.ofConv.commutes a).symm⟩

omit [IsAlgClosed k] in
theorem Regular.mul (hf : P.Regular f) (hg : P.Regular g) :
    P.Regular fun t => f t * g t := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a*b,fun x => by simp only [ha,hb,map_mul]⟩

omit [IsAlgClosed k] in
theorem Regular.sq (hf : P.Regular f) : P.Regular fun t => f t ^ 2 := by
  simpa only [pow_two] using hf.mul hf

noncomputable def prod (P : Parameter k Γ) (Q : Parameter k Δ) : Parameter k (Γ × Δ) where
  A := P.A ⊗[k] Q.A
  finite := algebraFiniteType_tensorProduct
  integral := isDomain_tensorProduct_of_isAlgClosed
  reductive := AffineProduct.reductive P.reductive Q.reductive
  pt := (P.pt.prodMap Q.pt).comp (AffineProduct.points (k := k) k).toMonoidHom
  surjective := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := P.surjective a
    obtain ⟨y,rfl⟩ := Q.surjective b
    exact ⟨(AffineProduct.points (k := k) k).symm (x,y),by
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
      rfl⟩

theorem Regular.fst (hf : P.Regular f) (Q : Parameter k Δ) :
    (P.prod Q).Regular fun t => f t.1 := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨AffineProduct.fst k P.A Q.A a,fun x =>
    ha (kPointsPullHom (AffineProduct.fst k P.A Q.A) x)⟩

theorem Regular.snd (hf : P.Regular f) (Q : Parameter k Δ) :
    (Q.prod P).Regular fun t => f t.2 := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨AffineProduct.snd k Q.A P.A a,fun x =>
    ha (kPointsPullHom (AffineProduct.snd k Q.A P.A) x)⟩

end Parameter

end AlgebraicGeometry.GroupScheme.MatrixGroups
