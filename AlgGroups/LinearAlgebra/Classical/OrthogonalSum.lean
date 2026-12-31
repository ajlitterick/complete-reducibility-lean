import AlgGroups.LinearAlgebra.Classical.ClassicalPartners

/-! # Orthogonal sums and isometries of classical spaces -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

/-- The summands are both alternating or both quadratic. -/
def SameKind (D : ClassicalForm k W) (E : ClassicalForm k X) : Prop :=
  (D.B.IsAlt ∧ D.Q = 0 ∧ E.B.IsAlt ∧ E.Q = 0) ∨
    (D.B = D.Q.polarBilin ∧ E.B = E.Q.polarBilin)

lemma same (D : ClassicalForm k W) : SameKind D D := by
  rcases D.kind with h|h
  · exact Or.inl ⟨h.1, h.2, h⟩
  · exact Or.inr ⟨h, h⟩

variable {D : ClassicalForm k W} {E : ClassicalForm k X}

def pairB (D : ClassicalForm k W) (E : ClassicalForm k X) :
    LinearMap.BilinForm k (W × X) :=
  D.B.comp (LinearMap.fst k W X) (LinearMap.fst k W X) +
    E.B.comp (LinearMap.snd k W X) (LinearMap.snd k W X)

@[simp] lemma pairB_apply (x y : W × X) :
    pairB D E x y = D.B x.1 y.1 + E.B x.2 y.2 := rfl

def pairQ (D : ClassicalForm k W) (E : ClassicalForm k X) :
    QuadraticForm k (W × X) :=
  D.Q.comp (LinearMap.fst k W X) + E.Q.comp (LinearMap.snd k W X)

@[simp] lemma pairQ_apply (x : W × X) : pairQ D E x = D.Q x.1 + E.Q x.2 := rfl

lemma pair_nd (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) :
    (pairB D E).Nondegenerate := by
  constructor
  · intro x hx
    exact Prod.ext (hd.1 _ fun y => by simpa using hx (y, 0))
      (he.1 _ fun y => by simpa using hx (0, y))
  · intro x hx
    exact Prod.ext (hd.2 _ fun y => by simpa using hx (y, 0))
      (he.2 _ fun y => by simpa using hx (0, y))

/-- Orthogonal sum. We require nondegeneracy of the bilinear forms,
since two regular quadratic spaces with degenerate polar form need not
have regular orthogonal sum in characteristic two. -/
def orthSum (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E) :
    ClassicalForm k (W × X) where
  B := pairB D E
  Q := pairQ D E
  kind := by
    rcases h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨fun x => by simp [h₁.self_eq_zero, h₃.self_eq_zero],
        QuadraticMap.ext fun x => by simp [h₂, h₄]⟩
    · right
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [pairB_apply, h₁, h₂, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar, pairQ_apply, Prod.fst_add, Prod.snd_add]
      ring
  regular := fun x _ => (pair_nd hd he).1 x

@[simp] lemma orthSum_B (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate)
    (h : SameKind D E) : (orthSum hd he h).B = pairB D E := rfl

@[simp] lemma orthSum_Q (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate)
    (h : SameKind D E) : (orthSum hd he h).Q = pairQ D E := rfl

/-- Isometries for both alternating and quadratic spaces. -/
def Preserves (D : ClassicalForm k W) (g : W →ₗ[k] W) : Prop :=
  (∀ x y, D.B (g x) (g y) = D.B x y) ∧ ∀ x, D.Q (g x) = D.Q x

def isometries (D : ClassicalForm k W) : Subgroup (W ≃ₗ[k] W) where
  carrier := {g | Preserves D g.toLinearMap}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {g h} hg hh =>
    ⟨fun x y => (hg.1 (h x) (h y)).trans (hh.1 x y), fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  inv_mem' := fun {g} hg => ⟨fun x y => by
    simpa using (hg.1 (g.symm x) (g.symm y)).symm, fun x => by
    simpa using (hg.2 (g.symm x)).symm⟩

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
