import Papers.OnRelativeCompleteReducibility.GL.Levis.TwoStepPair

/-! # The group of a splitting of a two-step flag -/

namespace MulEquiv

def piThree (M : Fin 3 → Type*) [∀ i, Mul (M i)] :
    (∀ i, M i) ≃* M 0 × M 1 × M 2 where
  toFun f := (f 0, f 1, f 2)
  invFun x := Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2 (fun i => i.elim0)))
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end MulEquiv

namespace LinearEquiv

variable {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- Transport automorphisms by a change of basis. -/
def autTransport (e : X ≃ₗ[k] Y) : (X ≃ₗ[k] X) ≃* (Y ≃ₗ[k] Y) where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' a b := by ext x; simp

noncomputable def autToMatrix [Module.Finite k X] {n : ℕ} (h : Module.finrank k X = n) :
    (X ≃ₗ[k] X) ≃* Matrix.GeneralLinearGroup (Fin n) k :=
  let e := ofFinrankEq (R := k) X (Fin n → k) (by rw [Module.finrank_pi,Fintype.card_fin,h])
  (autTransport e).trans (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k _)).symm

end LinearEquiv

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {d : ℕ}
  {U M W N : Submodule k (Fin d → k)} {H : Subgroup (Pt k (Fin d))}

namespace TwoStepPair

/-- The three factors are the restrictions to U, M ∩ N and W,
expressed in any bases. -/
noncomputable def productEquiv (h : TwoStepPair U M W N)
    {a b c : ℕ} (ha : Module.finrank k U = a) (hb : Module.finrank k (M ⊓ N : Submodule k (Fin d → k)) = b)
    (hc : Module.finrank k W = c) :
    (flagStab {U,M} ⊓ flagStab {W,N} : Subgroup (Pt k (Fin d))) ≃*
      Matrix.GeneralLinearGroup (Fin a) k × Matrix.GeneralLinearGroup (Fin b) k ×
        Matrix.GeneralLinearGroup (Fin c) k :=
  (MulEquiv.subgroupCongr h.stabilizer).trans ((blockEquiv h.internal).trans
    ((MulEquiv.piThree _).trans ((LinearEquiv.autToMatrix ha).prodCongr
      ((LinearEquiv.autToMatrix hb).prodCongr (LinearEquiv.autToMatrix hc)))))

theorem stable_dim (h : TwoStepPair U M W N) {r : ℕ} (hr : 2 ≤ r)
    (hu : r ≤ Module.finrank k U) (hm : Module.finrank k U + r ≤ Module.finrank k M)
    (hw : r ≤ Module.finrank k W) {Z : Submodule k (Fin d → k)}
    (hs : Stable (flagStab {U,M} ⊓ flagStab {W,N}) {Z}) (hn : Z ≠ ⊥) :
    r ≤ Module.finrank k Z := by
  rw [h.stabilizer] at hs
  apply stable_dim_lower_bound h.internal hr _ hs hn
  intro i
  fin_cases i
  · exact hu
  · change r ≤ Module.finrank k (M ⊓ N : Submodule k (Fin d → k))
    have := h.middle_dim
    omega
  · exact hw

end TwoStepPair

end AlgebraicGeometry.GroupScheme.«GL»
