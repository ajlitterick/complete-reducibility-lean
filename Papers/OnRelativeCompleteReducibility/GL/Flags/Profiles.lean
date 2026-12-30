import Papers.OnRelativeCompleteReducibility.GL.Flags.Decomposition

/-! # Recovering the simultaneous eigenvalues from a block centraliser -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

variable {α : Type*} (A : α → Matrix.GeneralLinearGroup n k) (w : n → ℤ)

/-- The centraliser of this family is precisely the given block Levi. -/
def BlockCentralizer : Prop :=
  ∀ g : Matrix.GeneralLinearGroup n k,
    (∀ s, A s * g = g * A s) ↔ ofMatrix k g ∈ dynamicLevi k _ (cocharOfWeights k w)

variable {A w}

lemma BlockCentralizer.diagonal [Nontrivial kˣ] (h : BlockCentralizer A w) (s : α) :
    (A s).val = Matrix.diagonal (fun i => (A s).val i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ he]
  obtain ⟨a, ha⟩ := exists_ne (1 : kˣ)
  let t (l : n) := if l = i then a else 1
  let g := Matrix.GeneralLinearGroup.diagonal t
  have hg : g.val = Matrix.diagonal (fun l => (t l : k)) := rfl
  have hm : ofMatrix k g ∈ dynamicLevi k _ (cocharOfWeights k w) := by
    rw [mem_dynamicLevi_cocharOfWeights_iff, hg]
    exact fun x y hxy => Matrix.diagonal_apply_ne _ (ne_of_apply_ne w hxy)
  have hx := congrArg (fun b : Matrix.GeneralLinearGroup n k => b.val i j) ((h g).mpr hm s)
  simp only [Units.val_mul, hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at hx
  simp only [t, ite_eq_right (Ne.symm he), ite_eq_left rfl, Units.val_one, mul_one] at hx
  by_contra hn
  exact ha (Units.ext (mul_right_cancel₀ hn (hx.symm.trans (one_mul _).symm)))

lemma BlockCentralizer.profiles [Nontrivial kˣ] (h : BlockCentralizer A w) (i j : n) :
    (∀ s, (A s).val i i = (A s).val j j) ↔ w i = w j := by
  by_cases hij : i = j
  · simp [hij]
  let g := Matrix.GeneralLinearGroup.transvection i j hij (1 : k)
  rw [← transvection_mem_levi_iff w hij (one_ne_zero (α := k)), ← h]
  constructor
  · intro he s
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, h.diagonal s]
    change _ * Matrix.transvection i j 1 = Matrix.transvection i j 1 * _
    rw [Matrix.transvection, mul_add, add_mul, mul_one, one_mul]
    congr 1
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    split
    · next hxy =>
        obtain ⟨rfl, rfl⟩ := hxy
        simpa using he s
    · simp
  · intro hc s
    have hx := congrArg (fun b : Matrix.GeneralLinearGroup n k => b.val i j) (hc s)
    simp only [Units.val_mul] at hx
    rw [h.diagonal s, Matrix.diagonal_mul, Matrix.mul_diagonal] at hx
    have he : g.val i j = 1 := by
      change Matrix.transvection i j (1 : k) i j = 1
      simp [Matrix.transvection, Matrix.one_apply_ne hij]
    change _ * g.val i j = g.val i j * _ at hx
    simpa only [he, mul_one, one_mul] using hx

lemma BlockCentralizer.eigen_iff [Nontrivial kˣ] (h : BlockCentralizer A w)
    (i : n) (x : n → k) :
    (∀ s, (A s).val.mulVec x = (A s).val i i • x) ↔ x ∈ levelEq k w (w i) := by
  constructor
  · intro hx j hj
    by_contra hn
    apply hj
    apply (h.profiles j i).mp
    intro s
    have he := congrFun (hx s) j
    rw [h.diagonal s, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Pi.smul_apply,
      smul_eq_mul] at he
    exact mul_right_cancel₀ hn he
  · intro hx s
    ext j
    rw [h.diagonal s, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq, Pi.smul_apply,
      smul_eq_mul]
    by_cases hj : w j = w i
    · rw [(h.profiles j i).mpr hj s]
    · rw [mem_levelEq.mp hx j hj, mul_zero, mul_zero]

end AlgebraicGeometry.GroupScheme.«GL»
