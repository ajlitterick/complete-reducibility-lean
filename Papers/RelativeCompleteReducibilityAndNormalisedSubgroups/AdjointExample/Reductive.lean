import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Blocks

/-! # Connected reductivity of BMRT’s subgroups -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open AlgebraicGeometry.GroupScheme.MatrixGroups

variable {k Γ : Type u} [Field k] [IsAlgClosed k] [Group Γ]
local notation "G₃" => Matrix.GeneralLinearGroup (Fin 3) k
local notation "G₆" => Matrix.GeneralLinearGroup IX k

omit [IsAlgClosed k] in
private theorem regular_block (P : Parameter k Γ) (t : Γ → kˣ) (A : Γ → SL k)
    (ht : P.Regular fun x => (t x : k))
    (hA : ∀ i j, P.Regular fun x => (A x).val.val i j) (i j : Fin 3) :
    P.Regular fun x => (singleBlock k (t x,A x)).val i j := by
  fin_cases i <;> fin_cases j
  · exact ht
  · exact P.regular_const 0
  · exact P.regular_const 0
  · exact P.regular_const 0
  · exact hA 0 0
  · exact hA 0 1
  · exact P.regular_const 0
  · exact hA 1 0
  · exact hA 1 1

omit [IsAlgClosed k] in
private theorem regular_blocks (P : Parameter k Γ) (f g : Γ → G₃)
    (hf : ∀ i j, P.Regular fun x => (f x).val i j)
    (hg : ∀ i j, P.Regular fun x => (g x).val i j) (i j : IX) :
    P.Regular fun x => (blocks k (f x,g x)).val i j := by
  rcases i with i|i <;> rcases j with j|j
  · exact hf i j
  · exact P.regular_const 0
  · exact P.regular_const 0
  · exact hg i j

theorem actor_reductive : ConnectedReductive (actor k) := by
  let S := special k
  let P := (scalars k).prod (S.prod S)
  apply P.connected_reductive (actorRep k)
  exact regular_blocks P (fun x => singleBlock k (x.1,x.2.1))
    (fun x => singleBlock k (x.1⁻¹,x.2.2))
    (regular_block P Prod.fst (fun x => x.2.1) ((regular_scalar k).fst (S.prod S))
      (fun i j => ((regular_entry k i j).fst S).snd (scalars k)))
    (regular_block P (fun x => x.1⁻¹) (fun x => x.2.2) ((regular_inv_scalar k).fst (S.prod S))
      (fun i j => ((regular_entry k i j).snd S).snd (scalars k)))

variable [CharP k 2]

variable (k) in
noncomputable def bothRep : SL k × SL k →* G₆ :=
  (blocks k).comp ((adjoint k).prodMap (adjoint k))

variable (k) in
noncomputable def firstRep : SL k →* G₆ :=
  (bothRep k).comp (MonoidHom.inl _ _)

variable (k) in
/-- BMRT's K = N₁ N₂. -/
noncomputable def both : Subgroup G₆ := (bothRep k).range

variable (k) in
/-- BMRT's N₁. -/
noncomputable def first : Subgroup G₆ := (firstRep k).range

omit [IsAlgClosed k] in
theorem bothRep_val (A B : SL k) :
    bothRep k (A,B) = blocks k (adjoint k A,adjoint k B) := rfl

omit [IsAlgClosed k] in
theorem firstRep_val (A : SL k) : firstRep k A = blocks k (adjoint k A,1) := by
  change blocks k (adjoint k A,adjoint k 1) = _
  rw [map_one]

theorem both_reductive : ConnectedReductive (both k) := by
  let S := special k
  apply (S.prod S).connected_reductive (bothRep k)
  exact regular_blocks (S.prod S) (fun x => adjoint k x.1) (fun x => adjoint k x.2)
    (fun i j => (regular_adj i j).fst S) (fun i j => (regular_adj i j).snd S)

theorem first_reductive : ConnectedReductive (first k) := by
  apply (special k).connected_reductive (firstRep k)
  simp only [firstRep_val]
  exact regular_blocks (special k) (adjoint k) (fun _ => 1) regular_adj
    (fun i j => (special k).regular_const ((1 : Matrix (Fin 3) (Fin 3) k) i j))

omit [IsAlgClosed k] in
theorem first_normal :
    first k ≤ both k ∧ ∀ g ∈ both k, ∀ h ∈ first k, g*h*g⁻¹ ∈ first k := by
  constructor
  · rintro _ ⟨A,rfl⟩
    exact ⟨(A,1),rfl⟩
  · rintro _ ⟨⟨A,B⟩,rfl⟩ _ ⟨C,rfl⟩
    refine ⟨A*C*A⁻¹,?_⟩
    change bothRep k (_,1) = bothRep k (A,B) * bothRep k (C,1) * _
    rw [← map_inv,← map_mul,← map_mul]
    simp

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
