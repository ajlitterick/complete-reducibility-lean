import Papers.OnRelativeCompleteReducibility.G2.Roots.RootEntries
import AlgGroups.Structure.MatrixGroup.RootDatumOfModel

/-! # Integral root and coroot coordinates for the seven-dimensional model -/

open AlgebraicGeometry.GroupScheme
namespace SplitG2

/-- The squared lengths of short and long roots are one and three. -/
def normSq (v : Lattice) : ℤ := v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2

def dualCoord (v : Lattice) : Lattice :=
  ![(2*v 0 + v 1) / normSq v,(v 0 + 2*v 1) / normSq v]

/-- Long, short, in the order of the library's Cartan matrix. -/
def simpleRoots : Fin 2 → Lattice := ![![-1,2],![1,-1]]

lemma root_lengths : ∀ a neg, normSq (rootCoord a neg) =
    if a.val < 3 then 3 else 1 := by decide

set_option maxHeartbeats 2000000 in
lemma reflection_table : ∀ a neg b sign,
    rootCoord b sign - (rootCoord b sign ⬝ᵥ dualCoord (rootCoord a neg)) • rootCoord a neg ∈ Phi := by
  decide

lemma self_table : ∀ a neg, rootCoord a neg ⬝ᵥ dualCoord (rootCoord a neg) = 2 := by decide

lemma simple_mem : ∀ i, simpleRoots i ∈ Phi := by decide

lemma simple_coords (v : Lattice) :
    (v 0 + v 1) • simpleRoots 0 + (2*v 0 + v 1) • simpleRoots 1 = v := by
  ext i
  fin_cases i <;> simp [simpleRoots] <;> ring

lemma simple_li : LinearIndependent ℤ simpleRoots := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [Fin.sum_univ_two,simpleRoots] at h0 h1
  intro i
  fin_cases i <;> simp <;> omega

lemma simple_coroots : (fun i => dualCoord (simpleRoots i)) = ![![0,1],![1,-1]] := by decide

lemma dual_coords (v : Lattice) :
    (v 0 + v 1) • dualCoord (simpleRoots 0) + v 0 • dualCoord (simpleRoots 1) = v := by
  rw [congrFun simple_coroots 0,congrFun simple_coroots 1]
  ext i
  fin_cases i <;> simp

lemma roots_span {S : Set Lattice} (hs : ∀ i, simpleRoots i ∈ S) (v : Lattice) :
    v ∈ Submodule.span ℤ S := by
  rw [← simple_coords v]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (hs 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hs 1)))

lemma coroots_span {S : Set Lattice} (hs : ∀ i, dualCoord (simpleRoots i) ∈ S) (v : Lattice) :
    v ∈ Submodule.span ℤ S := by
  rw [← dual_coords v]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (hs 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hs 1)))

theorem root_lattice : Submodule.span ℤ Phi = ⊤ :=
  top_unique fun v _ => roots_span simple_mem v

theorem coroot_lattice : Submodule.span ℤ (dualCoord '' Phi) = ⊤ :=
  top_unique fun v _ => coroots_span (S := dualCoord '' Phi) (fun i => ⟨_,simple_mem i,rfl⟩) v

def model : LatticeModel 2 SimpleDynkinType.G2 where
  Φ := Phi
  cor := dualCoord
  simple := simpleRoots
  e := Equiv.refl _
  refl_mem := by
    rintro _ ⟨a,neg,rfl⟩ _ ⟨b,sign,rfl⟩
    exact reflection_table a neg b sign
  pairing_self := by
    rintro _ ⟨a,neg,rfl⟩
    exact self_table a neg
  span v := ⟨1,one_ne_zero,by rw [root_lattice]; exact Submodule.mem_top⟩
  simple_mem := simple_mem
  simple_li := simple_li
  pairing_simple_le := by decide
  mem_span_simple v _ := roots_span Set.mem_range_self v
  coroot_mem_span v _ := coroots_span Set.mem_range_self (dualCoord v)
  cartan := by
    change ∀ i j : Fin 2, simpleRoots i ⬝ᵥ dualCoord (simpleRoots j) =
      SimpleDynkinType.cartanMatrixG2 i j
    rw [SimpleDynkinType.cartanMatrixG2_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> decide

end SplitG2
