import AlgGroups.Structure.G2.Integral.CellNaturality

/-! # Coordinates of the identity fibre for maps reflecting units -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]
variable {T : Type*} [CommRing T] (φ : R →+* T)

abbrev CellKernel := {z : CellData R // mapCellData φ z = baseCell T}

theorem mem_cellKernel (z : CellData R) :
    mapCellData φ z = baseCell T ↔
      φ z.1 = 1 ∧ (∀ i, φ (z.2.1 i) = 0) ∧ (∀ i, φ (z.2.2.1 i) = 0) ∧
      φ z.2.2.2.1 = 1 ∧ φ z.2.2.2.2.1 = 0 ∧ φ z.2.2.2.2.2 = 0 := by
  simp [mapCellData,baseCell,funext_iff,Units.ext_iff]

abbrev Fourteen (A : Type*) := A × Five A × Five A × A × A × A

variable [IsLocalHom φ]

noncomputable def kerUnit (x : RingHom.ker φ) : Rˣ :=
  (isUnit_of_map_unit φ (x.val+1) (by
    rw [map_add,map_one,RingHom.mem_ker.mp x.property,zero_add]
    exact isUnit_one)).unit

lemma kerUnit_val (x : RingHom.ker φ) : (kerUnit φ x : R) = x.val + 1 := rfl

noncomputable def kernelCell (x : Fourteen (RingHom.ker φ)) : CellKernel φ :=
  ⟨(kerUnit φ x.1,fun i => ↑(x.2.1 i),fun i => ↑(x.2.2.1 i),kerUnit φ x.2.2.2.1,
    ↑x.2.2.2.2.1,↑x.2.2.2.2.2),by
    have h (y : RingHom.ker φ) : φ (kerUnit φ y) = 1 := by
      rw [kerUnit_val,map_add,RingHom.mem_ker.mp y.property,zero_add,map_one]
    exact (mem_cellKernel φ _).mpr ⟨h _,fun i => (x.2.1 i).property,fun i => (x.2.2.1 i).property,
      h _,x.2.2.2.2.1.property,x.2.2.2.2.2.property⟩⟩

def cellToKernel (z : CellKernel φ) : Fourteen (RingHom.ker φ) :=
  have h := (mem_cellKernel φ z.val).mp z.property
  have hu (a : Rˣ) (ha : φ a = 1) : (a : R) - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_one,ha,sub_self]
  (⟨↑z.val.1-1,hu _ h.1⟩,fun i => ⟨z.val.2.1 i,h.2.1 i⟩,
    fun i => ⟨z.val.2.2.1 i,h.2.2.1 i⟩,⟨↑z.val.2.2.2.1-1,hu _ h.2.2.2.1⟩,
    ⟨z.val.2.2.2.2.1,h.2.2.2.2.1⟩,⟨z.val.2.2.2.2.2,h.2.2.2.2.2⟩)

noncomputable def kernelCellEquiv : Fourteen (RingHom.ker φ) ≃ CellKernel φ where
  toFun := kernelCell φ
  invFun := cellToKernel φ
  left_inv x := by
    rcases x with ⟨a,p,q,b,c,d⟩
    simp [cellToKernel,kernelCell,kerUnit_val]
  right_inv z := by
    apply Subtype.ext
    rcases z with ⟨⟨a,p,q,b,c,d⟩,hz⟩
    simp [cellToKernel,kernelCell,Units.ext_iff,kerUnit_val]

end SplitG2
