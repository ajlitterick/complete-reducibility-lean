/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Existence.E8
import CompleteReducibility.SimplyConnectedOfTypeDetOne
import AlgGroups.Structure.Classical.Types
import AlgGroups.Structure.Isogeny.Root
import ReductiveReps.Isomorphism.SimplyConnectedCover
import AlgGroups.Structure.Levi.LeviRootDatum

/-!
# Existence of simply connected groups of the types `A`, `B`, `C`, `D` and `E`

* `isSimplyConnectedOfType_of`: a connected reductive group which has type `t` and is simply connected for one maximal torus is `IsSimplyConnectedOfType`.
* `exists_isSimplyConnectedOfType`: if there is a connected reductive group of type `t`, then there is a simply connected group of type `t`: the simply
  connected cover of the derived group.
* `exists_isSimplyConnectedOfType_E8`, `_E7`, `_E6`: the derived groups of Levi subgroups of the group of type `E₈` have the types `E₇`, `E₆`.
* `exists_isSimplyConnectedOfType_A`, `_B`, `_C`, `_D`: from the classical groups.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme


variable (k : Type u) [Field k] [IsAlgClosed k]

variable {k} in
/-- One maximal torus suffices. -/
theorem isSimplyConnectedOfType_of {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (hsc : IsSimplyConnected I hred hT) : IsSimplyConnectedOfType k A t :=
  ⟨⟨inferInstance, hred, I, inferInstance, inferInstance, hT, ht⟩, fun _ _ _ _ _ hJ =>
    ⟨isOfDynkinType_of_isMaxTorus (hT₀ := hT) hJ ht, isSimplyConnected_of_isMaxTorus (hT₀ := hT) hJ hsc⟩⟩

variable {k} in
/-- **From some group of type `t` to a simply connected one.** -/
theorem exists_isSimplyConnectedOfType {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] {t : SimpleDynkinType}
    (hA : IsConnectedReductiveOfType k A t) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E t := by
  obtain ⟨_, hred, I, _, _, hT, ht⟩ := hA
  obtain ⟨I', _, _, hT', -, hss', ht'⟩ := exists_derived_isSemisimple_isOfDynkinType I hred hT ht
  obtain ⟨A', i1, i2, i3, i4, hred', J, i5, i6, hJ, f, hle, hf⟩ := centralIsogenyFromSimplyConnected (k := k) (A ⧸ derivedIdeal k A)
    (isReductive_derivedSubgroup hred) I' hT' hss'
  exact ⟨A', i1, i2, i3, isSimplyConnectedOfType_of hred' J hJ (hf.isOfDynkinType ht') hf.2.2.1⟩

/-- Type `E₈`. -/
theorem exists_isSimplyConnectedOfType_E8 :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E .E8 := by
  obtain ⟨E, i1, i2, i3, i4, hred, ⟨I, i5, i6, hT⟩, h⟩ := exists_group_E8 k
  exact ⟨E, i1, i2, i3, isSimplyConnectedOfType_of hred I hT (h I i5 i6 hT).1 (h I i5 i6 hT).2⟩

/-- **Diagrams inside the diagram of `E₈`.** -/
theorem exists_isSimplyConnectedOfType_of_submatrix (t : SimpleDynkinType) {f : Fin t.rank → Fin 8} (hf : Function.Injective f)
    (hcart : t.cartanMatrix = SimpleDynkinType.E8.cartanMatrix.submatrix f f) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E t := by
  obtain ⟨E, i1, i2, i3, i4, hred, ⟨I, i5, i6, hT⟩, h⟩ := exists_group_E8 k
  obtain ⟨c, h1, h2, h3, I', h4, h5, h6, h7⟩ := exists_levi_derived_isOfDynkinType I hred hT .E8 t hf hcart (h I i5 i6 hT).1
  exact exists_isSimplyConnectedOfType ⟨h2, h3, I', h4, h5, h6, h7⟩

/-- Type `E₇`. -/
theorem exists_isSimplyConnectedOfType_E7 :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E .E7 :=
  exists_isSimplyConnectedOfType_of_submatrix k .E7 (f := Fin.castLE (by norm_num : 7 ≤ 8)) (Fin.castLE_injective _)
    SimpleDynkinType.cartanMatrixE7_eq_submatrix_E8.symm

/-- Type `E₆`. -/
theorem exists_isSimplyConnectedOfType_E6 :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E .E6 :=
  exists_isSimplyConnectedOfType_of_submatrix k .E6 (f := Fin.castLE (by norm_num : 6 ≤ 8)) (Fin.castLE_injective _) cartanMatrixE6_eq_submatrix_E8.symm

/-- Type `A_n`: `SL_{n+1}`. -/
theorem exists_isSimplyConnectedOfType_A (n : ℕ) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E (.A n) :=
  ⟨GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1)), inferInstance, inferInstance, inferInstance,
    isSimplyConnectedOfType_of (isReductive_sl k (n + 1)) _ (isMaxTorusIdeal_slTorus k n) (isOfDynkinType_sl k n) (isSimplyConnected_sl k n)⟩

/-- Type `B_n`: the simply connected cover of `SO_{2n+1}`. -/
theorem exists_isSimplyConnectedOfType_B (n : ℕ) (hn : 1 ≤ n) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E (.B n) :=
  exists_isSimplyConnectedOfType ⟨inferInstance, _, _, inferInstance, inferInstance, _, Orth.isOfDynkinType_soB k n hn⟩

/-- Type `D_n`: the simply connected cover of `SO_{2n}`. -/
theorem exists_isSimplyConnectedOfType_D (n : ℕ) (hn : 4 ≤ n) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E (.D n) :=
  exists_isSimplyConnectedOfType ⟨inferInstance, _, _, inferInstance, inferInstance, _, Orth.isOfDynkinType_soD k n hn⟩

/-- Type `C_n`: `Sp_{2n}`. -/
theorem exists_isSimplyConnectedOfType_C (n : ℕ) (hn : 1 ≤ n) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (_ : Algebra.FiniteType k E), IsSimplyConnectedOfType k E (.C n) :=
  ⟨GLHopf k (Fin n ⊕ Fin n) ⧸ spConnIdeal (Fin n) k, inferInstance, inferInstance, inferInstance,
    isSimplyConnectedOfType_of (isReductive_spConn k n) _ (isMaxTorusIdeal_map_spTorusIdeal k n) (isOfDynkinType_sp k n hn) (isSimplyConnected_sp k n hn)⟩

end GroupScheme
end AlgebraicGeometry
