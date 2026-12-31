import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import AlgGroups.LinearAlgebra.FieldOfDefinition
import AlgGroups.Foundations.Hopf.ScalarTower
import AlgGroups.Structure.Dynamic.CocharacterGalois

/-! # Separable descent of a Galois-stable ideal

Take the space of relations among a finite list of ground coordinates
modulo the ideal. A reduced basis over the separable closure has fixed
coefficients, so each relation descends.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)

private theorem descend_relations [IsAlgClosed k]
    (I J : Ideal Gr) (hi : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ I, semi γ x ∈ I)
    (hj : ∀ a : A, 1 ⊗ₜ[F] a ∈ I → 1 ⊗ₜ[F] a ∈ J)
    {T : Type u} [Fintype T] (a : T → A) (v : T → Sep)
    (hv : ∑ i, (v i : k) ⊗ₜ[F] a i ∈ I) :
    ∑ i, (v i : k) ⊗ₜ[F] a i ∈ J := by
  let φ : (T → Sep) → Gr := fun w => ∑ i, (w i : k) ⊗ₜ[F] a i
  have hadd (x y : T → Sep) : φ (x + y) = φ x + φ y := by
    simp only [φ, Pi.add_apply, IntermediateField.coe_add, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
  have hsmul (r : Sep) (x : T → Sep) : φ (r • x) = (r : k) • φ x := by
    simp only [φ, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul,
      Finset.smul_sum, TensorProduct.smul_tmul']
  have hzero : φ 0 = 0 := by simp [φ]
  let U (L : Ideal Gr) : Submodule Sep (T → Sep) :=
    { carrier := {w | φ w ∈ L}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, hzero] using (L.zero_mem)
      add_mem' := fun {x y} hx hy => by
        change φ (x + y) ∈ L
        rw [hadd]
        exact L.add_mem hx hy
      smul_mem' := fun r x hx => by
        change φ (r • x) ∈ L
        rw [hsmul]
        exact (L.restrictScalars k).smul_mem _ hx }
  obtain ⟨S,w,hW,hsp,hbit,hdet⟩ := FieldOfDefinition.exists_reduced_basis (U I)
  have hle : Submodule.span Sep (Set.range w) ≤ U J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    have hrat (i : T) : (w m i : k) ∈ (algebraMap F k).range := by
      apply FieldOfDefinition.mem_range_of_forall_algEquiv (mem_separableClosure_iff.mp (w m i).2)
      intro γ
      let z : T → Sep := fun j => ⟨γ (w m j), (map_mem_separableClosure_iff γ.toAlgHom).mpr
        (w m j).2⟩
      have hz : z ∈ U I := by
        have he : φ z = semi γ (φ (w m)) := by
          simp only [φ, z, map_sum, semi_tmul]
        change φ z ∈ I
        rw [he]
        exact hi γ _ (hW m)
      have he := hdet _ ((U I).sub_mem hz (hW m)) fun j hj' => by
        rw [Pi.sub_apply,sub_eq_zero]
        apply Subtype.ext
        change γ (w m j) = (w m j : k)
        rcases hbit m j hj' with h | h <;> simp [h]
      exact congrArg Subtype.val (congrFun (sub_eq_zero.mp he) i)
    choose r hr using hrat
    have he : φ (w m) = 1 ⊗ₜ[F] (∑ i, r i • a i) := by
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr]
    have h := hW m
    change φ (w m) ∈ I at h
    change φ (w m) ∈ J
    rw [he] at h ⊢
    exact hj _ h
  exact hle (hsp hv)

theorem descend_separable_ideal [IsAlgClosed k] (I : Ideal Gr)
    (hi : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ I, semi γ x ∈ I)
    (he : ∃ L : Ideal (Sep ⊗[F] A), I.map (towerEquiv F Sep k A).toAlgEquiv.toAlgHom.toRingHom =
      L.map (Algebra.TensorProduct.includeRight : (Sep ⊗[F] A) →ₐ[Sep] (k ⊗[Sep] (Sep ⊗[F] A))).toRingHom) :
    ∃ J : Ideal A, I = J.map (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr) := by
  let i := (Algebra.TensorProduct.includeRight : A →ₐ[F] Gr).toRingHom
  let J := I.comap i
  refine ⟨J, le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr le_rfl)⟩
  obtain ⟨L,hL⟩ := he
  let e := towerEquiv F Sep k A
  have h : (I.map e.toAlgEquiv.toAlgHom.toRingHom).map e.symm.toAlgEquiv.toAlgHom.toRingHom = I := by
    rw [Ideal.map_map]
    have heq : e.symm.toAlgEquiv.toAlgHom.toRingHom.comp e.toAlgEquiv.toAlgHom.toRingHom =
        RingHom.id Gr := RingHom.ext fun a => e.symm_apply_apply a
    rw [heq, Ideal.map_id]
  rw [← h, hL]
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.map_le_iff_le_comap.mpr
  intro b hb
  have hb' : e.symm (1 ⊗ₜ[Sep] b) ∈ I := by
    rw [← h,hL]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
  change e.symm (1 ⊗ₜ[Sep] b) ∈ J.map i
  obtain ⟨T,hT⟩ := TensorProduct.exists_finset b
  rw [hT, ← Finset.sum_attach] at hb' ⊢
  simp only [TensorProduct.tmul_sum, map_sum, e, towerEquiv_symm_tmul, Algebra.smul_def,
    mul_one] at hb' ⊢
  exact descend_relations I (J.map i) hi (fun _ hx => Ideal.mem_map_of_mem _ hx)
    (fun x : T => x.val.2) (fun x => x.val.1) hb'

end AlgebraicGeometry.GroupScheme
