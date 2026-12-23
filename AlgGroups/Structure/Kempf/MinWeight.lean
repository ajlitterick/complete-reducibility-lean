import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Lie.Weights
import AlgGroups.Structure.Lie.WeightSpaceMap

/-!
# Minimal weight of a tangent vector for a cocharacter

For a cocharacter `c` of `G = Spec A` and `v ∈ Lie G = PointDerivation k A`, `minWeight c v` is the
least `n` with `pdWeightProj c n v ≠ 0` (junk value `0` for `v = 0`).

* `pdWeightProj_minWeight_ne_zero`, `minWeight_le`: characterisation of `minWeight` for `v ≠ 0`.
* `pdWeightProj_cocharConj_Ad` and `minWeight_cocharConj_Ad`: equivariance under `G(k)`.
* `minWeight_smul`: invariance under nonzero scalars.
* `mem_iSup_dynWeightSpace_ge_iff`: `v ∈ ⨆_{m ≥ n} dynWeightSpace c m ↔ ∀ m < n, pdWeightProj c m v = 0`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The least element of a finite nonempty set of integers (junk value `0` otherwise). -/
noncomputable def minOfSet (S : Set ℤ) : ℤ :=
  open scoped Classical in
  if h : S.Finite ∧ S.Nonempty then h.1.toFinset.min' (by simpa using h.2) else 0

/-- The least weight `n` with `pdWeightProj c n v ≠ 0` (junk value `0` if `v = 0`). -/
noncomputable def minWeight (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (v : PointDerivation k A) : ℤ :=
  minOfSet {n : ℤ | pdWeightProj c n v ≠ 0}

lemma weightSupport_finite [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (v : PointDerivation k A) :
    {n : ℤ | pdWeightProj c n v ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  refine S.finite_toSet.subset fun n hn => ?_
  by_contra h
  exact hn (hS v n h)

lemma weightSupport_nonempty [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {v : PointDerivation k A} (hv : v ≠ 0) :
    {n : ℤ | pdWeightProj c n v ≠ 0}.Nonempty := by
  by_contra h
  apply hv
  apply eq_zero_of_forall_pdWeightProj_eq_zero c
  intro n
  by_contra hn
  exact h ⟨n, hn⟩

lemma pdWeightProj_minWeight_ne_zero [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {v : PointDerivation k A} (hv : v ≠ 0) :
    pdWeightProj c (minWeight c v) v ≠ 0 :=
  by
    classical
    have h := And.intro (weightSupport_finite c v) (weightSupport_nonempty c hv)
    unfold minWeight minOfSet
    rw [dite_eq_left h]
    simpa using Finset.min'_mem h.1.toFinset (by simpa using h.2)

lemma minWeight_le [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {v : PointDerivation k A} {n : ℤ}
    (hn : pdWeightProj c n v ≠ 0) : minWeight c v ≤ n :=
  by
    classical
    have h := And.intro (weightSupport_finite c v) (Set.nonempty_of_mem (show n ∈ {n : ℤ | pdWeightProj c n v ≠ 0} from hn))
    unfold minWeight minOfSet
    rw [dite_eq_left h]
    exact Finset.min'_le _ _ (by simpa using hn)

lemma pdWeightProj_eq_zero_of_lt_minWeight [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {v : PointDerivation k A} {n : ℤ}
    (hn : n < minWeight c v) : pdWeightProj c n v = 0 := by
  by_contra h
  exact absurd (minWeight_le c h) (not_le.2 hn)

/-- `Ad g` carries the `c`-weight-`n` part to the `g c g⁻¹`-weight-`n` part. -/
theorem pdWeightProj_cocharConj_Ad (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (v : PointDerivation k A) :
    pdWeightProj (cocharConj g c) n (Ad g v) = Ad g (pdWeightProj c n v) := by
  ext a
  rw [pdWeightProj_apply, Ad_apply, Ad_apply, pdWeightProj_apply, dynCoeff_cocharConj,
    conjAlgEquiv_conjAlgEquiv_inv]

/-- `Ad g` is injective, so the weight supports agree. -/
lemma pdWeightProj_cocharConj_Ad_ne_zero_iff (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (v : PointDerivation k A) :
    pdWeightProj (cocharConj g c) n (Ad g v) ≠ 0 ↔ pdWeightProj c n v ≠ 0 := by
  rw [pdWeightProj_cocharConj_Ad]
  exact (map_ne_zero_iff _ (Ad g).injective)

theorem minWeight_cocharConj_Ad (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (v : PointDerivation k A) :
    minWeight (cocharConj g c) (Ad g v) = minWeight c v := by
  unfold minWeight
  rw [show {n : ℤ | pdWeightProj (cocharConj g c) n (Ad g v) ≠ 0} =
    {n : ℤ | pdWeightProj c n v ≠ 0} from
    Set.ext fun n => pdWeightProj_cocharConj_Ad_ne_zero_iff g c n v]

/-- Nonzero scalars do not change `minWeight`. -/
theorem minWeight_smul (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {a : k} (ha : a ≠ 0)
    (v : PointDerivation k A) : minWeight c (a • v) = minWeight c v := by
  unfold minWeight
  rw [show {n : ℤ | pdWeightProj c n (a • v) ≠ 0} = {n : ℤ | pdWeightProj c n v ≠ 0} from
    Set.ext fun n => by simp only [Set.mem_ofPred_eq, map_smul]; exact smul_ne_zero_iff_right ha]

/-- `v` lies in the span of the weight spaces of weight `≥ n` iff all lower projections vanish. -/
theorem mem_iSup_dynWeightSpace_ge_iff [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (v : PointDerivation k A) :
    v ∈ (⨆ (m : ℤ) (_ : n ≤ m), dynWeightSpace c m) ↔ ∀ m < n, pdWeightProj c m v = 0 := by
  constructor
  · intro h m hm
    have key : ∀ x ∈ (⨆ (m : ℤ) (_ : n ≤ m), dynWeightSpace c m), pdWeightProj c m x = 0 := by
      intro x hx
      refine Submodule.iSup_induction _ (motive := fun x => pdWeightProj c m x = 0) hx ?_ ?_ ?_
      · intro j x hx
        refine Submodule.iSup_induction _ (motive := fun x => pdWeightProj c m x = 0) hx ?_ ?_ ?_
        · intro hj x hx
          rw [pdWeightProj_of_mem_dynWeightSpace hx m, ite_eq_right (by omega)]
        · exact map_zero _
        · intro x y hx hy; rw [map_add, hx, hy, add_zero]
      · exact map_zero _
      · intro x y hx hy; rw [map_add, hx, hy, add_zero]
    exact key v h
  · intro h
    exact mem_iSup_dynWeightSpace_of c (fun m => n ≤ m) fun m hm => h m (not_le.1 hm)

/-- The trivial cocharacter has only the weight `0`, so `m(v, 1) ≤ 0`. -/
lemma minWeight_trivial_nonpos [Algebra.FiniteType k A] {v : PointDerivation k A} (hv : v ≠ 0) :
    minWeight (trivialCocharacter k ((Spec ↧A).asOver (Spec ↧k))) v ≤ 0 := by
  by_contra h
  apply pdWeightProj_minWeight_ne_zero (trivialCocharacter k _) hv
  ext a
  rw [pdWeightProj_apply, dynCoeff_trivial (R := k) (A := A) (hn := by omega), map_zero]
  rfl

section Torus

variable [IsAlgClosed k]

variable [Algebra.FiniteType k A]

/-- **`m(v, γ) = ⟨χ, γ⟩`** for `v ≠ 0` of `S`-weight `χ` and `γ ∈ Y(S)`. -/
theorem minWeight_eq_of_mem_pdWeightSpace (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {χ : CharLattice k I}
    {v : PointDerivation k A} (hv : v ≠ 0) (hvχ : v ∈ pdWeightSpace I hT χ)
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ) :
    minWeight γ v = cocharLatticeOf I γ hγ χ := by
  have hd : v ∈ dynWeightSpace γ (cocharLatticeOf I γ hγ χ) := by
    rw [pdWeightSpace_eq_iInf_dynWeightSpace I hT χ] at hvχ
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hvχ γ) hγ
  refine le_antisymm (minWeight_le γ ?_) ?_
  · simpa [pdWeightProj_of_mem_dynWeightSpace hd] using hv
  · by_contra h
    apply pdWeightProj_minWeight_ne_zero γ hv
    simp [pdWeightProj_of_mem_dynWeightSpace hd, ne_of_lt (not_le.mp h)]

end Torus

end GroupScheme
end AlgebraicGeometry
