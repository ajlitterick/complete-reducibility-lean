import Papers.OnRelativeCompleteReducibility.Diagonal.DiagonalSharp
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.Reductive

/-! # Reading relations on diagonal cocharacters from character rows -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}
variable {r : ℕ} {w : Fin d → Fin r → ℤ} {v : Fin d → ℤ}

noncomputable abbrev rowTorus (k : Type u) [Field k] (w : Fin d → Fin r → ℤ) :=
  ClosedSubgroupScheme.ofHopfIdeal k (GLHopf k (Fin d)) (wtTorusIdeal k w)

/-- Factor the map on group algebras, with no assumption on the rank
of the rows or on the field. -/
lemma rowTorus_le (k : Type u) [Field k] (w : Fin d → Fin r → ℤ) :
    rowTorus k w ≤ diagonalTorus k d := by
  let f : DiagM.{u} d →+ DiagM.{u} r :=
    { toFun := fun z => ULift.up (fun l => ∑ i, z.down i * w i l)
      map_zero' := by ext l; simp
      map_add' := by intro x y; ext l; simp [add_mul, Finset.sum_add_distrib] }
  have hf (i) : f (wtVec (glWeights d) i) = wtVec w i := by
    ext l
    simp [f, wtVec, glWeights, ClassicalRoots.eps, Pi.single_apply, ite_mul]
  have he : (AddMonoidAlgebra.mapDomainAlgHom k k f).comp
      (wtBialgHom k (glWeights d)).toAlgHom = (wtBialgHom k w).toAlgHom := by
    apply glHopf_algHom_ext
    intro i j
    change AddMonoidAlgebra.mapDomainAlgHom k k f (wtBialgHom k (glWeights d) (glX k _ i j)) =
      wtBialgHom k w (glX k _ i j)
    rw [wtBialgHom_glX', wtBialgHom_glX']
    split
    · rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, hf]
    · exact map_zero _
  apply (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
  intro a ha
  rw [mem_wtTorusIdeal]
  exact (AlgHom.congr_fun he a).symm.trans (by
    change AddMonoidAlgebra.mapDomainAlgHom k k f (wtBialgHom k (glWeights d) a) = 0
    rw [(mem_wtTorusIdeal _ _ _).mp ha, map_zero])

lemma rowTorus_lift (k : Type u) [Field k] (y : Fin r → ℤ)
    (h : ∀ i, v i = ∑ j, y j * w i j) : v ∈ allowedWeights (rowTorus k w) := by
  rw [mem_allowedWeights_iff, rowTorus, ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff]
  intro a ha
  rw [cocharAlg_cocharOfWeights]
  change GLHopf.cocharBialgHom k v a = 0
  rw [cocharBialgHom_eq_wtEval k y v h, (mem_wtTorusIdeal k w a).mp ha, map_zero]

lemma rowTorus_relation (hv : v ∈ allowedWeights (rowTorus k w)) {a b : GLHopf k (Fin d)}
    (he : wtBialgHom k w a = wtBialgHom k w b) :
    GLHopf.cocharBialgHom k v a = GLHopf.cocharBialgHom k v b := by
  rw [mem_allowedWeights_iff, rowTorus, ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff] at hv
  have h := hv (a - b) ((mem_wtTorusIdeal k w _).mpr (by rw [map_sub, he, sub_self]))
  rw [cocharAlg_cocharOfWeights, map_sub, sub_eq_zero] at h
  exact h

lemma rowTorus_zero (hv : v ∈ allowedWeights (rowTorus k w)) {i : Fin d} (hi : w i = 0) :
    v i = 0 := by
  have he := rowTorus_relation hv (a := glX k _ i i) (b := 1) (by
    rw [wtBialgHom_glX', ite_eq_left rfl, map_one, AddMonoidAlgebra.one_def]
    exact congrArg (fun t => AddMonoidAlgebra.single t (1 : k)) (congrArg ULift.up hi))
  rw [GLHopf.cocharBialgHom_glX, ite_eq_left rfl, map_one, AddMonoidAlgebra.one_def] at he
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

lemma rowTorus_pair (hv : v ∈ allowedWeights (rowTorus k w)) {i j : Fin d} (h : w i + w j = 0) :
    v i + v j = 0 := by
  have he := rowTorus_relation hv (a := glX k _ i i * glX k _ j j) (b := 1) (by
    rw [map_mul, wtBialgHom_glX', wtBialgHom_glX', ite_eq_left rfl, ite_eq_left rfl,
      map_one, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
    exact congrArg (fun t => AddMonoidAlgebra.single t (1 : k)) (congrArg ULift.up h))
  rw [map_mul, GLHopf.cocharBialgHom_glX, GLHopf.cocharBialgHom_glX, ite_eq_left rfl,
    ite_eq_left rfl, ← LaurentPolynomial.T_add, map_one, AddMonoidAlgebra.one_def] at he
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

lemma rowTorus_balance (hv : v ∈ allowedWeights (rowTorus k w)) {i j p q : Fin d}
    (h : w i + w j = w p + w q) : v i + v j = v p + v q := by
  have he := rowTorus_relation hv (a := glX k _ i i * glX k _ j j)
      (b := glX k _ p p * glX k _ q q) (by
    simp only [map_mul, wtBialgHom_glX', ↓reduceIte, AddMonoidAlgebra.single_mul_single]
    exact congrArg (fun t => AddMonoidAlgebra.single t ((1 : k) * 1)) (congrArg ULift.up h))
  simp only [map_mul, GLHopf.cocharBialgHom_glX, ↓reduceIte, ← LaurentPolynomial.T_add] at he
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

lemma cocharOfWeights_inj (k : Type u) [Field k] :
    Function.Injective (cocharOfWeights k (n := Fin d)) := by
  intro a b h
  funext i
  have he := AlgHom.congr_fun (congrArg (cocharAlg k) h) (glX k _ i i)
  rw [cocharAlg_cocharOfWeights, cocharAlg_cocharOfWeights] at he
  change GLHopf.cocharBialgHom k a (glX k _ i i) = GLHopf.cocharBialgHom k b (glX k _ i i) at he
  simp only [GLHopf.cocharBialgHom_glX, ↓reduceIte] at he
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

lemma irred_of_coarsenings (hk : K ≤ diagonalTorus k d) (z : Fin d → ℤ)
    (h : ∀ v ∈ allowedWeights K, (∀ i j, z i ≤ z j → v i ≤ v j) → ∀ i j, v i ≤ v j) :
    IsRelativelyGIrreducible k _ K (dynamicParabolic k _ (cocharOfWeights k z)) := by
  intro c hc
  obtain ⟨v, hv, he⟩ := diagonalSubgroup_weights hk c
  rw [he] at hc ⊢
  exact (parabolic_eq_top_iff_weights v).mpr (h v hv ((parabolic_le_iff_weights _ _).mp hc))

lemma rowTorus_reductive (k : Type u) [Field k] [IsAlgClosed k]
    (hw : AddSubgroup.closure (Set.range w) = ⊤) : (rowTorus k w).IsReductive k :=
  (isTorusIdeal_wtTorusIdeal k hw).isReductive

end AlgebraicGeometry.GroupScheme.«GL»
