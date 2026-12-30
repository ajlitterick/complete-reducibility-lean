import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitSpecialisation

/-! # Finite projections separating a simultaneous orbit closure -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}
  {n : ℕ} {S : Subgroup (WithConv (A →ₐ[k] k))}
  (f : GLHopf k (Fin n) →ₐc[k] A)

variable {J : Type*} {t : J → I}

lemma tupleFun_reindex {F : (J → WithConv (A →ₐ[k] k)) → k}
    (hF : F ∈ tupleFun k A J) (t : J → I) :
    (fun z => F (z ∘ t)) ∈ tupleFun k A I := by
  induction hF using Algebra.adjoin_induction with
  | mem F h =>
    obtain ⟨⟨i,a⟩,rfl⟩ := h
    exact coord_mem_tupleFun (t i) a
  | algebraMap r => exact (tupleFun k A I).algebraMap_mem r
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

lemma reindex (hx : InClosure S v x) (t : J → I) :
    InClosure S (v ∘ t) (x ∘ t) :=
  fun _ hF h => hx _ (tupleFun_reindex hF t) h

theorem exists_generating_subtuple (v : I → WithConv (A →ₐ[k] k)) :
    ∃ (m : ℕ) (t : Fin m → I), Function.Injective t ∧
      m ≤ Module.finrank k (algebra f v) - 1 ∧ m ≤ n ^ 2 - 1 ∧
      algebra f (v ∘ t) = algebra f v := by
  obtain ⟨m,t,ht,hm,he⟩ := Algebra.exists_subfamily_adjoin_eq k (mat f ∘ v)
  exact ⟨m,t,ht,hm,hm.trans (Nat.sub_le_sub_right (MatrixTuple.finrank_le_sq _) 1),he⟩

lemma algebra_eq_generated (v : I → WithConv (A →ₐ[k] k)) :
    algebra f v = MatrixTuple.generated k f (Set.range (Spec.mapMulEquiv ∘ v)) := by
  rw [MatrixTuple.generated,← Set.range_comp]
  rfl

variable {f}

theorem parabolic_iff (hf : Function.Surjective f) (ht : algebra f (v ∘ t) = algebra f v)
    (c : Cocharacter k (Spec[k] A)) :
    (∀ i, v (t i) ∈ parSubgroup k k c) ↔ ∀ i, v i ∈ parSubgroup k k c := by
  refine ⟨fun h i => ?_,fun h i => h (t i)⟩
  rw [algebra_eq_generated,algebra_eq_generated] at ht
  have hh : Set.range (Spec.mapMulEquiv ∘ v ∘ t) ⊆ dynamicParabolic k A c := by
    rintro _ ⟨j,rfl⟩
    exact (mem_dynamicParabolic_mapMulEquiv_iff k A c _).mpr (h j)
  apply (mem_dynamicParabolic_mapMulEquiv_iff k A c _).mp
  exact MatrixTuple.subset_parabolic_of_le hf ht.ge c hh (Set.mem_range_self i)

/-- The quotient maps agree on all generators as soon as they agree
on a generating subtuple. The acting subgroups may even differ. -/
theorem ext_closure {T : Subgroup (WithConv (A →ₐ[k] k))} (hf : Function.Surjective f)
    (ht : algebra f (v ∘ t) = algebra f v) (hx : InClosure S v x)
    (hw : InClosure T v w) (he : x ∘ t = w ∘ t) : x = w := by
  have hh : substitution f hx = substitution f hw := by
    apply AlgHom.ext_of_eq_adjoin
      (show algebra f v = Algebra.adjoin k (Set.range (mat f ∘ v ∘ t)) from ht.symm)
    rintro _ ⟨i,rfl⟩
    change substitution f hx (generator f v (t i)) = substitution f hw (generator f v (t i))
    rw [substitution_apply,substitution_apply,show x (t i) = w (t i) from congrFun he i]
  funext i
  apply mat_injective f hf
  rw [← substitution_apply f hx,← substitution_apply f hw,hh]

/-- One choice works simultaneously for every subgroup acting on the
tuple, and uses at most dim A(v) − 1 of its entries. -/
theorem orbit_iff (hf : Function.Surjective f) (ht : algebra f (v ∘ t) = algebra f v)
    (hx : InClosure S v x) (g : WithConv (A →ₐ[k] k)) :
    x = conjTuples I g v ↔ x ∘ t = conjTuples J g (v ∘ t) := by
  refine ⟨fun h => by rw [h]; rfl,fun h => ?_⟩
  exact ext_closure hf ht hx (inClosure_of_mem (Subgroup.mem_top g) v) h

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
