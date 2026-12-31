import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Component

/-! # Accuracy check for the preimage step in the proof of Theorem 4.8(2)

Take G = K = H to be the two-point quotient from the check of
Theorem 4.3(1). Then N = C = G, so the quotient is trivial.
The full inverse image in the printed proof is strictly larger than
the identity component of the normaliser of HC.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "comp₀" X:max => killSubgroup (k := k) (closureIdentityIdeal X)

/-- Data and strict reverse inclusion for the two-point example with H = K = G. -/
def CliffordFailure {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] (π : B →ₐc[k] A) : Prop :=
  let H := (⊤ : Subgroup (Pt A))
  let K₀ := comp₀ H
  let C := centralizer (K₀ : Set (Pt A))
  let D := normalizer ((H ⊔ C : Subgroup (Pt A)) : Set (Pt A))
  let E := centralizer (H.map (pull π) : Set (Pt B))
  IsReductive k (Spec[k] A) ∧ Nat.card (Pt A) = 2 ∧
  IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.top _) ⊤ ∧
  K₀ = ⊥ ∧ normalizer (K₀ : Set (Pt A)) = ⊤ ∧ C = ⊤ ∧
  Function.Surjective (pull π) ∧ (pull π).ker = C ∧ kerIdeal π = vanishingIdeal k A C ∧
  comp₀ D < (comp₀ E).comap (pull π)

omit [CharP k 2] in
private theorem failure {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (π : B →ₐc[k] A) (hA : IsReductive k (Spec[k] A)) (hn : Nat.card (Pt A) = 2)
    (hs : Function.Surjective (pull π)) (hk : (pull π).ker = ⊤)
    (hi : kerIdeal π = vanishingIdeal k A ⊤) : CliffordFailure k π := by
  classical
  have : Finite (Pt A) := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  let _ := Fintype.ofFinite (Pt A)
  unfold CliffordFailure
  intro H K₀ C D E
  have h₀ : K₀ = ⊥ := by
    have he := closureIdentityIdeal_eq_of_finset_cover (show (⊥ : Subgroup (Pt A)) ≤ H from bot_le)
      Finset.univ (fun g _ => ⟨g,Finset.mem_univ _,by simp⟩)
    apply eq_bot_iff.mpr
    intro g hg
    rw [show K₀ = comp₀ H from rfl,mem_killSubgroup_iff,he] at hg
    refine mem_of_mem_killSubgroup_closureIdentityIdeal ?_ ((mem_killSubgroup_iff _ _).mpr hg)
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply WithConv.ofConv_injective
    ext a
    have hx' := hx (a - algebraMap k A ((1 : Pt A).ofConv a)) (by
      intro y hy
      rw [Subgroup.mem_bot.mp hy]
      simp)
    simpa [sub_eq_zero] using hx'
  have hc : C = ⊤ := by
    apply top_unique
    intro x _
    refine mem_centralizer_iff.mpr fun y hy => ?_
    rw [Subgroup.mem_bot.mp (h₀.le hy),one_mul,mul_one]
  have hd : D = H := by
    change normalizer ((⊤ ⊔ C : Subgroup (Pt A)) : Set (Pt A)) = ⊤
    rw [top_sup_eq,normalizer_eq_top]
  have hp : (comp₀ E).comap (pull π) = ⊤ := by
    apply top_unique
    intro x hx
    rw [Subgroup.mem_comap,MonoidHom.mem_ker.mp (hk.ge hx)]
    exact one_mem _
  obtain ⟨x,y,hxy,_⟩ := Nat.card_eq_two_iff.mp hn
  have : Nontrivial (Pt A) := ⟨x,y,hxy⟩
  refine ⟨hA,hn,IsRelativelyGIrreducible.isRelativelyGCompletelyReducible
    (fun _ h => top_le_iff.mp h),h₀,?_,hc,hs,hk.trans hc.symm,by rw [hc]; exact hi,?_⟩
  · rw [h₀,normalizer_eq_top]
  · rw [hd,hp]
    change K₀ < ⊤
    rw [h₀]
    exact bot_lt_top

/-- The inclusion used in the proof can fail even with H relatively
completely reducible. The strict inequality is the reverse of that inclusion. -/
theorem theorem_4_8_2_proof_counterexample :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : Algebra.FiniteType k A)
      (_ : _root_.IsReduced A) (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B)
      (_ : Algebra.FiniteType k B) (_ : _root_.IsReduced B) (π : B →ₐc[k] A),
      CliffordFailure k π := by
  obtain ⟨_,_,_,_,_,_,A,_,_,_,_,_,hA,_,_,_,hn,_⟩ := theorem_4_3_1_counterexample k
  obtain ⟨B,_,_,_,_,π,hs,hk,hi⟩ := SmoothQuotient.exists_quotient
    (⊤ : Subgroup (Pt A)) (fun _ _ => Subgroup.mem_top _)
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,B,inferInstance,
    inferInstance,inferInstance,inferInstance,π,failure k π hA hn hs hk hi⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
