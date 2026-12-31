import AlgGroups.Structure.GIT.TupleOrbits.Boundary
import AlgGroups.Structure.GIT.TupleOrbits.TensorPoints
import AlgGroups.Structure.SimpleFactors.TupleHopf

/-! # Translates of orbits under the identity component

Translation of each entry by an element centralising the actor preserves
specialisation. An orbit cannot specialise strictly to one obtained by a
symmetry of this relation. Otherwise iteration would give a strictly
ascending chain of ideals of the tuple algebra.
-/
open AlgebraicGeometry WithConv Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme.RelativeOrbit
open DisconnectedKempf
variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {n : ℕ}
local notation "P" => WithConv (A →ₐ[k] k)
local notation "R" => tupleFun k A (Fin n)
variable {S : Subgroup (WithConv (A →ₐ[k] k))} {v w : Fin n → WithConv (A →ₐ[k] k)}

private theorem right_tupleFun (c : Fin n → P) {f : (Fin n → P) → k} (hf : f ∈ R) :
    (fun x => f (x * c)) ∈ R := by
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨⟨i,a⟩,rfl⟩ := h
    change (fun x : Fin n → P => (x i * c i).ofConv a) ∈ R
    simp_rw [← comp_rightTransAlgHom]
    exact coord_mem_tupleFun _ _
  | algebraMap r => exact (R).algebraMap_mem r
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

private theorem right_specialisation {c : Fin n → P}
    (hc : ∀ i, c i ∈ centralizer (S : Set P)) (h : InClosure S v w) :
    InClosure S (v * c) (w * c) := by
  intro f hf hz
  refine h _ (right_tupleFun c hf) fun g hg => ?_
  have he : conjTuples (Fin n) g v * c = conjTuples (Fin n) g (v * c) := by
    ext i : 1
    simp only [Pi.mul_apply,conjTuples_apply,mul_assoc,(hc i) g⁻¹ (S.inv_mem hg)]
  simpa only [he] using hz g hg

theorem right_specialisation_iff {c : Fin n → P}
    (hc : ∀ i, c i ∈ centralizer (S : Set P)) :
    InClosure S (v * c) (w * c) ↔ InClosure S v w := by
  refine ⟨fun h => ?_,right_specialisation hc⟩
  simpa only [mul_inv_cancel_right] using
    right_specialisation (c := c⁻¹) (fun i => inv_mem (hc i)) h

theorem normal_specialisation_iff {a : P} (ha : a ∈ normalizer (S : Set P)) :
    InClosure S (conjTuples (Fin n) a v) (conjTuples (Fin n) a w) ↔ InClosure S v w := by
  have forward {x y : Fin n → P} {g : P} (hg : g ∈ normalizer (S : Set P))
      (h : InClosure S x y) :
      InClosure S (conjTuples (Fin n) g x) (conjTuples (Fin n) g y) := by
    intro f hf hz
    refine h _ (tupleFun_conj_mem hf g) fun b hb => ?_
    have hx := hz _ ((mem_normalizer_iff.mp hg b).mp hb)
    rwa [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right,map_mul] at hx
  refine ⟨fun h => ?_,forward ha⟩
  have ht := forward (inv_mem ha) h
  rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one] at ht
  exact ht

private def equations (S : Subgroup P) (v : Fin n → P) : Ideal R where
  carrier := {f | ∀ g ∈ S, f.val (conjTuples (Fin n) g v) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg a ha
    exact (congrArg₂ (· + ·) (hf a ha) (hg a ha)).trans (zero_add _)
  smul_mem' := by
    intro f g hg a ha
    exact (congrArg (f.val (conjTuples (Fin n) a v) * ·) (hg a ha)).trans (mul_zero _)

private theorem equations_le : equations S v ≤ equations S w ↔ InClosure S v w := by
  constructor
  · intro h f hf h₀
    have he := (show (⟨f,hf⟩ : R) ∈ equations S w from h h₀) 1 (one_mem S)
    rw [map_one] at he
    exact he
  · intro h f hf g hg
    exact move_closure hg h _ f.property hf

theorem reverse_symmetry [Algebra.FiniteType k A]
    (F : (Fin n → P) → (Fin n → P))
    (he : ∀ x y, InClosure S (F x) (F y) ↔ InClosure S x y)
    (h : InClosure S v (F v)) : InClosure S (F v) v := by
  have : Algebra.FiniteType k R :=
    .of_surjective _ (productCoordinates_surjective (k := k) (A := A) (n := Fin n))
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  by_contra hn
  let bad : Set (Ideal R) :=
    {J | ∃ x, J = equations S x ∧ InClosure S x (F x) ∧ ¬ InClosure S (F x) x}
  obtain ⟨_,⟨x,rfl,hx,hx'⟩,hm⟩ := wellFounded_gt.has_min bad ⟨_,v,rfl,h,hn⟩
  apply hm _ ⟨F x,rfl,(he _ _).mpr hx,mt (he _ _).mp hx'⟩
  exact lt_of_le_not_ge (equations_le.mpr hx) (mt equations_le.mp hx')

end AlgebraicGeometry.GroupScheme.RelativeOrbit
