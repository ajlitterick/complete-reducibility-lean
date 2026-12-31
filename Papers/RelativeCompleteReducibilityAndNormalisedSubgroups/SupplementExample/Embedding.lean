import AlgGroups.Structure.Subgroups.SubgroupClass
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Closed

/-! # Closed embeddings of the two connected factors in Remark 3.2 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] (a : k)
local notation:max "A" => Coords a
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "I" S:max => vanishingIdeal k (Coords a) S

omit [IsAlgClosed k] in
theorem matrix_mul (x y : Pt (Coord k)) :
    matrix (x*y).ofConv = matrix x.ofConv * matrix y.ofConv := by
  let f := (GLHopf.pointsEquiv k k (Fin 3)).toMonoidHom.comp
    (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (slGroupIdeal k (Fin 3))))
  apply Subtype.ext
  exact congrArg (fun m => m.val) (map_mul f x y)

noncomputable def evalK : A →ₐ[k] Coord k :=
  point a (false,matrix (AlgHom.id k (Coord k)),0)

theorem evalK_point (x : Coord k →ₐ[k] k) :
    toConv (x.comp (evalK a)) = embed a (matrix x) := by
  rw [evalK,send_point]
  simp only [send,← matrix_map,map_zero,AlgHom.comp_id]
  rfl

theorem SL_embedding :
    ∃ e : (A ⧸ I (K a)) ≃ₐc[k] Coord k, ∀ b, e (Ideal.Quotient.mk _ b) = evalK a b := by
  obtain ⟨f,hf⟩ := exists_bialgHom_of_points (evalK a) (by
    intro x y
    rw [evalK_point,evalK_point,evalK_point,matrix_mul,map_mul])
  have hs : Function.Surjective f := by
    intro b
    refine ⟨coord a b,?_⟩
    rw [hf]
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    rw [map_sub,sub_eq_zero]
    change (toConv (y.ofConv.comp (evalK a))).ofConv (coord a b) = _
    rw [evalK_point]
    change (g a (false,matrix y.ofConv,0)).ofConv (coord a b) = _
    rw [coord_g,show sPoint (matrix y.ofConv) = y.ofConv from matrix_inj (matrix_sPoint _)]
  have hk : ∀ b, f b = 0 ↔ b ∈ I (K a) := by
    intro b
    rw [hf,mem_vanishingIdeal_iff]
    constructor
    · rintro h _ ⟨m,rfl⟩
      rw [← matrix_sPoint (k := k) m,← evalK_point]
      change sPoint m (evalK a b) = 0
      rw [h,map_zero]
    · intro h
      apply eq_zero_of_forall_ofConv (k := k)
      intro y
      have := h _ (show embed a (matrix y.ofConv) ∈ K a from ⟨_,rfl⟩)
      rw [← evalK_point] at this
      exact this
  exact ⟨quotBialgEquivOfSurjective _ f hs hk,hf⟩

theorem K_connected : IsConnectedClosedPoints (K a) := by
  obtain ⟨e,_⟩ := SL_embedding a
  exact ⟨K_closed a,(Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_bialgEquiv e)⟩

theorem K_reductive : IsReductive k (Spec[k] (A ⧸ I (K a))) := by
  obtain ⟨e,_⟩ := SL_embedding a
  exact isReductive_of_bialgEquiv e (isReductive_sl k 3)

local instance : IsDomain (GaHopf k) := inferInstanceAs (IsDomain (Polynomial k))
local instance : Algebra.FiniteType k (GaHopf k) :=
  inferInstanceAs (Algebra.FiniteType k (Polynomial k))

noncomputable def evalU : A →ₐ[k] GaHopf k := point a (false,1,GaHopf.X k)

theorem evalU_point (x : Pt (GaHopf k)) :
    toConv (x.ofConv.comp (evalU a)) = translate a (Ga.pointsEquiv k k x) := by
  rw [evalU,send_point]
  simp only [send,map_one]
  rfl

theorem Ga_embedding :
    ∃ e : (A ⧸ I (U a)) ≃ₐc[k] GaHopf k, ∀ b, e (Ideal.Quotient.mk _ b) = evalU a b := by
  obtain ⟨f,hf⟩ := exists_bialgHom_of_points (evalU a) (by
    intro x y
    rw [evalU_point,evalU_point,evalU_point,map_mul,map_mul])
  have hs : Function.Surjective f := by
    let j := GaHopf.aeval k (height a)
    have he : f.toAlgHom.comp j = AlgHom.id k (GaHopf k) := by
      apply GaHopf.algHom_ext
      change f (GaHopf.aeval k (height a) (GaHopf.X k)) = GaHopf.X k
      rw [GaHopf.aeval_X,hf]
      exact congrArg (fun p : Data (GaHopf k) => p.2.2)
        (send_generic a (false,1,GaHopf.X k))
    exact fun b => ⟨j b,AlgHom.congr_fun he b⟩
  have hk : ∀ b, f b = 0 ↔ b ∈ I (U a) := by
    intro b
    rw [hf,mem_vanishingIdeal_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      obtain ⟨v,rfl⟩ := (Ga.pointsEquiv k k).surjective x
      rw [← evalU_point]
      change v.ofConv (evalU a b) = 0
      rw [h,map_zero]
    · intro h
      apply eq_zero_of_forall_ofConv (k := k)
      intro v
      have hh := h _ (show translate a (Ga.pointsEquiv k k v) ∈ U a from ⟨_,rfl⟩)
      rw [← evalU_point] at hh
      exact hh
  exact ⟨quotBialgEquivOfSurjective _ f hs hk,hf⟩

theorem U_connected : IsConnectedClosedPoints (U a) := by
  obtain ⟨e,_⟩ := Ga_embedding a
  exact ⟨U_closed a,(Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_bialgEquiv e)⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
