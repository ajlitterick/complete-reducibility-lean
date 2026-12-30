import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Opposite
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Compatibility

/-! # Gluing rational witnesses above a defined parabolic

The common lower bound need only be defined over F. It need not be
representable by a rational cocharacter. The intersection need not be
finite.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

variable {S : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalWitness.restrict_defined (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalWitness F K Q H) (hp : IsDefinedParabolic F K P)
    (he : ComponentExtension k (k ⊗[F] A₀) P Q) (hh : H ≤ P) : DefinedWitness F K P H := by
  obtain ⟨d, hd, rfl, hl⟩ := h
  have hm := he.eval (cocharFactorsThrough_dynamicLeviIdeal d).eval_mem_parabolic
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨a, rfl, hcomm⟩ := hp.1.exists_cocharacter_in_levi_of_mem hm
  have ha := he.inf_levi hG hcomm.levi_symm
  exact ⟨a, rfl, ha ▸ hp.2.inf_levi hd.1 hm, (le_inf hh hl).trans ha.le⟩

/-- A rational overgroup admits a rational representative inside any
specified smaller defined relative parabolic. -/
theorem IsRationalParabolic.represent_in_defined (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hq : IsRationalParabolic F K Q)
    (hp : IsDefinedParabolic F K P) (hle : P ≤ Q) :
    ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ Q = dynamicParabolic k (k ⊗[F] A₀) c ∧
      ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ P := by
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := hp.extend hG hK
  have he' := he.eval (cocharFactorsThrough_dynamicLeviIdeal a).eval_mem_parabolic
  obtain ⟨c, hc, hq', hcomm⟩ := hq.align_of_mem hG hK ha fun t => hle (he' t)
  exact ⟨c, hc, hq', he.eval hcomm.eval_mem_parabolic⟩

theorem RationalWitness.inf_of_defined_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hq : RationalWitness F K Q H) (hs : RationalWitness F K S H)
    (hp : IsDefinedParabolic F K P) (hpq : P ≤ Q) (hps : P ≤ S) :
    RationalWitness F K (Q ⊓ S) H := by
  obtain ⟨c, hc, rfl, hm⟩ := hq.parabolic.represent_in_defined hG hK hp hpq
  obtain ⟨d, hd, rfl, hcd⟩ := hs.parabolic.align_of_mem hG hK hc fun t => hps (hm t)
  obtain ⟨a, rfl⟩ := hp.1.isRParabolic
  exact RationalWitness.inf_of_commute hG hc hd hcd
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ a hpq).trans hps)
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ a hps).trans hpq) hq hs

theorem RationalWitness.sInf_of_defined_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hp : IsDefinedParabolic F K P)
    {D : Set (Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))} (hD : ∀ Q ∈ D, RationalWitness F K Q H ∧ P ≤ Q) :
    RationalWitness F K (sInf D) H := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  refine sInf_induction_of_isRParabolic (k := k) (fun Q h => (hD Q h).1.parabolic.geometric.isRParabolic)
    (fun S => RationalWitness F K S H) rationalWitness_top fun Q hQ S hS ih => ?_
  exact (hD Q hQ).1.inf_of_defined_le hG hK ih hp (hD Q hQ).2
    ((le_sInf fun _ h => (hD _ h).2).trans hS)

end AlgebraicGeometry.GroupScheme
