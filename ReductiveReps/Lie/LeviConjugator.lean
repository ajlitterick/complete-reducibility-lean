import AlgGroups.Structure.Kempf.RationalComodule
import AlgGroups.Structure.Lie.CentralDifferential
import ReductiveReps.Lie.PositiveConjugacy

/-! # A Levi subgroup obtained from semisimplicity on the Lie algebra

After the fixed lift has been conjugated back to the original vector,
the unipotent factor of each point fixes the differential. The trivial
stabiliser calculation removes that factor. This argument uses no
restriction on the order of the component group.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.LieCorrection
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" j:max => kPointsPullHom (k := k) j
local notation "X" => MonoidHom.range (pull f)
local notation "F" => PointDerivation.map f
local notation "N" => normalizer (X : Set (Pt A))

include hf

private theorem levi_of_stabilises (hX : IsZariskiClosedPoints X)
    (c d : Cocharacter k (Spec[k] B))
    (hfix : ∀ e : B ≃ₐc[k] B,
      (∀ t, pull e.toBialgHom (cocharEval c t) = cocharEval c t) →
        ∀ t, pull e.toBialgHom (cocharEval d t) = cocharEval d t)
    (hstab : ∀ u ∈ uniSubgroup k k c, Ad u (cocharDer k d) = cocharDer k d → u = 1)
    {g : Pt A} (hn : g ∈ N) (hp : g ∈ parSubgroup k k (cocharPush f c))
    (hd : Ad g (F (cocharDer k d)) = F (cocharDer k d)) : g ∈ leviSubgroup k k (cocharPush f c) := by
  let l := limitMapPoints (cocharPush f c) ⟨g,hp⟩
  have h : l⁻¹ * g ∈ X := limit_in_normaliser_coset hX _
    (fun t => ⟨_,kPointsPullHom_cocharEval_map f c t⟩) hn hp
  have hl : l ∈ N := by
    have := inv_mem (le_normalizer h)
    simpa [mul_assoc] using mul_mem hn this
  have hL : l ∈ leviSubgroup k k (cocharPush f c) := limitMapPoints_mem_leviSubgroup _ _
  have he := centralised_by_levi f hf c d hfix hl hL
  obtain ⟨u,hu⟩ := h
  have hu₁ : u ∈ uniSubgroup k k c := by
    apply (kPointsPullHom_mem_uniSubgroup_cocharPush_iff (p := f) hf c u).mp
    rw [hu]
    exact limitMapPoints_inv_mul_mem_uniSubgroup (cocharPush f c) hp
  have hu₂ : Ad u (cocharDer k d) = cocharDer k d := by
    apply differential_injective f hf
    have hh : F (Ad u (cocharDer k d)) = Ad (pull f u) (F (cocharDer k d)) :=
      PointDerivation.map_Ad f u _
    rw [hh,hu,Ad_mul_apply',hd]
    exact (congrArg (Ad l⁻¹) he.symm).trans
      (by rw [← Ad_mul_apply',inv_mul_cancel,map_one,one_apply_eq_self])
  rw [hstab u hu₁ hu₂,map_one,eq_comm,inv_mul_eq_one] at hu
  exact (congrArg (fun x => x ∈ leviSubgroup k k (cocharPush f c)) hu).mp hL

theorem levi_conjugator (hX : IsZariskiClosedPoints X) (K : Ideal A)
    (hr : LinearMap.range F = pointDerivationKill (k := k) K)
    (H : Subgroup (Pt A)) (hn : H ≤ N) (ha : AdStable H (pointDerivationKill K))
    (hs : IsSemisimpleAd K H)
    (T : Ideal B) [T.IsHopfIdeal k] [IsDomain (B ⧸ T)]
    (hB : IsReductive k (Spec[k] B)) (hT : IsMaxTorusIdeal k B T)
    (b : (reductiveRootDatum T hB hT).Base)
    (p : ℕ) [CharP k p] (hb : AboveTwiceCoxeter T hB hT b p)
    (c : Cocharacter k (Spec[k] B)) (hp : H ≤ parSubgroup k k (cocharPush f c)) :
    ∃ u ∈ uniSubgroup k k (cocharPush f c), u ∈ X ∧
      ∀ x ∈ H, u⁻¹ * x * u ∈ leviSubgroup k k (cocharPush f c) := by
  obtain ⟨d,hd,hfix,ho,hstab⟩ := exists_fixed_cochar T hB hT b p hb c
  obtain ⟨E,hE,hD⟩ := lift_central_differential f hf c d K hr H hn hX hp ha hs hd hfix
  obtain ⟨u,hu,h⟩ := ho E hE
  have hu' := kPointsPullHom_mem_uniSubgroup_cocharPush f c hu
  have hup := uniSubgroup_le_parSubgroup _ k hu'
  have hun : pull f u ∈ N := le_normalizer (show pull f u ∈ X from ⟨u,rfl⟩)
  refine ⟨_,hu',⟨u,rfl⟩,fun x hx =>
    levi_of_stabilises f hf hX c d hfix hstab (mul_mem (mul_mem (inv_mem hun) (hn hx)) hun)
      (mul_mem (mul_mem (inv_mem hup) (hp hx)) hup) ?_⟩
  have h' : Ad (pull f u) (F (cocharDer k d)) = F (cocharDer k d + E) :=
    (PointDerivation.map_Ad f u _).symm.trans (congrArg F h)
  rw [Ad_mul_apply',Ad_mul_apply',h',hD _ hx,← h',← Ad_mul_apply',inv_mul_cancel,map_one,
    one_apply_eq_self]

end AlgebraicGeometry.GroupScheme.LieCorrection
