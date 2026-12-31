import AlgGroups.Structure.CentreQuotient.Basic
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.Structure.Radical.Commuting

/-! # Parabolic membership under an epimorphism with toral connected kernel

For reflection of Levi membership one only needs centrality of the
commutators with a cocharacter. They form a connected family through
the identity, hence lie in the normal torus. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem commutator_in_component {Γ : Subgroup (Pt A)}
    (c : Cocharacter k (Spec[k] A)) (x : Pt A)
    (h : ∀ t, x * cocharEval c t * x⁻¹ * (cocharEval c t)⁻¹ ∈ Γ) (t : kˣ) :
    KillsIdeal k A (closureIdentityIdeal Γ)
      (x * cocharEval c t * x⁻¹ * (cocharEval c t)⁻¹) := by
  let g := (convPost k A (laurentConst k k) x) * orbitHom k k c x⁻¹
  let P := RingHom.ker g.ofConv.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hev (s : kˣ) (a : A) : laurentEvalT k s (g.ofConv a) =
      (x * cocharEval c s * x⁻¹ * (cocharEval c s)⁻¹).ofConv a := by
    rw [← convPost_ofConv_apply]
    dsimp only [g]
    rw [map_mul,convPost_laurentEvalT_laurentConst,convPost_laurentEvalT_orbitHom,
      mul_assoc x, mul_assoc x]
  have hP : vanishingIdeal k A Γ ≤ P := by
    intro a ha
    change g.ofConv a = 0
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro s
    rw [hev]
    exact ha _ (h s)
  have h1 : KillsIdeal k A P (1 : Pt A) := by
    intro a ha
    have he := hev 1 a
    rw [show g.ofConv a = 0 from ha,map_zero,cocharEval_one,mul_one,mul_inv_cancel,
      inv_one,mul_one] at he
    exact he.symm
  intro a ha
  rw [← hev,show g.ofConv a = 0 from closureIdentityIdeal_le Γ P hP h1 ha,map_zero]

variable [IsDomain A]

private theorem normal_torus_component_central {Γ : Subgroup (Pt A)} [hn : Γ.Normal]
    (ht : IsTorusIdeal k A (closureIdentityIdeal Γ)) (x : Pt A)
    (hx : KillsIdeal k A (closureIdentityIdeal Γ) x) : x ∈ center (Pt A) := by
  have hN := isNormal_ofHopfIdeal_of_conj (k := k) (closureIdentityIdeal Γ)
    (fun g _ hy => (mem_killSubgroup_iff _ _).mp (conj_mem_killSubgroup_closureIdentityIdeal
      (Γ := Γ) (g := g) (fun y h => hn.conj_mem y h g) ((mem_killSubgroup_iff _ _).mpr hy)))
  have he := centraliserIdeal_eq_bot_of_normal_torus _ hN ht.isTorus
  refine mem_center_iff.mpr fun y => mul_inv_eq_iff_eq_mul.mp
    ((killsIdeal_centraliserIdeal_kPoints_iff k A _ y).mp ?_ x hx)
  rw [he]
  exact fun a ha => by rw [Ideal.mem_bot.mp ha,map_zero]

private theorem levi_of_toral_kernel
    (hr : IsReductive k (Spec[k] A)) (f : B →ₐc[k] A)
    (ht : IsTorusIdeal k A (closureIdentityIdeal (pull f).ker))
    (c : Cocharacter k (Spec[k] A)) {x : Pt A}
    (hx : pull f x ∈ leviSubgroup k k (cocharPush f c)) : x ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff,killsIdeal_dynamicLeviIdeal_iff_commute] at hx ⊢
  refine CentreQuotient.commute_of_commute_mod_centre hr c x (fun t =>
    normal_torus_component_central ht _ (commutator_in_component c x ?_ t))
  intro t
  have ht' : cocharEval (cocharPush f c) t = pull f (cocharEval c t) :=
    (kPointsPullHom_cocharEval_map f c t).symm
  have hh := hx t
  rw [ht'] at hh
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,← hh]
  group

/-- Reflection of parabolic membership for the map to the image of
a nondegenerate representation. -/
theorem parabolic_of_toral_kernel [Algebra.FiniteType k B] [IsDomain B]
    (hr : IsReductive k (Spec[k] A)) (f : B →ₐc[k] A) (hi : Function.Injective f)
    (ht : IsTorusIdeal k A (closureIdentityIdeal (pull f).ker))
    (c : Cocharacter k (Spec[k] A)) {x : Pt A}
    (hx : pull f x ∈ parSubgroup k k (cocharPush f c)) : x ∈ parSubgroup k k c := by
  obtain ⟨l,v,hl,hv,hx⟩ := exists_levi_mul_unipotent _ ((killsIdeal_parabolic_iff k _).mpr hx)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  obtain ⟨u,hu,rfl⟩ := exists_uniSubgroup_kPointsPullHom_eq f hi c hv
  have hl' : x * u⁻¹ ∈ leviSubgroup k k c := by
    apply levi_of_toral_kernel hr f ht c
    rw [map_mul,map_inv,hx,mul_inv_cancel_right]
    exact hl
  have hp := mul_mem ((killsIdeal_parabolic_iff k _).mp
    (killsIdeal_parabolic_of_levi c ((killsIdeal_levi_iff k _).mpr hl')))
    ((killsIdeal_parabolic_iff k _).mp
      (killsIdeal_parabolic_of_unipotent c ((killsIdeal_unipotent_iff k _).mpr hu)))
  rwa [inv_mul_cancel_right] at hp

end AlgebraicGeometry.GroupScheme
