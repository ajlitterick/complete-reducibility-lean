import CompleteReducibility.Relative.Descent.BoundaryStates
import CompleteReducibility.Relative.Descent.WeightAlignment

/-! # A Galois-invariant properly destabilising parabolic

Optimise over the finite Galois field of definition of the initial
destabilising cocharacter. The resulting *parabolic* descends. The
optimising cocharacter itself need not be fixed.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

open RationalKempf

variable {F E k A B : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra k B]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {f : (k ⊗[F] A) →ₐc[k] B} [IsAlgClosed k] [Algebra.FiniteType F A]
  [Normal F E] [Normal F k] [IsDomain B] [Algebra.FiniteType k B]
  {r : Cocharacter k (Spec[k] B)} {T : Ideal B} [T.IsHopfIdeal k] [IsDomain (B ⧸ T)]
  {L : Submodule ℤ (CocharLattice k T)}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

set_option maxHeartbeats 600000 in
private theorem RegularOver.optimum [Fintype (E ≃ₐ[F] E)] (hr : RegularOver E K f r T)
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    (hL : IsRationalLattice E K f hr.torus.isTorus L)
    {m n : Cocharacter k (Spec[k] B) → ℤ} (hm : IsStateFunction T m) (hn : IsStateFunction T n)
    (hex : ∃ a : YOver E K, ∀ σ : E ≃ₐ[F] E,
      0 < m (ha.lift (actOver hf σ a)) ∧ 0 ≤ n (ha.lift (actOver hf σ a))) :
    ∃ a : YOver E K, (0 < m (ha.lift a) ∧ 0 ≤ n (ha.lift a)) ∧
      ∀ σ : E ≃ₐ[F] E, dynamicParabolic k Gr (actOver hf σ a).val = dynamicParabolic k Gr a.val := by
  have : Module.Finite ℤ (CocharLattice k T) := moduleFinite_cocharLattice T hr.torus.isTorus
  have : Module.Free ℤ (CocharLattice k T) := free_cocharLattice' T hr.torus.isTorus
  obtain ⟨b,hbs,hbp,hb⟩ := torus_form L hr.torus
  let q : YOver E K → ℤ := fun a => ⌊weylLength hr.torus (ha.lift a) ^ 2⌋
  have hq (i : actorPoints E K f) (y : L) : q (hL.chart i y) = b y y := by
    unfold q
    rw [hL.lift_chart ha]
    exact hb i.val y
  have hstates := torus_states hr.torus.isTorus L (e := hL.chart) (p := ha.lift)
    (g := fun i => i.val) (hL.lift_chart ha) hm hn
  choose d τ hcompat using hr.compatible hG hK hf ha hs hL
  have hinj : Function.Injective (d 1) := by
    intro x y he
    apply hL.inj ha 1
    rw [← actOver_one hf (hL.chart 1 x), ← actOver_one hf (hL.chart 1 y), hcompat,hcompat,he]
  obtain ⟨a,ha'⟩ := hex
  have hpos : ∃ a : YOver E K, ∃ t : ℤ, ∀ σ : E ≃ₐ[F] E, 0 < t ∧
      t ≤ m (ha.lift (actOver hf σ a)) ∧ 0 ≤ n (ha.lift (actOver hf σ a)) :=
    ⟨a,1,fun σ => ⟨by decide,Int.lt_iff_add_one_le.mp (ha' σ).1,(ha' σ).2⟩⟩
  obtain ⟨c,t,hc,hi⟩ := invariant_parabolic hbs hbp hq hstates (actOver_mul hf)
    (actOver_one hf) hcompat hinj (hr.aligns hG hK hf ha hs hL hm hn) hpos
  exact ⟨c,⟨hc.1.trans_le hc.2.1,hc.2.2⟩,hi⟩

theorem ConnectedActor.invariant [FiniteDimensional F E]
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    (hh : IsDefinedOver F H) {c : Cocharacter k (Spec[k] Gr)}
    (hc : YIn E K c) (hp : ProperTest K H c) :
    ∃ a : YOver E K, ProperTest K H a.val ∧
      ∀ γ : k ≃ₐ[F] k, dynamicParabolic k Gr (twistCochar γ a.val) = dynamicParabolic k Gr a.val := by
  classical
  have := isReduced_of_isReductive hG
  obtain ⟨r,T,hr⟩ := ha.regular E
  have := hr.torus.isHopfIdeal
  have := hr.torus.isDomain
  obtain ⟨L,hL⟩ := exists_rationalLattice E K f hr.torus.isTorus
  let a : YOver E K := ⟨c,hc⟩
  have hp' : ProperTest K H (cocharPush f (ha.lift a)) := by rw [ha.lift_eq]; exact hp
  obtain ⟨m,n,hm,hn,ht⟩ := exists_proper_states hG ha T hr.torus.isTorus hp'
  have hp'' (x : YOver E K) :
      ProperTest K H x.val ↔ 0 < m (ha.lift x) ∧ 0 ≤ n (ha.lift x) := by
    have h := ht (ha.lift x)
    rwa [ha.lift_eq] at h
  obtain ⟨b,hb,hi⟩ := hr.optimum hG hK hf ha hs hL hm hn
    ⟨a,fun σ => (hp'' _).mp (twist_proper (σ.liftNormal k) hf hh hp)⟩
  refine ⟨b,(hp'' b).mpr hb,fun γ => ?_⟩
  rw [b.2.1.twist_eq (γ := γ) (δ := (γ.restrictNormal E).liftNormal k)
    (AlgEquiv.restrict_liftNormal _ _).symm]
  exact hi (γ.restrictNormal E)

end AlgebraicGeometry.GroupScheme
