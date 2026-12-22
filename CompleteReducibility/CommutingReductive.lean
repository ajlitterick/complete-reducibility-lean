import CompleteReducibility.CommutingProducts
import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.Luna

/-!
# Products of commuting connected reductive subgroups

Let `G = Spec A` be a connected affine algebraic group over an algebraically closed field `k`, and
let `X = Spec (A ⧸ K₁)`, `Y = Spec (A ⧸ K₂)` be connected closed subgroups whose groups of
`k`-points commute. Then `XY = X ⊔ Y` is a connected closed subgroup
(`isDomain_vanishingIdeal_sup`), and if `X` and `Y` are reductive, so is `XY`
(`isReductive_vanishingIdeal_sup_of_commute`).

Proof of reductivity (on `k`-points). Let `U = R_u(XY)`. Both `X` and `U` are normal in `XY`, so
`[X, U] ⊆ X ∩ U`; the identity component of `X ∩ U` is a connected unipotent subgroup normalised by
`X`, hence trivial since `X` is reductive, so `X ∩ U` is finite and the connected group `U`
centralises `X` (`commute_of_isReductive_of_isUnipotent`). Likewise `U` centralises `Y`. Writing
`u = xy` (`x ∈ X`, `y ∈ Y`) for `u ∈ U`, the element `x = u y⁻¹` is central in `X`, hence lies in a
maximal torus of `X` and is semisimple (`isSemisimplePoint_of_central`); likewise `y`. So `u = xy`
is semisimple and unipotent, hence `u = 1`.

Also: `conj_mem_killSubgroup_closureIdentityIdeal` (an element normalising `Γ` normalises
`(closure Γ)°`) and `closureIdentityIdeal_killSubgroup` (`(closure K)° = K` for prime `K`).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- An element normalising `Γ` normalises `(closure Γ)°`. -/
lemma conj_mem_killSubgroup_closureIdentityIdeal {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ s ∈ Γ, g * s * g⁻¹ ∈ Γ) {x : WithConv (A →ₐ[k] k)}
    (hx : x ∈ killSubgroup (k := k) (closureIdentityIdeal Γ)) :
    g * x * g⁻¹ ∈ killSubgroup (k := k) (closureIdentityIdeal Γ) := by
  have hconj : ∀ (y : WithConv (A →ₐ[k] k)) (a : A),
      y.ofConv (conjAlgEquiv g a) = (g * y * g⁻¹).ofConv a := fun y a =>
    AlgHom.congr_fun (comp_conjAlgEquiv y g) a
  have hle : closureIdentityIdeal Γ ≤ (closureIdentityIdeal Γ).comap (conjAlgEquiv g) := by
    refine closureIdentityIdeal_le Γ _ (fun a ha => ?_) (fun a ha => ?_)
    · rw [Ideal.mem_comap]
      refine vanishingIdeal_le_closureIdentityIdeal Γ ((mem_vanishingIdeal_iff k A Γ _).mpr
        fun s hs => ?_)
      erw [hconj]
      exact (mem_vanishingIdeal_iff k A Γ a).mp ha _ (hg s hs)
    · rw [Ideal.mem_comap] at ha
      have h := hconj 1 a
      rw [mul_one, mul_inv_cancel] at h
      rw [← h]
      exact killsIdeal_one _ _ ha
  rw [mem_killSubgroup_iff] at hx ⊢
  intro a ha
  rw [← hconj]
  exact hx _ (hle ha)

/-- `(closure K)° = K` for a prime Hopf ideal `K` (a connected closed subgroup). -/
lemma closureIdentityIdeal_killSubgroup (K : Ideal A) [K.IsHopfIdeal k] [K.IsPrime] :
    closureIdentityIdeal (killSubgroup (k := k) K) = K := by
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  have hv := vanishingIdeal_killSubgroup (k := k) K
  exact le_antisymm (closureIdentityIdeal_le _ K hv.le (killsIdeal_one K))
    (hv.symm.le.trans (vanishingIdeal_le_closureIdentityIdeal _))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `killSubgroup K` is Zariski closed. -/
lemma isZariskiClosedPoints_killSubgroup (K : Ideal A) [K.IsHopfIdeal k] :
    IsZariskiClosedPoints (killSubgroup (k := k) K) := fun x hx =>
  (mem_killSubgroup_iff _ x).mpr fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).mpr
    fun g hg => (mem_killSubgroup_iff _ g).mp hg a ha)

/-- A prime Hopf ideal gives a closed connected subgroup. -/
lemma isConnectedClosedPoints_killSubgroup (K : Ideal A) [K.IsHopfIdeal k] [K.IsPrime] :
    IsConnectedClosedPoints (killSubgroup (k := k) K) := by
  have : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  refine ⟨isZariskiClosedPoints_killSubgroup K, ?_⟩
  rw [vanishingIdeal_killSubgroup]
  infer_instance

/-! ### Unipotent points -/

/-- A point of a connected unipotent closed subgroup is unipotent. -/
lemma isUnipotentPoint_of_killsIdeal {R : Ideal A} [R.IsHopfIdeal k] [IsDomain (A ⧸ R)]
    (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k))) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A R x) : IsUnipotentPoint x := by
  obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq R hx
  exact isUnipotentPoint_kPointsPullHom _ (isUnipotent_iff_forall_isUnipotentPoint.mp hU x₀)

/-- A connected closed subgroup of a connected unipotent closed subgroup is unipotent. -/
lemma isUnipotent_of_le {R V : Ideal A} [R.IsHopfIdeal k] [V.IsHopfIdeal k] [IsDomain (A ⧸ R)]
    [IsDomain (A ⧸ V)] (hRV : R ≤ V) (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k))) :
    IsUnipotent k ((Spec ↧(A ⧸ V)).asOver (Spec ↧k)) := by
  rw [isUnipotent_iff_forall_isUnipotentPoint]
  intro z
  refine isUnipotentPoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) V)
    Ideal.Quotient.mk_surjective ?_
  exact isUnipotentPoint_of_killsIdeal hU fun a ha => killsIdeal_kPointsPullHom_mk V z a (hRV ha)

/-! ### Commuting with a normal unipotent subgroup -/

/-- **A connected reductive subgroup and a connected unipotent subgroup normalising each other
commute.** Let `X = Spec (A ⧸ K)` be connected reductive and `U = Spec (A ⧸ R)` connected unipotent,
with `X(k)` normalising `U(k)` and `U(k)` normalising `X(k)`. Then `[X, U] ⊆ X ∩ U`, the identity
component of `X ∩ U` is a connected unipotent subgroup normalised by `X`, hence trivial, so
`X ∩ U` is finite and `U` (connected) centralises `X`. -/
theorem commute_of_isReductive_of_isUnipotent (K R : Ideal A) [K.IsHopfIdeal k] [R.IsHopfIdeal k]
    [IsDomain (A ⧸ K)] [IsDomain (A ⧸ R)]
    (hX : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)))
    (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k)))
    (hXU : ∀ x ∈ killSubgroup (k := k) K, ∀ v ∈ killSubgroup (k := k) R,
      x * v * x⁻¹ ∈ killSubgroup (k := k) R)
    (hUX : ∀ v ∈ killSubgroup (k := k) R, ∀ x ∈ killSubgroup (k := k) K,
      v * x * v⁻¹ ∈ killSubgroup (k := k) K)
    {x v : WithConv (A →ₐ[k] k)} (hx : x ∈ killSubgroup (k := k) K)
    (hv : v ∈ killSubgroup (k := k) R) : Commute x v := by
  set X := killSubgroup (k := k) K
  set U := killSubgroup (k := k) R
  set F := X ⊓ U
  have hcomm : ∀ a ∈ X, ∀ b ∈ U, a * b * a⁻¹ * b⁻¹ ∈ F := by
    intro a ha b hb
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · have e : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
      rw [e]
      exact X.mul_mem ha (hUX b hb a⁻¹ (X.inv_mem ha))
    · exact U.mul_mem (hXU a ha b hb) (U.inv_mem hb)
  -- the identity component `V` of `F` is trivial
  set V := closureIdentityIdeal F
  have hFK : K ≤ vanishingIdeal k A F := fun a ha => (mem_vanishingIdeal_iff k A F a).mpr
    fun g hg => (mem_killSubgroup_iff _ g).mp hg.1 a ha
  have hFR : R ≤ vanishingIdeal k A F := fun a ha => (mem_vanishingIdeal_iff k A F a).mpr
    fun g hg => (mem_killSubgroup_iff _ g).mp hg.2 a ha
  have hKV : K ≤ V := hFK.trans (vanishingIdeal_le_closureIdentityIdeal F)
  have hRV : R ≤ V := hFR.trans (vanishingIdeal_le_closureIdentityIdeal F)
  have : IsDomain (A ⧸ V) := isDomain_closureIdentityIdeal F
  have hUV : IsUnipotent k ((Spec ↧(A ⧸ V)).asOver (Spec ↧k)) := isUnipotent_of_le hRV hU
  have hN : ∀ h y : WithConv (A →ₐ[k] k), KillsIdeal k A K h → KillsIdeal k A V y →
      KillsIdeal k A V (h * y * h⁻¹) := by
    intro h y hh hy
    have hh' : h ∈ X := (mem_killSubgroup_iff _ h).mpr hh
    have := conj_mem_killSubgroup_closureIdentityIdeal (Γ := F) (g := h)
      (fun s hs => Subgroup.mem_inf.mpr ⟨X.mul_mem (X.mul_mem hh' (Subgroup.mem_inf.mp hs).1)
        (X.inv_mem hh'), hXU h hh' s (Subgroup.mem_inf.mp hs).2⟩)
      ((mem_killSubgroup_iff _ y).mpr hy)
    exact (mem_killSubgroup_iff _ _).mp this
  have hle := unipotentRadicalIdealOf_le hKV hUV hN
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq K).mp hX] at hle
  have hbot : killSubgroup (k := k) V = ⊥ := by
    refine eq_bot_iff.mpr fun g hg => ?_
    rw [Subgroup.mem_bot]
    exact eq_one_of_killsIdeal_ker_counit fun a ha => (mem_killSubgroup_iff _ g).mp hg a (hle ha)
  -- so `F` is finite
  have hidx := relIndex_closureIdentity_ne_zero F
  rw [hbot, Subgroup.relIndex_bot_left] at hidx
  have : Finite (killSubgroup (k := k) (vanishingIdeal k A F)) := Nat.finite_of_card_ne_zero hidx
  have hFfin : (F : Set (WithConv (A →ₐ[k] k))).Finite :=
    (Set.toFinite (killSubgroup (k := k) (vanishingIdeal k A F) : Set _)).subset
      (le_killSubgroup_vanishingIdeal F)
  refine commute_of_mem_killSubgroup_closureIdentityIdeal (Γ := X) (Δ := U) hFfin hcomm hx ?_
  have hRprime : R.IsPrime := (Ideal.Quotient.isDomain_iff_prime R).mp inferInstance
  have hle' : closureIdentityIdeal U ≤ R :=
    closureIdentityIdeal_le U R (vanishingIdeal_killSubgroup (k := k) R).le (killsIdeal_one R)
  exact (mem_killSubgroup_iff _ _).mpr fun a ha => (mem_killSubgroup_iff _ _).mp hv a (hle' ha)

/-! ### Central elements of connected reductive groups are semisimple -/

/-- **Central elements of a connected reductive group are semisimple.** If `X = Spec (A ⧸ K)` is
connected reductive and `x ∈ X(k)` is central in `X(k)`, then `x` is semisimple: it lies in a maximal
torus of `X` (`maximalTorus_le_centerIdeal`). -/
theorem isSemisimplePoint_of_central (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    (hX : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k))) {x : WithConv (A →ₐ[k] k)}
    (hx : x ∈ killSubgroup (k := k) K) (hc : ∀ y ∈ killSubgroup (k := k) K, Commute x y) :
    IsSemisimplePoint x := by
  obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq K ((mem_killSubgroup_iff _ _).mp hx)
  refine isSemisimplePoint_kPointsPullHom _ ?_
  have hcen : KillsIdeal k (A ⧸ K) (centerIdeal k (A ⧸ K)) x₀ := by
    have := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal (A ⧸ K))).2 Ideal.isPrime_bot
    refine (killsIdeal_centralizerIdeal_kPoints_iff k (A ⧸ K) ⊥ x₀).2 fun y _ => ?_
    apply kPointsPullHom_mk_injective K
    have h1 := (hc (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K) y)
      ((mem_killSubgroup_iff _ _).mpr
      (killsIdeal_kPointsPullHom_mk K y))).eq
    rw [map_mul, map_mul, map_inv, h1]
    group
  obtain ⟨I_T, hT⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ K)
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨hTt, hTmax⟩ := (isMaxTorusIdeal_iff I_T).mp hT
  have hle := maximalTorus_le_centerIdeal hX I_T hTt hTmax
  exact isSemisimplePoint_of_killsIdeal_isTorus I_T hTt fun a ha => hcen a (hle ha)

/-! ### The product `XY` -/

variable [IsDomain A]

/-- The subgroup generated by two connected closed subgroups is closed and connected. -/
theorem isDomain_vanishingIdeal_sup (K₁ K₂ : Ideal A) [K₁.IsHopfIdeal k] [K₂.IsHopfIdeal k]
    [IsDomain (A ⧸ K₁)] [IsDomain (A ⧸ K₂)] :
    IsDomain (A ⧸ vanishingIdeal k A (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂)) ∧
      IsZariskiClosedPoints (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂) := by
  let J : Bool → Ideal A := fun b => cond b K₁ K₂
  have : ∀ b, (J b).IsHopfIdeal k := fun b => by
    cases b
    · exact (inferInstance : K₂.IsHopfIdeal k)
    · exact (inferInstance : K₁.IsHopfIdeal k)
  have : ∀ b, IsDomain (A ⧸ J b) := fun b => by
    cases b
    · exact (inferInstance : IsDomain (A ⧸ K₂))
    · exact (inferInstance : IsDomain (A ⧸ K₁))
  have h := isDomain_and_isZariskiClosedPoints_closure J
    ((killSubgroup (k := k) K₁ : Set (WithConv (A →ₐ[k] k))) ∪ killSubgroup (k := k) K₂)
    (fun g => by
      constructor
      · rintro (hg | hg)
        · exact ⟨true, (mem_killSubgroup_iff _ g).mp hg⟩
        · exact ⟨false, (mem_killSubgroup_iff _ g).mp hg⟩
      · rintro ⟨b, hb⟩
        cases b
        · exact Or.inr ((mem_killSubgroup_iff _ g).mpr hb)
        · exact Or.inl ((mem_killSubgroup_iff _ g).mpr hb))
  rwa [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq] at h

/-- **The product of two commuting connected reductive subgroups is reductive.** Let
`X = Spec (A ⧸ K₁)` and `Y = Spec (A ⧸ K₂)` be connected reductive closed subgroups of the connected
group `G = Spec A` whose `k`-points commute. Then `XY = Spec (A ⧸ I(X ⊔ Y))` is reductive. -/
theorem isReductive_vanishingIdeal_sup_of_commute (K₁ K₂ : Ideal A) [K₁.IsHopfIdeal k]
    [K₂.IsHopfIdeal k] [IsDomain (A ⧸ K₁)] [IsDomain (A ⧸ K₂)]
    (h₁ : IsReductive k ((Spec ↧(A ⧸ K₁)).asOver (Spec ↧k)))
    (h₂ : IsReductive k ((Spec ↧(A ⧸ K₂)).asOver (Spec ↧k)))
    (hc : ∀ x ∈ killSubgroup (k := k) K₁, ∀ y ∈ killSubgroup (k := k) K₂, Commute x y) :
    IsReductive k ((Spec ↧(A ⧸ vanishingIdeal k A
      (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂))).asOver (Spec ↧k)) := by
  set X := killSubgroup (k := k) K₁
  set Y := killSubgroup (k := k) K₂
  set K₃ := vanishingIdeal k A (X ⊔ Y)
  obtain ⟨hdom, hcl⟩ := isDomain_vanishingIdeal_sup (k := k) K₁ K₂
  set R := unipotentRadicalIdealOf (k := k) K₃
  have hRdom : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf K₃
  have hU := isUnipotent_unipotentRadicalIdealOf (k := k) K₃
  have hK₃R : K₃ ≤ R := le_unipotentRadicalIdealOf K₃
  have hmemΓ : ∀ g, KillsIdeal k A R g → g ∈ X ⊔ Y := fun g hg =>
    hcl g fun a ha => hg a (hK₃R ha)
  have hkillΓ : ∀ g ∈ X ⊔ Y, KillsIdeal k A K₃ g := fun g hg a ha =>
    (mem_vanishingIdeal_iff k A _ a).mp ha g hg
  have hnormR : ∀ h ∈ X ⊔ Y, ∀ v ∈ killSubgroup (k := k) R, h * v * h⁻¹ ∈ killSubgroup (k := k) R :=
    fun h hh v hv => (mem_killSubgroup_iff _ _).mpr (killsIdeal_unipotentRadicalIdealOf_conj K₃
      (hkillΓ h hh) ((mem_killSubgroup_iff _ _).mp hv))
  have hUΓ : ∀ v ∈ killSubgroup (k := k) R, v ∈ X ⊔ Y := fun v hv =>
    hmemΓ v ((mem_killSubgroup_iff _ _).mp hv)
  have hcY : ∀ y ∈ Y, ∀ x ∈ X, Commute y x := fun y hy x hx => (hc x hx y hy).symm
  have hXv : ∀ x ∈ X, ∀ v ∈ killSubgroup (k := k) R, Commute x v := fun x hx v hv =>
    commute_of_isReductive_of_isUnipotent K₁ R h₁ hU
      (fun x hx v hv => hnormR x (Subgroup.mem_sup_left hx) v hv)
      (fun v hv x hx => conj_mem_of_mem_sup_of_commute hcY (by rw [sup_comm]; exact hUΓ v hv) hx)
      hx hv
  have hYv : ∀ y ∈ Y, ∀ v ∈ killSubgroup (k := k) R, Commute y v := fun y hy v hv =>
    commute_of_isReductive_of_isUnipotent K₂ R h₂ hU
      (fun y hy v hv => hnormR y (Subgroup.mem_sup_right hy) v hv)
      (fun v hv y hy => conj_mem_of_mem_sup_of_commute hc (hUΓ v hv) hy)
      hy hv
  -- every point of `R_u(XY)` is trivial
  have hone : ∀ v : WithConv (A →ₐ[k] k), KillsIdeal k A R v → v = 1 := by
    intro v hv
    have hvR : v ∈ killSubgroup (k := k) R := (mem_killSubgroup_iff _ _).mpr hv
    let f := MonoidHom.noncommCoprod X.subtype Y.subtype (fun a b => hc a a.2 b b.2)
    have hrange : f.range = X ⊔ Y := (MonoidHom.noncommCoprod_range _ _ _).trans (by
      rw [X.range_subtype, Y.range_subtype])
    obtain ⟨⟨a, b⟩, hab⟩ := (hrange ▸ hUΓ v hvR : v ∈ f.range)
    have hab' : (a : WithConv (A →ₐ[k] k)) * b = v := hab
    have ha : ∀ x ∈ X, Commute (a : WithConv (A →ₐ[k] k)) x := by
      intro x hx
      have e : (a : WithConv (A →ₐ[k] k)) = v * (b : WithConv (A →ₐ[k] k))⁻¹ := by
        rw [← hab']; group
      rw [e]
      exact ((hXv x hx v hvR).symm).mul_left ((hc x hx b b.2).symm.inv_left)
    have hb : ∀ y ∈ Y, Commute (b : WithConv (A →ₐ[k] k)) y := by
      intro y hy
      have e : (b : WithConv (A →ₐ[k] k)) = (a : WithConv (A →ₐ[k] k))⁻¹ * v := by
        rw [← hab']; group
      rw [e]
      exact ((hc a a.2 y hy).inv_left).mul_left (hYv y hy v hvR).symm
    have hsa := isSemisimplePoint_of_central K₁ h₁ a.2 ha
    have hsb := isSemisimplePoint_of_central K₂ h₂ b.2 hb
    have hs : IsSemisimplePoint v := hab' ▸ isSemisimplePoint_mul_of_commute hsa hsb (hc a a.2 b b.2)
    exact eq_one_of_isSemisimplePoint_of_isUnipotentPoint hs (isUnipotentPoint_of_killsIdeal hU hv)
  have : _root_.IsReduced (A ⧸ K₃) := inferInstance
  refine (isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K₃).mpr ?_
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one R a ha
  · intro a ha
    have hv := vanishingIdeal_killSubgroup (k := k) R
    have key : a ∈ vanishingIdeal k A (killSubgroup (k := k) R) :=
      (mem_vanishingIdeal_iff k A _ a).mpr fun g hg => by
        rw [hone g ((mem_killSubgroup_iff _ _).mp hg)]
        exact ha
    rw [hv] at key
    exact key

end GroupScheme
end AlgebraicGeometry
