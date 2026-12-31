import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.Lie.Separability.IdentityComponent
import AlgGroups.Structure.Subgroups.NormaliserComponent
import ReductiveReps.Clifford
import ReductiveReps.Weights.Rational

/-!
# The normaliser action on the Lie algebra of a subgroup

The representation is defined on Lie K as a submodule of Lie G.
Semisimplicity for the acting subgroup is compared with the complement
condition of AlgGroups.Structure.Lie.Separability.Basic.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "L" I:max => pointDerivationKill (k := k) I

/-- When the representation on Lie K realises the Ad action through p,
semisimplicity for p(H) is the complement condition inside Lie G. -/
theorem semisimpleAd_iff_image {D Q : Type u} [Group D] [Group Q] (K : Ideal A)
    (i : D →* Pt A) (p : D →* Q) (H : Subgroup D) (ρ : Representation k Q (L K))
    (he : ∀ g (x : L K), (ρ (p g) x).val = Ad (i g) x.val) :
    IsSemisimpleAd K (H.map i) ↔
      (ρ.restrict (H.map p)).IsSemisimpleRepresentation := by
  let Y := L K
  let σ : Representation k (H.map p) Y := ρ.comp (H.map p).subtype
  let a := Y.subtype
  let F (S : Subrepresentation σ) := S.toSubmodule.map a
  have hi : Function.Injective F :=
    (Submodule.map_injective_of_injective Y.injective_subtype).comp
      Subrepresentation.toSubmodule_injective
  have hc (S T : Subrepresentation σ) :
      IsCompl S T ↔ Disjoint (F S) (F T) ∧ F S ⊔ F T = Y := by
    rw [isCompl_iff,disjoint_iff,codisjoint_iff,disjoint_iff,← hi.eq_iff,← hi.eq_iff]
    change (S.toSubmodule ⊓ T.toSubmodule).map a = (⊥ : Submodule k Y).map a ∧
      (S.toSubmodule ⊔ T.toSubmodule).map a = (⊤ : Submodule k Y).map a ↔ _
    rw [Submodule.map_bot,Submodule.map_subtype_top,Submodule.map_inf _ Y.injective_subtype,
      Submodule.map_sup]
  have hs (S : Subrepresentation σ) : AdStable (H.map i) (F S) := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,S.apply_mem_toSubmodule ⟨p g,g,hg,rfl⟩ hx,he g x⟩
  have hl (W : Submodule k (PointDerivation k A)) (hw : W ≤ Y) (h : AdStable (H.map i) W) :
      ∃ S, F S = W := by
    have hh (g : H.map p) (x : Y) (hx : x ∈ W.comap a) : σ g x ∈ W.comap a := by
      obtain ⟨g,⟨z,hz,rfl⟩⟩ := g
      change (ρ (p z) x).val ∈ W
      rw [he]
      exact h _ ⟨z,hz,rfl⟩ _ hx
    exact ⟨⟨W.comap a,fun g _ hx => hh g _ hx⟩,
      Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hw)⟩
  constructor
  · intro h
    refine ⟨fun S => ?_⟩
    have hS : F S ≤ Y := by rintro _ ⟨x,_,rfl⟩; exact x.2
    obtain ⟨U,hd,hsum,hu⟩ := h _ hS (hs S)
    obtain ⟨T,rfl⟩ := hl U (le_sup_right.trans hsum.le) hu
    exact ⟨T,(hc S T).mpr ⟨hd,hsum⟩⟩
  · intro h W hw hW
    obtain ⟨S,rfl⟩ := hl W hw hW
    obtain ⟨T,hT⟩ := h.exists_isCompl S
    exact ⟨F T,((hc S T).mp hT).1,((hc S T).mp hT).2,hs T⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] (K : Ideal A) [K.IsHopfIdeal k]
  [_root_.IsReduced (A ⧸ K)]
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ

/-- The normaliser of K° acts rationally on Lie K. The centraliser
of K° acts trivially. -/
theorem normaliser_lie_action :
    ∃ ρ : Representation k (Pt Nₐ) (L K), IsRational ρ ∧
      (∀ g (x : L K), (ρ g x).val = Ad (inc Rₙ g) x.val) ∧
      ∀ g : Pt Nₐ, inc Rₙ g ∈ centraliserPoints k I₀ → ρ g = 1 := by
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hs : AdStable (normaliserPoints k I₀) (L K) := by
    rw [← lie_component K]
    exact stable_of_normalises I₀ _ le_rfl
  let τ : Representation k (Pt Nₐ) (PointDerivation k A) := (AdRep k A).comp (inc Rₙ)
  have ht : IsRational τ := by
    intro f v
    obtain ⟨a,ha⟩ := isRationalRep_Ad (k := k) (A := A) f v
    exact ⟨Ideal.Quotient.mk Rₙ a,fun g => ha _⟩
  have hτ (g : Pt Nₐ) : L K ≤ (L K).comap (τ g) :=
    fun x hx => hs _ ((reduced_normaliser I₀).2.le ((inc_range Rₙ).le ⟨g,rfl⟩)) x hx
  refine ⟨τ.subrepresentation (L K) hτ,ht.sub _ _,fun _ _ => rfl,?_⟩
  have hfix : L K ≤ lieFixed (centraliserPoints k I₀) := by
    rw [← lie_component K,← pointDerivationKill_centraliserPtsIdeal]
    apply pointDerivationKill_anti
    apply le_of_forall_killsIdeal (k := k)
    intro x hx
    rw [show KillsIdeal k A (centraliserPtsIdeal (centraliserPoints k I₀)) x ↔
        x ∈ centralizer (centraliserPoints k I₀ : Set _) from forall_ofConv_centraliserPtsIdeal_iff _ _,
      mem_centralizer_iff]
    exact fun g hg => ((central_iff I₀ g).mp hg x ((mem_killSubgroup_iff _ _).mpr hx)).eq
  intro g hg
  apply LinearMap.ext
  intro x
  exact Subtype.ext (hfix x.2 _ hg)

end AlgebraicGeometry.GroupScheme
