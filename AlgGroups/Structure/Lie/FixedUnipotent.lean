import AlgGroups.Structure.Lie.Fixed
import AlgGroups.Structure.Roots
import AlgGroups.Structure.UnipotentRadicalParabolic
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.Radical
import AlgGroups.Foundations.IdentityComponent

/-!
# Lie-algebra bookkeeping for fixed points on unipotent radicals

Lie-algebra results on fixed points of a subgroup `J ≤ L_λ` on `Q_λ`.

* `finrank_lieFixed_eq_add_add`: for `J ≤ L_λ(k)`,
  `dim (Lie G)^J = dim (Lie Q_{-λ})^J + dim (Lie L_λ)^J + dim (Lie Q_λ)^J`.
* `lieCentralizerPos` and its separable-case identities: if `J`
  is separable, the positive part `Lie(C_G(J)_red) ∩ Lie Q_λ` equals `(Lie Q_λ)^J`, and similarly
  for weight `0` and negative weights.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry

namespace GroupScheme

section FixedUnipotent

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- If `V = X ⊔ Y ⊔ Z` with `X ⊓ Y = ⊥` and `(X ⊔ Y) ⊓ Z = ⊥`, then the dimensions add. -/
private lemma finrank_eq_add_add_of_iSupIndep {M : Type u} [AddCommGroup M] [Module k M]
    [Module.Finite k M] {V X Y Z : Submodule k M} (hV : X ⊔ Y ⊔ Z = V)
    (hXY : X ⊓ Y = ⊥) (hXYZ : (X ⊔ Y) ⊓ Z = ⊥) :
    Module.finrank k V = Module.finrank k X + Module.finrank k Y + Module.finrank k Z := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊔ Y) Z
  rw [hXY, finrank_bot] at h1
  rw [hXYZ, finrank_bot, hV] at h2
  omega

/-- The three summands `Lie Q_{-λ}`, `Lie L_λ`, `Lie Q_λ`, intersected with any submodule `V`,
are independent. -/
lemma lieFixed_decomp_inf_indep [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (V : Submodule k (PointDerivation k A)) :
    (V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg)) ⊓
        (V ⊓ pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) = ⊥ ∧
      ((V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg)) ⊔
        (V ⊓ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))) ⊓
        (V ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)) = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro D ⟨⟨-, h₁⟩, ⟨-, h₂⟩⟩
    have := lie_decomp_eq_zero h₁ (Submodule.neg_mem _ h₂)
      (Submodule.zero_mem (pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)))
      (by rw [add_neg_cancel, add_zero])
    exact (Submodule.mem_bot k).mpr this.1
  · rw [eq_bot_iff]
    rintro D ⟨hD, ⟨-, h₃⟩⟩
    obtain ⟨x, ⟨-, hx⟩, y, ⟨-, hy⟩, rfl⟩ := Submodule.mem_sup.mp hD
    have := lie_decomp_eq_zero hx hy (Submodule.neg_mem _ h₃) (by rw [add_neg_cancel])
    rw [this.1, this.2.1, add_zero]
    exact Submodule.zero_mem _

/-- **Dimension of `Lie(G)^J`.** For `J ≤ L_λ(k)` and finite-dimensional `Lie G`,
`dim (Lie G)^J = dim (Lie Q_{-λ})^J + dim (Lie L_λ)^J + dim (Lie Q_λ)^J`. -/
theorem finrank_lieFixed_eq_add_add [Algebra.FiniteType k A]
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    Module.finrank k (lieFixed J) =
      Module.finrank k
          (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) :
            Submodule k (PointDerivation k A)) +
        Module.finrank k
          (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) :
            Submodule k (PointDerivation k A)) +
        Module.finrank k
          (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
            Submodule k (PointDerivation k A)) := by
  obtain ⟨hXY, hXYZ⟩ := lieFixed_decomp_inf_indep c (lieFixed J)
  refine finrank_eq_add_add_of_iSupIndep (le_antisymm ?_ ?_) hXY hXYZ
  · exact sup_le (sup_le inf_le_left inf_le_left) inf_le_left
  · intro D hD
    obtain ⟨D₁, ⟨h₁, f₁⟩, D₂, ⟨h₂, f₂⟩, D₃, ⟨h₃, f₃⟩, rfl⟩ := exists_lie_decomp_lieFixed hJ hD
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨f₁, h₁⟩))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨f₂, h₂⟩)))
      (Submodule.mem_sup_right ⟨f₃, h₃⟩)

/-- `Lie(C_G(J)_red)`, the Lie algebra of the reduced centraliser of `J`, inside `Lie G`. -/
def lieCentralizerRed (J : Subgroup (WithConv (A →ₐ[k] k))) :
    Submodule k (PointDerivation k A) :=
  pointDerivationKill (k := k) (centralizerPtsIdeal J).radical

/-- The positive part `Lie(C_G(J)_red)_{>0} = Lie(C_G(J)_red) ∩ Lie Q_λ`. -/
noncomputable def lieCentralizerPos (J : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Submodule k (PointDerivation k A) :=
  lieCentralizerRed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)

/-- The zero-weight part `Lie(C_G(J)_red) ∩ Lie L_λ`. -/
noncomputable def lieCentralizerZero (J : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Submodule k (PointDerivation k A) :=
  lieCentralizerRed J ⊓ pointDerivationKill (k := k) (dynamicLeviIdeal k A c)

/-- The negative part `Lie(C_G(J)_red)_{<0} = Lie(C_G(J)_red) ∩ Lie Q_{-λ}`. -/
noncomputable def lieCentralizerNeg (J : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Submodule k (PointDerivation k A) :=
  lieCentralizerRed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg)

/-- In general `Lie(C_G(J)_red)_{>0} ≤ (Lie Q_λ)^J`. -/
theorem lieCentralizerPos_le (J : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    lieCentralizerPos J c ≤ lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :=
  inf_le_inf_right _ (pointDerivationKill_radical_centralizerPtsIdeal_le J)

/-- **Separable case (Lie side).** If `J` is separable,
`Lie(C_G(J)_red)_{>0} = (Lie Q_λ)^J`. -/
theorem lieCentralizerPos_eq_of_isSeparablePts {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsSeparablePts J) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    lieCentralizerPos J c = lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := by
  rw [lieCentralizerPos, lieCentralizerRed, show pointDerivationKill (k := k)
    (centralizerPtsIdeal J).radical = lieFixed J from hJ]

/-- Separable case, weight `0`: `Lie(C_G(J)_red) ∩ Lie L_λ = (Lie L_λ)^J`. -/
theorem lieCentralizerZero_eq_of_isSeparablePts {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsSeparablePts J) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    lieCentralizerZero J c = lieFixed J ⊓ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
  rw [lieCentralizerZero, lieCentralizerRed, show pointDerivationKill (k := k)
    (centralizerPtsIdeal J).radical = lieFixed J from hJ]

/-- Separable case, negative weights: `Lie(C_G(J)_red)_{<0} = (Lie Q_{-λ})^J`. -/
theorem lieCentralizerNeg_eq_of_isSeparablePts {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsSeparablePts J) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    lieCentralizerNeg J c =
      lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) := by
  rw [lieCentralizerNeg, lieCentralizerRed, show pointDerivationKill (k := k)
    (centralizerPtsIdeal J).radical = lieFixed J from hJ]

/-- **Separable case (dimensions).** If `J` is separable,
`dim Lie(C_G(J)_red)_{>0} = dim (Lie Q_λ)^J`. -/
theorem finrank_lieCentralizerPos_of_isSeparablePts {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsSeparablePts J) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Module.finrank k (lieCentralizerPos J c) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A)) := by
  rw [lieCentralizerPos_eq_of_isSeparablePts hJ c]

/-! ### Group side: `dim Q_λ^J = dim Lie(C_G(J)_red)_{>0}` -/

/-- `Lie` of `Spec ((A ⧸ I) ⧸ U·(A ⧸ I))` inside `Lie G`: the point derivations of `A ⧸ I` killing
the image of `U` correspond to those of `A` killing both `I` and `U`. -/
lemma finrank_pointDerivationKill_map_mk (I U : Ideal A) [I.IsHopfIdeal k] :
    Module.finrank k (pointDerivationKill (k := k) (U.map (Ideal.Quotient.mk I))) =
      Module.finrank k (pointDerivationKill (k := k) I ⊓ pointDerivationKill (k := k) U :
        Submodule k (PointDerivation k A)) := by
  let e := pointDerivationQuotEquiv (k := k) I
  let φ : PointDerivation k (A ⧸ I) →ₗ[k] PointDerivation k A :=
    (pointDerivationKill (k := k) I).subtype ∘ₗ e.toLinearMap
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  have happ : ∀ D x, φ D x = D (Ideal.Quotient.mk I x) := fun _ _ => rfl
  rw [(Submodule.equivMapOfInjective φ hφ _).finrank_eq]
  suffices hmap : Submodule.map φ (pointDerivationKill (k := k) (U.map (Ideal.Quotient.mk I))) =
      pointDerivationKill (k := k) I ⊓ pointDerivationKill (k := k) U by rw [hmap]
  ext D
  constructor
  · rintro ⟨D', hD', rfl⟩
    refine ⟨(e D').2, fun x hx => ?_⟩
    rw [happ]
    exact hD' _ (Ideal.mem_map_of_mem _ hx)
  · rintro ⟨hI, hU⟩
    have hφD : φ (e.symm ⟨D, hI⟩) = D := by
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
    refine ⟨e.symm ⟨D, hI⟩, fun x' hx' => ?_, hφD⟩
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx'
    rw [← happ, hφD]
    exact hU x hx

section AlgClosed

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- For `J ≤ L_λ(k)`, the cocharacter `λ` factors through `C_G(J)_red`, i.e. `λ ∈ Y(C)`. -/
theorem cocharFactorsThrough_radical_centralizerPtsIdeal
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    CocharFactorsThrough (centralizerPtsIdeal J).radical c := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro lam a ha
  rw [radical_centralizerPtsIdeal_eq_vanishingIdeal] at ha
  refine ha _ ?_
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  exact ((killsIdeal_dynamicLeviIdeal_iff_commute c g).mp
    ((killsIdeal_levi_iff (c := c) (T := k) g).mpr (hJ hg)) lam).symm

/-- For a closed subgroup `H = Spec (A ⧸ I)` with `A ⧸ I` reduced and a cocharacter `λ` of `G`
factoring through `H`: `dim (H ∩ U_G(λ)) = dim (Lie H ∩ Lie U_G(λ))`. -/
theorem algDim_sup_dynamicUnipotentIdeal_eq_finrank (I : Ideal A) [I.IsHopfIdeal k]
    [hred : _root_.IsReduced (A ⧸ I)] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) :
    algDim (A ⧸ (I ⊔ dynamicUnipotentIdeal k A c)) =
      Module.finrank k (pointDerivationKill (k := k) I ⊓
        pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
          Submodule k (PointDerivation k A)) := by
  have hft : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  let c' : Cocharacter k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) := cocharRestrict I c hc
  let U' : Ideal (A ⧸ I) := dynamicUnipotentIdeal k (A ⧸ I) c'
  have hft' : Algebra.FiniteType k ((A ⧸ I) ⧸ U') :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k U') Ideal.Quotient.mk_surjective
  have hred' : _root_.IsReduced ((A ⧸ I) ⧸ U') := isReduced_dynamicUnipotent c'
  have hU : (dynamicUnipotentIdeal k A c).map (Ideal.Quotient.mk I) = U' :=
    map_mk_dynamicUnipotentIdeal I c hc
  have hdim := algDim_eq_finrank_pointDerivation (k := k) (A := (A ⧸ I) ⧸ U')
  have h2 : algDim ((A ⧸ I) ⧸ U') = algDim (A ⧸ (I ⊔ dynamicUnipotentIdeal k A c)) := by
    rw [← hU]
    exact algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I (dynamicUnipotentIdeal k A c))
  rw [← h2, ← hdim, (pointDerivationQuotEquiv (k := k) U').finrank_eq, ← hU,
    finrank_pointDerivationKill_map_mk]

/-- **Fixed points on `Q_λ`.** For `J ≤ L_λ(k)`, the scheme-theoretic fixed points
`Q_λ^J = Q_λ ∩ C_G(J)` satisfy `dim Q_λ^J = dim Lie(C_G(J)_red)_{>0}`. -/
theorem algDim_fixedUnipotent_eq_finrank_lieCentralizerPos
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) :
    algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieCentralizerPos J c) := by
  have hc := cocharFactorsThrough_radical_centralizerPtsIdeal hJ
  have hrad : (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J).radical =
      ((centralizerPtsIdeal J).radical ⊔ dynamicUnipotentIdeal k A c).radical := by
    rw [Ideal.radical_sup, Ideal.radical_sup ((centralizerPtsIdeal J).radical), Ideal.radical_idem,
      sup_comm]
  have h1 : algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      algDim (A ⧸ ((centralizerPtsIdeal J).radical ⊔ dynamicUnipotentIdeal k A c)) := by
    rw [← algDim_quotient_radical (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J), hrad,
      algDim_quotient_radical]
  have _ : _root_.IsReduced (A ⧸ (centralizerPtsIdeal J).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  rw [h1, algDim_sup_dynamicUnipotentIdeal_eq_finrank _ c hc]
  rfl

/-- **Fixed points on `Q_λ`, separable case.** For `J ≤ L_λ(k)` separable,
`dim Q_λ^J = dim (Lie Q_λ)^J`. -/
theorem algDim_fixedUnipotent_eq_finrank_lieFixed_of_isSeparablePts
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : J ≤ leviSubgroup k k c) (hsep : IsSeparablePts J) :
    algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A)) := by
  rw [algDim_fixedUnipotent_eq_finrank_lieCentralizerPos hJ,
    finrank_lieCentralizerPos_of_isSeparablePts hsep]


/-- If `J ≤ L_c(k)` and `(Lie Q_c)^J ≤ Lie(C_G(J)_red)`, then the fixed-point scheme
`Q_c^J` has dimension `dim (Lie Q_c)^J`. -/
theorem algDim_fixedUnipotent_eq_finrank_lieFixed_of_lieFixed_le_lieCentralizerRed {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (h : lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) ≤
      lieCentralizerRed J) :
    algDim (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J)) =
      Module.finrank k (lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :
        Submodule k (PointDerivation k A)) := by
  have hpos : lieCentralizerPos J c =
      lieFixed J ⊓ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) :=
    le_antisymm (lieCentralizerPos_le J c) (le_inf h inf_le_right)
  rw [algDim_fixedUnipotent_eq_finrank_lieCentralizerPos hJ, hpos]

/-- `J` lies in its Zariski closure `killSubgroup (vanishingIdeal J)`. -/
lemma le_killSubgroup_vanishingIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) :
    J ≤ killSubgroup (k := k) (vanishingIdeal k A J) := fun g hg =>
  (mem_killSubgroup_iff (k := k) _ g).mpr fun _ ha => ha g hg

/-- A closed condition holding on `J` holds on its Zariski closure. -/
lemma killsIdeal_of_mem_killSubgroup_vanishingIdeal {J : Subgroup (WithConv (A →ₐ[k] k))}
    {I : Ideal A} (hJ : ∀ g ∈ J, KillsIdeal k A I g) {h : WithConv (A →ₐ[k] k)}
    (hh : h ∈ killSubgroup (k := k) (vanishingIdeal k A J)) : KillsIdeal k A I h := fun a ha =>
  (mem_killSubgroup_iff (k := k) _ h).mp hh a fun g hg => hJ g hg a ha

/-- `J` and its Zariski closure have the same centraliser in `G(k)`. -/
lemma centralizer_killSubgroup_vanishingIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) :
    Subgroup.centralizer ((killSubgroup (k := k) (vanishingIdeal k A J) :
        Subgroup (WithConv (A →ₐ[k] k))) : Set (WithConv (A →ₐ[k] k))) =
      Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k))) := by
  apply le_antisymm
  · exact Subgroup.centralizer_le (le_killSubgroup_vanishingIdeal J)
  · intro g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    intro h hh
    have hJ : ∀ j ∈ J, KillsIdeal k A (centralizerSetIdeal k A {g}) j := fun j hj =>
      (killsIdeal_centralizerSetIdeal_kPoints_iff k A {g} j).mpr
        (Subgroup.mem_centralizer_iff.mpr fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]; exact (hg j hj).symm)
    have := (killsIdeal_centralizerSetIdeal_kPoints_iff k A {g} h).mp
      (killsIdeal_of_mem_killSubgroup_vanishingIdeal hJ hh)
    exact (Subgroup.mem_centralizer_iff.mp this g rfl).symm

/-- For any subgroup `Γ ≤ G(k)`, the Zariski closure of `Γ` and its identity component have the
same Lie algebra. -/
theorem pointDerivationKill_closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    pointDerivationKill (k := k) (closureIdentityIdeal Γ) =
      pointDerivationKill (k := k) (vanishingIdeal k A Γ) := by
  let V := vanishingIdeal k A Γ
  let C0 := closureIdentityIdeal Γ
  let p0 : Ideal (A ⧸ V) := identityComponentIdeal k (A ⧸ V)
  have hVC : V ≤ C0 := vanishingIdeal_le_closureIdentityIdeal Γ
  have hle : pointDerivationKill (k := k) C0 ≤ pointDerivationKill (k := k) V :=
    fun D hD a ha => hD a (hVC ha)
  have : Algebra.FiniteType k (A ⧸ V) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k V) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k (A ⧸ C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C0) Ideal.Quotient.mk_surjective
  have : _root_.IsReduced (A ⧸ C0) := by
    have : C0.IsPrime := Ideal.comap_isPrime _ _
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.IsPrime.isRadical inferInstance)
  have hC0 : ∀ a : A, a ∈ C0 ↔ Ideal.Quotient.mk V a ∈ p0 := fun _ => Iff.rfl
  let eC0 : (A ⧸ C0) ≃ₐ[k] ((A ⧸ V) ⧸ p0) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ C0 ((Ideal.Quotient.mkₐ k p0).comp (Ideal.Quotient.mkₐ k V))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ((hC0 a).mp ha)))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        rw [hC0, map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact hxy,
       fun z => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk C0 a, rfl⟩⟩
  have hdim_eq : algDim (A ⧸ C0) = algDim (A ⧸ V) := by
    rw [algDim_eq_of_ringEquiv eC0.toRingEquiv, algDim_quotient_identityComponentIdeal]
  have hfr0 := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ C0)
  have hfrV := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ V)
  let eq0 := pointDerivationQuotEquiv (k := k) C0
  let eqV := pointDerivationQuotEquiv (k := k) V
  have : Module.Finite k (pointDerivationKill (k := k) V) := Module.Finite.equiv eqV
  have hfr_eq : Module.finrank k (pointDerivationKill (k := k) C0) =
      Module.finrank k (pointDerivationKill (k := k) V) := by
    rw [← LinearEquiv.finrank_eq eq0, ← LinearEquiv.finrank_eq eqV, hfr0, hfrV, hdim_eq]
  exact Submodule.eq_of_le_of_finrank_eq hle hfr_eq

/-- **`Lie(C_G(J)_red) = Lie(C_G(J)°)`**: the reduced centraliser of `J` and its identity
component have the same Lie algebra inside `Lie G`. -/
theorem lieCentralizerRed_eq_lieCentralizerIdentity (J : Subgroup (WithConv (A →ₐ[k] k))) :
    lieCentralizerRed J =
      pointDerivationKill (k := k) (centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) := by
  rw [lieCentralizerRed, radical_centralizerPtsIdeal_eq_vanishingIdeal,
    centralizerIdentityIdeal_eq_closureIdentityIdeal, pointDerivationKill_closureIdentityIdeal]

end AlgClosed

end FixedUnipotent

end GroupScheme

end AlgebraicGeometry
