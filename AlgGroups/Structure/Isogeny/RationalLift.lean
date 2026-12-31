import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Isogeny.CommutingDescent
import AlgGroups.Structure.Rationality.DefinedMap

/-! # Descent of cocharacter lifts

An F-cocharacter in the quotient has a geometric lift after multiplication.
If the lift lands in a Galois-stable subgroup meeting the kernel in a finite
group, it is fixed by Galois. For purely inseparable descent we use the
scheme kernel of the *full* quotient, which is reduced.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A B : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable {f : (k ⊗[F] B) →ₐc[k] (k ⊗[F] A)} {c : Cocharacter k (Spec[k] ((k ⊗[F] A)))}

noncomputable def twist (γ : k ≃ₐ[F] k) : Pt (Geo A) →* Pt (Geo A) :=
  ((extPts F k A k).symm.toMonoidHom.comp (convPost F A γ.toAlgHom)).comp
    (extPts F k A k).toMonoidHom

theorem twist_apply (γ : k ≃ₐ[F] k) (x : Pt (Geo A)) (a : A) :
    (twist γ x).ofConv (1 ⊗ₜ[F] a) = γ (x.ofConv (1 ⊗ₜ[F] a)) := by
  change (transportPoint γ.toAlgHom x).ofConv _ = _
  rw [← extPts_apply, extPts_transportPoint, convPost_ofConv_apply, extPts_apply]
  rfl

theorem twist_laurent (γ : k ≃ₐ[F] k) (t : kˣ) (x : GmHopf k) :
    γ (laurentEvalT k t x) =
      laurentEvalT k (Units.map γ.toAlgHom.toMonoidHom t) (laurentMap F γ.toAlgHom x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n x =>
    rw [laurentMap, AddMonoidAlgebra.mapAlgHom_single, laurentEvalT_single,
      laurentEvalT_single, smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀]
    rfl

private theorem twist_rational (γ : k ≃ₐ[F] k) (t : kˣ) (hc : RationalCochar F c) :
    twist γ (cocharEval c t) = cocharEval c (Units.map γ.toAlgHom.toMonoidHom t) := by
  obtain ⟨a, rfl⟩ := hc
  apply (extPts F k A k).injective
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro y
  have he : γ.toAlgHom.comp (Algebra.ofId F k) = Algebra.ofId F k :=
    AlgHom.ext fun z => γ.commutes z
  rw [extPts_apply, extPts_apply, twist_apply, cocharEval_apply, cocharEval_apply,
    cocharAlg_cocharExt_one_tmul, twist_laurent, ← AlgHom.comp_apply, ← laurentMap_comp, he]

variable [IsAlgClosed k]

private theorem twist_unique (hf : DefinedMap F f) (hl : (pull f).ker ≤ leviSubgroup k k c)
    (S : Subgroup (Pt (Geo A))) (hs : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ S, twist γ x ∈ S)
    (hfin : Finite (S ⊓ (pull f).ker : Subgroup (Pt (Geo A))))
    (hc : ∀ t, cocharEval c t ∈ S) (hr : RationalCochar (k := k) (A₀ := B) F (cocharPush f c))
    (γ : k ≃ₐ[F] k) (t : kˣ) :
    twist γ (cocharEval c t) = cocharEval c (Units.map γ.toAlgHom.toMonoidHom t) := by
  let Z := S ⊓ (pull f).ker
  obtain ⟨s, rfl⟩ := CentreQuotient.units_pow_surj (Nat.card Z) Nat.card_pos t
  let v := twist γ (cocharEval c s)
  let w := cocharEval c (Units.map γ.toAlgHom.toMonoidHom s)
  have hk : v * w⁻¹ ∈ (pull f).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    have he : pull f v = twist γ (pull f (cocharEval c s)) :=
      hf.transport γ.toAlgHom _
    rw [he, ← push_eval, twist_rational γ s hr, push_eval]
  have hz : v * w⁻¹ ∈ Z := ⟨S.mul_mem (hs γ _ (hc s)) (S.inv_mem (hc _)), hk⟩
  have comm : Commute w (v * w⁻¹) :=
    (mem_leviSubgroup_iff_commute c _).mp (hl hk) _
  have hz' : (v * w⁻¹) ^ Nat.card Z = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (G := Z) (x := ⟨_,hz⟩))
  rw [CentreQuotient.cocharEval_pow, map_pow, map_pow, CentreQuotient.cocharEval_pow]
  have he := comm.symm.mul_pow (Nat.card Z)
  rwa [inv_mul_cancel_right, hz', one_mul] at he

private theorem fixed_coeff
    (h : ∀ (γ : k ≃ₐ[F] k) (t : kˣ), twist γ (cocharEval c t) =
      cocharEval c (Units.map γ.toAlgHom.toMonoidHom t)) (a : A) (n : ℤ) (γ : k ≃ₐ[F] k) :
    γ ((cocharAlg k c (1 ⊗ₜ[F] a)).coeff n) = (cocharAlg k c (1 ⊗ₜ[F] a)).coeff n := by
  let x := cocharAlg k c (1 ⊗ₜ[F] a)
  have he : laurentMap F γ.toAlgHom x = x := by
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    let s := Units.map γ.symm.toAlgHom.toMonoidHom t
    have ht : Units.map γ.toAlgHom.toMonoidHom s = t := Units.ext (γ.apply_symm_apply _)
    have hw := congrArg (fun z : Pt (Geo A) => z.ofConv (1 ⊗ₜ[F] a)) (h γ s)
    rw [twist_apply, cocharEval_apply, twist_laurent, ht, cocharEval_apply] at hw
    rw [map_sub, sub_eq_zero]
    exact hw
  change γ.toAlgHom (x.coeff n) = _
  rw [← laurentMap_coeff, he]

variable [Algebra.FiniteType F A] [_root_.IsReduced ((k ⊗[F] A) ⧸ kerIdeal f)]

private theorem commute_lift (hf : DefinedMap F f)
    (hl : (pull f).ker ≤ leviSubgroup k k c) (hr : RationalCochar (k := k) (A₀ := B) F (cocharPush f c)) :
    let x := extPts F k A (GmHopf k) (toConv (cocharAlg k c))
    Commute (convPost F A (laurentMap F (Algebra.TensorProduct.includeLeft :
      k →ₐ[F] k ⊗[F] k)) x) (convPost F A (laurentMap F (Algebra.TensorProduct.includeRight :
      k →ₐ[F] k ⊗[F] k)) x) := by
  intro x
  let T := k ⊗[F] k
  let φ : k →ₐ[F] T := Algebra.TensorProduct.includeLeft
  let ψ : k →ₐ[F] T := Algebra.TensorProduct.includeRight
  let e := extPts F k A (GmHopf T)
  let u := convPost k (Geo A) (laurentMap k (Algebra.ofId k T)) (toConv (cocharAlg k c))
  let v := e.symm (convPost F A (laurentMap F ψ) x)
  have hu : e u = convPost F A (laurentMap F φ) x := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    unfold e u x
    rw [extPts_apply, convPost_ofConv_apply, convPost_ofConv_apply, extPts_apply]
    ext n
    rw [laurentMap_coeff, laurentMap_coeff]
    rfl
  have hv : e v = convPost F A (laurentMap F ψ) x := e.apply_symm_apply _
  have he : pointsPullHom f (GmHopf T) u = pointsPullHom f (GmHopf T) v := by
    apply (extPts F k B (GmHopf T)).injective
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    obtain ⟨a, ha⟩ := hf b
    rw [extPts_apply, extPts_apply, pointsPullHom_ofConv_apply, pointsPullHom_ofConv_apply, ha]
    change (e u).ofConv a = (e v).ofConv a
    rw [hu, hv, convPost_ofConv_apply, convPost_ofConv_apply]
    change laurentMap F φ (cocharAlg k c (1 ⊗ₜ[F] a)) =
      laurentMap F ψ (cocharAlg k c (1 ⊗ₜ[F] a))
    obtain ⟨d, hd⟩ := hr
    have hφ : φ.comp (Algebra.ofId F k) = ψ.comp (Algebra.ofId F k) :=
      AlgHom.ext fun r => (φ.commutes r).trans (ψ.commutes r).symm
    rw [← ha, ← cocharAlg_cocharPush, ← hd, cocharAlg_cocharExt_one_tmul,
      ← AlgHom.comp_apply, ← AlgHom.comp_apply (laurentMap F ψ), ← laurentMap_comp,
      ← laurentMap_comp, hφ]
  have hk : u⁻¹ * v ∈ (pointsPullHom (k := k) f (GmHopf T)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have ht := (kills_levi_iff_commuteTensor c (u⁻¹ * v)).mp
    ((killsIdeal_levi_iff (GmHopf T) _).mpr (kernel_in_levi hl hk))
  have comm : Commute u (u⁻¹ * v) := by
    have h := commuteTensor_iff.mp ht (GmHopf T) (laurentMap k (Algebra.ofId k T))
      (AlgHom.id _ _)
    have eId : convPost k (Geo A) (AlgHom.id k (GmHopf T)) (u⁻¹ * v) = u⁻¹ * v := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro y
      rw [convPost_ofConv_apply, AlgHom.id_apply]
    rw [eId] at h
    exact h
  have huv : Commute u v := by
    simpa only [mul_inv_cancel_left] using (Commute.refl u).mul_right comm
  rw [← hu, ← hv]
  exact huv.map e

/-- Descent of a geometric lift, including inseparable field extensions. -/
theorem DefinedMap.descend_cochar [Algebra.IsAlgebraic F k] (hf : DefinedMap F f)
    (hl : (pull f).ker ≤ leviSubgroup k k c)
    (S : Subgroup (Pt (Geo A))) (hs : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ S, twist γ x ∈ S)
    (hfin : Finite (S ⊓ (pull f).ker : Subgroup (Pt (Geo A))))
    (hc : ∀ t, cocharEval c t ∈ S) (hr : RationalCochar (k := k) (A₀ := B) F (cocharPush f c)) :
    RationalCochar F c :=
  descend_commuting_cochar (fixed_coeff (twist_unique hf hl S hs hfin hc hr))
    (commute_lift hf hl hr)

end AlgebraicGeometry.GroupScheme
