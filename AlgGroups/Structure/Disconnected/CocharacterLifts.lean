import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Subgroups.FiniteIndex

/-! # Lifting cocharacters and reflecting parabolics for disconnected groups -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

omit [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsAlgClosed k] in
theorem push_eval (f : B →ₐc[k] A) (c : Cocharacter k (Spec[k] A)) (t : kˣ) :
    cocharEval (cocharPush f c) t = pull f (cocharEval c t) :=
  (kPointsPullHom_cocharEval_map f c t).symm

omit [Algebra.FiniteType k A] in
theorem restrict_push (I : Ideal A) [I.IsHopfIdeal k] (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) :
    cocharPush (mkH I) (cocharRestrict I c hc) = c := by
  apply cochar_ext_eval
  intro t
  rw [push_eval, kPointsPullHom_cocharEval_cocharRestrict]

omit [Algebra.FiniteType k A] [IsAlgClosed k] in
theorem uni_inc_iff (I : Ideal A) [I.IsHopfIdeal k] (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (x : Pt (A ⧸ I)) :
    inc I x ∈ uniSubgroup k k c ↔ x ∈ uniSubgroup k k (cocharRestrict I c hc) := by
  rw [← killsIdeal_unipotent_iff, ← killsIdeal_unipotent_iff,
    ← map_mk_dynamicUnipotentIdeal I c hc, killsIdeal_map_mk_iff]

/-- Lift a contracting element through N → N/C. Only the identity
components are needed for the connected open-cell theorem. -/
theorem lift_uni [_root_.IsReduced B] (f : B →ₐc[k] A) (hs : Function.Surjective (pull f))
    (c : Cocharacter k (Spec[k] A)) {v : Pt B} (hv : v ∈ uniSubgroup k k (cocharPush f c)) :
    ∃ u ∈ uniSubgroup k k c, pull f u = v := by
  let I := identityComponentIdeal k A
  let J := identityComponentIdeal k B
  obtain ⟨q,hq,eq⟩ := restrict_epi f hs
  have hi : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    obtain ⟨z,rfl⟩ := hq y
    change z.ofConv (q x) = 0
    rw [hx, map_zero]
  have hc := cocharFactorsThrough_identityComponentIdeal' c
  have hd := cocharFactorsThrough_identityComponentIdeal' (cocharPush f c)
  have he : cocharPush q (cocharRestrict I c hc) =
      cocharRestrict J (cocharPush f c) hd := by
    apply cochar_ext_eval
    intro t
    apply kPointsPullHom_mk_injective J
    rw [push_eval,eq,kPointsPullHom_cocharEval_cocharRestrict,
      kPointsPullHom_cocharEval_cocharRestrict,push_eval]
  have hvJ : v ∈ V J := by
    let U := dynamicUnipotentIdeal k B (cocharPush f c)
    have : U.IsPrime := (Ideal.Quotient.isDomain_iff_prime U).mp (isDomain_dynamicUnipotent _)
    have hle : J ≤ U := identityComponentIdeal_le_of_isPrime _
    exact (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (killsIdeal_unipotent_iff k v).mpr hv a (hle ha)
  obtain ⟨w,rfl⟩ := (inc_range (k := k) J).ge hvJ
  rw [uni_inc_iff J _ hd, ← he] at hv
  obtain ⟨u,hu,rfl⟩ := exists_uniSubgroup_kPointsPullHom_eq q hi _ hv
  exact ⟨inc I u,(uni_inc_iff I c hc u).mpr hu,(eq u).symm⟩

set_option maxHeartbeats 220000 in
/-- Lift a positive multiple through M → N/C. The finite kernel on
identity components is central there, even for disconnected M. -/
theorem lift_power (hA : IsReductive k (Spec[k] A)) (f : B →ₐc[k] A)
    (hs : Function.Surjective (pull f)) (hf : Finite (pull f).ker) (d : Cocharacter k (Spec[k] B)) :
    ∃ (n : ℕ), 0 < n ∧ ∃ c : Cocharacter k (Spec[k] A), IsCocharPow (cocharPush f c) d n := by
  let I := identityComponentIdeal k A
  let J := identityComponentIdeal k B
  obtain ⟨q,hq,eq⟩ := restrict_epi f hs
  have hfin : Finite (pull q).ker := by
    let g : (pull q).ker → (pull f).ker := fun x => ⟨inc I x, by
      rw [MonoidHom.mem_ker, ← eq, MonoidHom.mem_ker.mp x.property, map_one]⟩
    exact Finite.of_injective g fun x y e => Subtype.ext
      (kPointsPullHom_mk_injective I (congrArg Subtype.val e))
  have hker (x : Pt (A ⧸ I)) (hx : pull q x = 1) : x ∈ center (Pt (A ⧸ I)) :=
    mem_center_iff.mpr fun y => (commute_of_mem_finite_normal (MonoidHom.normal_ker (pull q))
      (Set.finite_coe_iff.mp hfin) (MonoidHom.mem_ker.mpr hx) y).eq.symm
  have := isReduced_of_isReductive hA
  have hd := cocharFactorsThrough_identityComponentIdeal' d
  obtain ⟨n,hn,c,hc⟩ := exists_cochar_lift_of_central_ker
    (k := k) (A := A ⧸ I) (B := B ⧸ J)
    (isReductive_quotient_identityComponentIdeal hA) q hq hker (cocharRestrict J d hd)
  refine ⟨n,hn,cocharPush (mkH I) c,fun t => ?_⟩
  rw [push_eval,push_eval,← eq,hc,map_pow,kPointsPullHom_cocharEval_cocharRestrict,
    CentreQuotient.cocharEval_pow]

omit [Algebra.FiniteType k B] in
theorem reflect_levi (f : B →ₐc[k] A) (hf : Finite (pull f).ker)
    (c : Cocharacter k (Spec[k] A)) {x : Pt A} (hx : pull f x ∈ leviSubgroup k k (cocharPush f c)) :
    x ∈ leviSubgroup k k c := by
  let Γ := (leviSubgroup k k (cocharPush f c)).comap (pull f)
  let l : kˣ →* Pt A := ⟨⟨cocharEval c,cocharEval_one c⟩,cocharEval_mul c⟩
  have hp : (cocharImageIdeal k c).IsPrime := RingHom.ker_isPrime _
  have hle : closureIdentityIdeal l.range ≤ cocharImageIdeal k c := by
    refine closureIdentityIdeal_le _ _ ?_ (killsIdeal_one _)
    intro a ha
    exact (mem_cocharImageIdeal_iff c a).mpr fun t =>
      (mem_vanishingIdeal_iff k A _ a).mp ha _ ⟨t,rfl⟩
  rw [mem_leviSubgroup_iff_commute]
  intro t
  refine (commute_of_mem_killSubgroup_closureIdentityIdeal (Γ := Γ) (Δ := l.range)
    (Set.finite_coe_iff.mp hf) ?_ (show x ∈ Γ from hx)
    (show cocharEval c t ∈ V (closureIdentityIdeal l.range) from
      (mem_killSubgroup_iff _ _).mpr fun a ha =>
        killsIdeal_cocharImageIdeal_cocharEval c t a (hle ha))).eq.symm
  rintro y hy _ ⟨s,rfl⟩
  have e := (mem_leviSubgroup_iff_commute (cocharPush f c) _).mp (mem_comap.mp hy) s
  change pull f (y * cocharEval c s * y⁻¹ * (cocharEval c s)⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,← push_eval,e.symm,mul_inv_cancel_right,mul_inv_cancel]

theorem reflect_parabolic [_root_.IsReduced B] (f : B →ₐc[k] A)
    (hs : Function.Surjective (pull f)) (hf : Finite (pull f).ker)
    (c : Cocharacter k (Spec[k] A)) {x : Pt A} (hx : pull f x ∈ parSubgroup k k (cocharPush f c)) :
    x ∈ parSubgroup k k c := by
  obtain ⟨l,v,hl,hv,he⟩ := exists_levi_mul_unipotent _ ((killsIdeal_parabolic_iff k _).mpr hx)
  obtain ⟨u,hu,rfl⟩ := lift_uni f hs c ((killsIdeal_unipotent_iff k _).mp hv)
  have h : x * u⁻¹ ∈ leviSubgroup k k c := by
    apply reflect_levi f hf c
    rw [map_mul,map_inv,he,mul_inv_cancel_right]
    exact (killsIdeal_levi_iff k _).mp hl
  have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  simpa using mul_mem (leviSubgroup_le_parSubgroup c k h) hup

end AlgebraicGeometry.GroupScheme
