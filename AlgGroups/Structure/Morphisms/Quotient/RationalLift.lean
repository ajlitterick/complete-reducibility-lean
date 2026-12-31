import AlgGroups.Structure.Isogeny.RationalLift
import AlgGroups.Structure.Rationality.Arithmetic

/-! # Lifting rational cocharacters through a quotient

Geometric lifting takes place in a reductive supplement. Only its
identity component has to be Galois stable. The ambient quotient
has reduced kernel.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k B D R : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing B] [HopfAlgebra F B] [CommRing D] [HopfAlgebra F D]
  [CommRing R] [HopfAlgebra k R] [Algebra.FiniteType k R]
local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g

variable [IsAlgClosed k]

theorem rational_of_cocharPow {c d : Cocharacter k (Spec[k] (Geo B))} {n : ℕ}
    (hd : RationalCochar F d) (h : IsCocharPow c d n) : RationalCochar F c := by
  have hr : RationalIn F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) d :=
    ⟨hd, by rw [ClosedSubgroupScheme.top_pointsSubgroup]; trivial⟩
  refine (hr.combine (e := c) hr (m := n) (n := 0) ?_).1
  intro t
  rw [h, CentreQuotient.cocharEval_pow, zpow_natCast, zpow_zero, mul_one]

variable [Algebra.FiniteType F B] [Algebra.FiniteType F D]
  {m : (k ⊗[F] D) →ₐc[k] R} {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}

variable (F) in
/-- A supplement mapping isogenously onto the quotient, with
Galois-stable identity component centralised by the kernel. -/
structure StableSupplement (m : Geo D →ₐc[k] R) (π : Geo B →ₐc[k] Geo D) : Prop where
  reductive : IsReductive k (Spec[k] R)
  onto : Function.Surjective (pull (m.comp π))
  finite : Finite (pull (m.comp π)).ker
  stable : ∀ γ : k ≃ₐ[F] k, ∀ x ∈ (V (identityComponentIdeal k R)).map (pull m),
    twist γ x ∈ (V (identityComponentIdeal k R)).map (pull m)
  central : ∀ x ∈ (pull π).ker, ∀ y ∈ (V (identityComponentIdeal k R)).map (pull m),
    Commute x y

namespace StableSupplement

variable (hs : StableSupplement F m π)

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem component_mem (a : Cocharacter k (Spec[k] R)) (t : kˣ) :
    cocharEval (cocharPush m a) t ∈ (V (identityComponentIdeal k R)).map (pull m) := by
  rw [push_eval]
  exact ⟨_, (mem_killSubgroup_iff _ _).mpr
    (cocharEval_kills _ a (cocharFactorsThrough_identityComponentIdeal' a) t), rfl⟩

include hs

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem kernel_levi (a : Cocharacter k (Spec[k] R)) :
    (pull π).ker ≤ leviSubgroup k k (cocharPush m a) :=
  fun x hx => (mem_leviSubgroup_iff_commute _ _).mpr fun t =>
    (hs.central x hx _ (component_mem (m := m) a t)).eq.symm

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem finite_inter :
    Finite (((V (identityComponentIdeal k R)).map (pull m)) ⊓ (pull π).ker :
      Subgroup (Pt (Geo D))) := by
  let f : (pull (m.comp π)).ker → Pt (Geo D) := fun x => pull m x
  have : Finite (pull (m.comp π)).ker := hs.finite
  refine Set.finite_coe_iff.mpr ((Set.finite_range f).subset ?_)
  rintro x ⟨⟨y,_,rfl⟩,hy⟩
  exact ⟨⟨y,by rw [MonoidHom.mem_ker, kPointsPullHom_comp]; exact hy⟩,rfl⟩

omit [Algebra.FiniteType F D] in
theorem par_preimage [_root_.IsReduced (Geo B)] (a : Cocharacter k (Spec[k] R))
    {x : Pt (Geo D)} (hx : pull π x ∈ parSubgroup k k (cocharPush π (cocharPush m a))) :
    x ∈ parSubgroup k k (cocharPush m a) := by
  obtain ⟨y,hy⟩ := hs.onto (pull π x)
  have he : cocharPush π (cocharPush m a) = cocharPush (m.comp π) a := by
    apply cochar_ext_eval
    intro t
    rw [push_eval,push_eval,push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
  have hpy : y ∈ parSubgroup k k a :=
    reflect_parabolic _ hs.onto hs.finite a (by rw [hy, ← he]; exact hx)
  have hk : (pull m y)⁻¹ * x ∈ (pull π).ker := by
    rw [kPointsPullHom_comp,MonoidHom.comp_apply] at hy
    rw [MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
  simpa using mul_mem (kPointsPullHom_mem_parSubgroup_cocharPush m a hpy)
    (leviSubgroup_le_parSubgroup _ k (hs.kernel_levi a hk))

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

/-- Lift a positive multiple of a rational cocharacter through the
supplement to a rational cocharacter of the ambient group. -/
theorem rational_lift [_root_.IsReduced (Geo B)] (hπ : DefinedMap F π)
    {d : Cocharacter k (Spec[k] (Geo B))} (hd : RationalCochar F d) :
    ∃ a : Cocharacter k (Spec[k] R), RationalCochar (k := k) (A₀ := D) F (cocharPush m a) ∧
      ∃ n : ℕ, 0 < n ∧ IsCocharPow (cocharPush π (cocharPush m a)) d n := by
  obtain ⟨n,hn,a,ha⟩ := lift_power hs.reductive (m.comp π) hs.onto hs.finite d
  have he : IsCocharPow (cocharPush π (cocharPush m a)) d n := by
    intro t
    rw [push_eval,push_eval,← ha,push_eval,kPointsPullHom_comp,MonoidHom.comp_apply]
  exact ⟨a,hπ.descend_cochar (hs.kernel_levi a) _ hs.stable hs.finite_inter
    (component_mem a) (rational_of_cocharPow hd he),n,hn,he⟩

end StableSupplement

end AlgebraicGeometry.GroupScheme
