import AlgGroups.Structure.GIT.TupleOrbits.Fibre
import AlgGroups.Structure.GIT.TupleOrbits.Translation

/-! # Closedness of orbits in a subspace of the tuple space

The equivalence of projection and the full inverse image is not needed to
prove closedness *within* the inverse image.
-/
open AlgebraicGeometry WithConv Subgroup
universe u
namespace AlgebraicGeometry.GroupScheme
open DisconnectedKempf
variable {k A B D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D] {n : ℕ}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

namespace RelativeOrbit

/-- For each point of X its orbit is closed in the subspace topology.
This is used for invariant sets X. -/
def ClosedOrbitsIn (S : Subgroup (Pt A)) (X : Set (Fin n → Pt A)) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, InClosure S v w → ∃ g ∈ S, w = conjTuples (Fin n) g v

theorem ClosedOrbitsIn.finite_extension {X : Set (Fin n → Pt A)} {C : Type*} [Group C]
    (p : C →* Pt A) (S : Subgroup C) (hi : S.index ≠ 0)
    (hX : ∀ g : C, ∀ v ∈ X, conjTuples (Fin n) (p g) v ∈ X)
    (h : ClosedOrbitsIn (S.map p) X) :
    ClosedOrbitsIn p.range X := by
  intro v hv w hw hc
  obtain ⟨g,hg⟩ := finite_union p S hi hc
  obtain ⟨a,⟨b,_,rfl⟩,ha⟩ := h _ hv _ (by rw [← map_inv]; exact hX _ _ hw) hg
  refine ⟨p g * p b,p.range.mul_mem ⟨_,rfl⟩ ⟨_,rfl⟩,?_⟩
  rw [map_mul,Equiv.Perm.mul_apply,← ha,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem ClosedOrbitsIn.closed {S : Subgroup (Pt A)} {X : Set (Fin n → Pt A)}
    (h : ClosedOrbitsIn S X) (hc : ClosedSet X)
    (hX : ∀ g ∈ S, ∀ v ∈ X, conjTuples (Fin n) g v ∈ X) :
    ∀ v ∈ X, Closed S v :=
  fun v hv _ hw => h _ hv _ (hc.orbit (fun g hg => hX g hg v hv) hw) hw

end RelativeOrbit

open RelativeOrbit
variable {j : WithConv (D →ₐ[k] k) →* WithConv (A →ₐ[k] k)}
  {p : WithConv (D →ₐ[k] k) →* WithConv (B →ₐ[k] k)}
  {T : Subgroup (WithConv (D →ₐ[k] k))} {v : Fin n → WithConv (D →ₐ[k] k)}

theorem orbitFibre_invariant (g : Pt A) (hg : g ∈ T.map j) :
    ∀ x ∈ orbitFibre j p T v, conjTuples (Fin n) g x ∈ orbitFibre j p T v := by
  obtain ⟨a,ha,rfl⟩ := hg
  rintro _ ⟨x,⟨b,hb,hx⟩,rfl⟩
  refine ⟨conjTuples (Fin n) a x,⟨p a * b,mul_mem ⟨a,ha,rfl⟩ hb,?_⟩,?_⟩
  · rw [map_mul,Equiv.Perm.mul_apply,← hx]
    ext i : 1
    simp only [Function.comp_apply,conjTuples_apply,map_mul,map_inv]
  · ext i : 1
    simp only [Function.comp_apply,conjTuples_apply,map_mul,map_inv]

private theorem orbitFibre_translate {S : Subgroup (Pt A)}
    (hk : p.ker.map j ≤ centralizer (S : Set (Pt A)))
    {x y} (hx : x ∈ orbitFibre j p T v) (hy : y ∈ orbitFibre j p T v) :
    ∃ g ∈ T.map j, ∃ c : Fin n → Pt A,
      (∀ i, c i ∈ centralizer (S : Set (Pt A))) ∧ y = conjTuples (Fin n) g x * c := by
  obtain ⟨x,⟨_,⟨a,ha,rfl⟩,hx'⟩,rfl⟩ := hx
  obtain ⟨y,⟨_,⟨b,hb,rfl⟩,hy'⟩,rfl⟩ := hy
  let g := b * a⁻¹
  let z := conjTuples (Fin n) g x
  have he : p ∘ y = conjTuples (Fin n) (p g) (p ∘ x) := by
    rw [hx',← Equiv.Perm.mul_apply,← map_mul,← map_mul]
    simp only [g,inv_mul_cancel_right,hy']
  refine ⟨j g,⟨_,mul_mem hb (inv_mem ha),rfl⟩,fun i => j ((z i)⁻¹ * y i),fun i => ?_,?_⟩
  · apply hk
    refine ⟨_,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,inv_mul_eq_one]
    simpa only [z,Function.comp_apply,conjTuples_apply,map_mul,map_inv] using (congrFun he i).symm
  · ext i : 1
    simp only [z,Function.comp_apply,conjTuples_apply,map_mul,map_inv,Pi.mul_apply,
      mul_inv_cancel_left]

private theorem closed_translate {S : Subgroup (Pt A)} {x : Fin n → Pt A}
    (hx : Closed S x) {a : Pt A} (ha : a ∈ normalizer (S : Set (Pt A)))
    {c : Fin n → Pt A} (hc : ∀ i, c i ∈ centralizer (S : Set (Pt A))) :
    Closed S (conjTuples (Fin n) a x * c) := by
  intro y hy
  have ht : InClosure S (conjTuples (Fin n) a x) (y * c⁻¹) :=
    (right_specialisation_iff hc).mp (by rwa [inv_mul_cancel_right])
  have hu : InClosure S x (conjTuples (Fin n) a⁻¹ (y * c⁻¹)) := by
    apply (normal_specialisation_iff ha).mp
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact ht
  obtain ⟨g,hg,he⟩ := hx _ hu
  have he' : y * c⁻¹ = conjTuples (Fin n) (a*g*a⁻¹) (conjTuples (Fin n) a x) := by
    rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Equiv.Perm.mul_apply,
      ← he,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have hga := (mem_normalizer_iff.mp ha g).mp hg
  refine ⟨_,hga,?_⟩
  rw [mul_inv_eq_iff_eq_mul.mp he']
  ext i : 1
  simp only [Pi.mul_apply,conjTuples_apply,mul_assoc,show (a * (g * a⁻¹))⁻¹ * c i = c i * (a * (g * a⁻¹))⁻¹ from
    (hc i) _ (S.inv_mem (by rwa [← mul_assoc]))]

/-- Condition (1) implies (4) via translations by the kernel. -/
theorem orbitFibre_closed {S : Subgroup (Pt A)}
    (hk : p.ker.map j ≤ centralizer (S : Set (Pt A)))
    (hn : T.map j ≤ normalizer (S : Set (Pt A)))
    (he : ∀ x : Fin n → Pt A, Closed (T.map j) x ↔ Closed S x)
    (h : Closed (T.map j) (j ∘ v)) :
    ∀ w ∈ orbitFibre j p T v, Closed (T.map j) w := by
  intro w hw
  obtain ⟨_,hg,c,hc,rfl⟩ := orbitFibre_translate hk (mem_orbitFibre j p T v) hw
  exact (he _).mpr (closed_translate ((he _).mp h) (hn hg) hc)

/-- All orbits of the connected actor are relatively closed in the fibre.
Only the centralising property of the kernel and normalisation by the
larger actor enter here. -/
theorem orbitFibre_closedIn [Algebra.FiniteType k A] [IsAlgClosed k]
    {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E] [IsDomain E]
    (φ : A →ₐc[k] E) {S : Subgroup (Pt A)} (hS : (pull φ).range = S)
    (hk : p.ker.map j ≤ centralizer (S : Set (Pt A)))
    (hn : T.map j ≤ normalizer (S : Set (Pt A))) :
    ClosedOrbitsIn S (orbitFibre j p T v) := by
  intro x hx y hy hcl
  obtain ⟨g,hg,c,hc,rfl⟩ := orbitFibre_translate hk hx hy
  have hh := reverse_symmetry (S := S) (fun w => conjTuples (Fin n) g w * c)
    (fun _ _ => (right_specialisation_iff hc).trans (normal_specialisation_iff (hn hg))) hcl
  rw [← hS] at hh hcl ⊢
  exact same_orbit φ hcl hh

end AlgebraicGeometry.GroupScheme
