import ReductiveReps.GIT.VectorOrbitBoundary

/-! # Vector orbits under a finite extension -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.VectorOrbit

variable {k V C : Type u} [Field k] [AddCommGroup V] [Module k V] [Group C]
  {ρ : Representation k C V} {v x : V} {S : Subgroup C}

/-- Orbit under a subgroup of the acting group. -/
def under (ρ : Representation k C V) (S : Subgroup C) (v : V) : Set V :=
  {x | ∃ g ∈ S, ρ g v = x}

lemma under_top (ρ : Representation k C V) (v : V) :
    under ρ ⊤ v = Set.range (fun g => ρ g v) := by
  ext x
  exact ⟨fun ⟨g,_,h⟩ => ⟨g,h⟩,fun ⟨g,h⟩ => ⟨g,Subgroup.mem_top _,h⟩⟩

lemma under_map {D : Type u} [Group D] (ρ : Representation k C V) (p : D →* C)
    (S : Subgroup D) (v : V) :
    under ρ (S.map p) v = under (ρ.comp p : Representation k D V) S v := by
  ext x
  exact ⟨fun ⟨_,⟨g,hg,rfl⟩,he⟩ => ⟨g,hg,he⟩,fun ⟨g,hg,he⟩ => ⟨_,⟨g,hg,rfl⟩,he⟩⟩

lemma under_range {A : Type u} [CommRing A] [HopfAlgebra k A]
    (ρ : Representation k C V) (p : WithConv (A →ₐ[k] k) →* C) (v : V) :
    under ρ p.range v = orbit (ρ.comp p : Representation k (WithConv (A →ₐ[k] k)) V) v := by
  rw [← Subgroup.map_top,under_map,under_top]
  rfl

private lemma under_trans {y : V} (hx : InClosure k (under ρ S v) x)
    (hy : InClosure k (under ρ S x) y) : InClosure k (under ρ S v) y := by
  intro f hf hz
  apply hy _ hf
  rintro _ ⟨g,hg,rfl⟩
  apply hx _ (polynomial_comp hf (ρ g))
  rintro _ ⟨a,ha,rfl⟩
  exact hz _ ⟨g*a,S.mul_mem hg ha,by rw [map_mul,mul_apply_eq_comp]⟩

private lemma finite_union (hi : S.index ≠ 0) (h : InClosure k (under ρ ⊤ v) x) :
    ∃ g, InClosure k (under ρ S v) (ρ g⁻¹ x) := by
  classical
  let : S.FiniteIndex := ⟨hi⟩
  let : Fintype (C ⧸ S) := Fintype.ofFinite _
  let r : C ⧸ S → C := Quotient.out
  by_contra! ht
  unfold InClosure at ht
  push Not at ht
  choose f hf hv hx using fun i => ht (r i)
  let d (i) := fun z => f i (ρ (r i)⁻¹ z)
  have hd (i) : d i ∈ polynomials k V := polynomial_comp (hf i) _
  have hn : (∏ i, d i) x ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  apply hn
  apply h _ ((polynomials k V).prod_mem fun i _ => hd i)
  rintro _ ⟨g,_,rfl⟩
  let i : C ⧸ S := g
  have he : (r i)⁻¹ * g ∈ S := QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (hv i _ ⟨_,he,by rw [map_mul,mul_apply_eq_comp]⟩)

variable [S.Normal]

private lemma reverse_translate (hi : S.index ≠ 0) (g : C)
    (h : InClosure k (under ρ S v) (ρ g v)) :
    InClosure k (under ρ S (ρ g v)) v := by
  have hp : ∀ n : ℕ, InClosure k (under ρ S (ρ g v)) (ρ (g^(n+1)) v) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add,pow_one]
      exact fun _ _ hz => hz _ ⟨1,S.one_mem,by rw [map_one,one_apply_eq_self]⟩
    | succ n ih =>
      apply under_trans ih
      rw [pow_succ g (n+1),map_mul,mul_apply_eq_comp]
      apply h.linear (ρ (g^(n+1)))
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨_,(inferInstance : S.Normal).conj_mem _ ha (g^(n+1)),by
        rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,map_mul,mul_apply_eq_comp]⟩
  have ht := hp (S.index-1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)] at ht
  apply under_trans ht
  exact fun _ _ hz => hz _ ⟨_,S.inv_mem (Subgroup.pow_index_mem S g),by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]⟩

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
  [Algebra.FiniteType k A] [IsDomain A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- A finite extension of a connected affine group has a closed orbit
precisely when the connected subgroup has a closed orbit. -/
theorem closed_iff_finite_extension (hi : S.index ≠ 0)
    (p : Pt A →* C) (hp : p.range = S) (hρ : IsRational (ρ.comp p : Representation k (Pt A) V))
    (v : V) : Closed k (under ρ ⊤ v) ↔ Closed k (under ρ S v) := by
  constructor
  · intro h x hx
    have hx' : InClosure k (under ρ ⊤ v) x := fun f hf hz =>
      hx f hf fun _ ⟨g,_,he⟩ => hz _ ⟨g,Subgroup.mem_top _,he⟩
    obtain ⟨g,_,rfl⟩ := h _ hx'
    have hy := reverse_translate hi g hx
    rw [← hp,under_range] at hx hy ⊢
    obtain ⟨f,hf,hn,hb⟩ := open_at_one hρ v 1 (by rw [map_one]; exact one_ne_zero)
    by_contra he
    apply hn
    apply hy _ hf
    rintro _ ⟨a,rfl⟩
    have ha := move_boundary v a (ρ := ρ.comp p) (show ρ g v ∈ boundary (ρ.comp p) v from ⟨hx,he⟩)
    by_contra hz
    obtain ⟨z,_,hze⟩ := hb _ ha.1 hz
    exact ha.2 ⟨z,hze⟩
  · intro h x hx
    obtain ⟨g,hg⟩ := finite_union hi hx
    obtain ⟨a,_,ha⟩ := h _ hg
    exact ⟨g*a,Subgroup.mem_top _,by
      rw [map_mul,mul_apply_eq_comp,ha,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,
        one_apply_eq_self]⟩

end AlgebraicGeometry.GroupScheme.VectorOrbit
