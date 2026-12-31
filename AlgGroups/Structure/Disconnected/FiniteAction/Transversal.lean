import AlgGroups.Structure.Disconnected.FiniteAction.Basic

/-! # A finite Galois-stable family of transversals

A transversal need not be fixed by the field automorphisms. Its
translates form a finite family which can be used in a common norm.
-/

open Subgroup
universe u v
namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction

variable {Γ : Type v} {G : Type u} [Group Γ] [Group G]
  {ρ : FiniteOrbitAction Γ G} {H : Subgroup G} [H.Normal]

structure Family (ρ : FiniteOrbitAction Γ G) (H : Subgroup G) where
  W : Type u
  finite : Fintype W
  nonempty : Nonempty W
  x : W → G
  perm : G → Equiv.Perm W
  change : Γ → Equiv.Perm W
  coset : ∀ g i, g * x i * (x (perm g i))⁻¹ ∈ H
  product : ∀ g h i, perm (g*h) i = perm g (perm h i)
  fixed : ∀ h ∈ H, ∀ i, perm h i = i
  natural : ∀ γ i, x (change γ i) = ρ.act γ (x i)
  compat : ∀ γ g i, change γ (perm g i) = perm (ρ.act γ g) (change γ i)

private def move (h : ρ.Stable H) (γ : Γ) (r : G ⧸ H → G) (q : G ⧸ H) :=
  ρ.act γ (r ((ρ.quotient H h).act γ⁻¹ q))

private theorem move_mul (h : ρ.Stable H) (γ δ : Γ) (r : G ⧸ H → G) :
    move h γ (move h δ r) = move h (γ * δ) r := by
  funext q
  rw [move,move,move,mul_inv_rev,ρ.mul,(ρ.quotient H h).mul]

private theorem move_one (h : ρ.Stable H) (r : G ⧸ H → G) : move h 1 r = r := by
  funext q
  rw [move,inv_one,ρ.one,(ρ.quotient H h).one]

private theorem finite_sections [H.FiniteIndex] (h : ρ.Stable H) (r : G ⧸ H → G) :
    (Set.range fun γ => move h γ r).Finite := by
  let O := {x | ∃ γ, ∃ y ∈ Set.range r, ρ.act γ y = x}
  have ho : O.Finite := ρ.finite_orbit_union _ (Set.finite_range r)
  apply (Set.Finite.pi' (ι := G ⧸ H) (t := fun _ => O) (fun _ => ho)).subset
  rintro _ ⟨γ,rfl⟩ q
  exact ⟨γ,_,Set.mem_range_self _,rfl⟩

private def translate (h : ρ.Stable H) (r : G ⧸ H → G) (γ : Γ) :
    Equiv.Perm (Set.range fun δ => move h δ r) where
  toFun s := ⟨move h γ s.val, by
    obtain ⟨δ,hδ⟩ := s.property
    exact ⟨γ*δ,by rw [← hδ,move_mul]⟩⟩
  invFun s := ⟨move h γ⁻¹ s.val, by
    obtain ⟨δ,hδ⟩ := s.property
    exact ⟨γ⁻¹*δ,by rw [← hδ,move_mul]⟩⟩
  left_inv s := Subtype.ext (show move h γ⁻¹ (move h γ s.val) = s.val by
    rw [move_mul,inv_mul_cancel,move_one])
  right_inv s := Subtype.ext (show move h γ (move h γ⁻¹ s.val) = s.val by
    rw [move_mul,mul_inv_cancel,move_one])

theorem family [H.FiniteIndex] (h : ρ.Stable H) : Nonempty (Family ρ H) := by
  classical
  let Q := G ⧸ H
  let π := QuotientGroup.mk' H
  let τ := ρ.quotient H h
  have hs : Function.Surjective π := QuotientGroup.mk_surjective
  choose r hr using hs
  let R := Set.range fun γ => move h γ r
  have : Fintype R := (finite_sections h r).fintype
  have : Nonempty R := ⟨⟨_,Set.mem_range_self 1⟩⟩
  let := Fintype.ofFinite (G ⧸ H)
  have hq (s : R) (q : Q) : π (s.val q) = q := by
    obtain ⟨γ,hγ⟩ := s.property
    rw [← hγ]
    change τ.act γ (π (r (τ.act γ⁻¹ q))) = q
    rw [hr,← τ.mul,mul_inv_cancel,τ.one]
  refine ⟨⟨R × Q,inferInstance,inferInstance,fun i => i.1.val i.2,
    fun g => Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (π g)),
    fun γ => Equiv.prodCongr (translate h r γ) (τ.equiv γ).toEquiv,
    ?_,?_,?_,?_,?_⟩⟩
  · rintro g ⟨s,q⟩
    change g * s.val q * (s.val (π g * q))⁻¹ ∈ H
    rw [← QuotientGroup.eq_one_iff]
    change π _ = _
    rw [map_mul,map_mul,map_inv,hq,hq,mul_inv_cancel]
  · rintro g t ⟨s,q⟩
    exact Prod.ext rfl (show π (g*t) * q = π g * (π t * q) by rw [map_mul,mul_assoc])
  · rintro t ht ⟨s,q⟩
    have he : π t = 1 := by rw [show π t = (t : G ⧸ H) from rfl,QuotientGroup.eq_one_iff]; exact ht
    exact Prod.ext rfl (show π t * q = q by rw [he,one_mul])
  · rintro γ ⟨s,q⟩
    change ρ.act γ (s.val (τ.act γ⁻¹ (τ.act γ q))) = _
    rw [← τ.mul,inv_mul_cancel,τ.one]
  · rintro γ g ⟨s,q⟩
    exact Prod.ext rfl (show τ.act γ (π g * q) = π (ρ.act γ g) * τ.act γ q by
      rw [map_mul];rfl)

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction
