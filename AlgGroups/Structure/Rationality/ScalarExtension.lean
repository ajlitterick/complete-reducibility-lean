import AlgGroups.Foundations.Hopf.ScalarTower
import AlgGroups.Structure.Dynamic.FiltrationRationality
import AlgGroups.Structure.Rationality.Coordinates
import AlgGroups.Structure.Rationality.Points

/-! # Field of definition after scalar extension -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Geometric

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] (e : B ≃ₐc[k] A)
  (H : Subgroup (Points (Spec[k] A) (baseSpec k)))

theorem transfer_member (x : WithConv (B →ₐ[k] k)) :
    x ∈ algPoints (A := B) (H.map (transferPoints (A := A) (B := B) e)) ↔
      kPointsPullHom (k := k) e.symm.toBialgHom x ∈ algPoints (A := A) H := by
  change Spec.mapMulEquiv x ∈ H.map _ ↔ Spec.mapMulEquiv _ ∈ H
  rw [← affinePoints_apply]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← he]
    exact (transferPoints_cancel e y).symm ▸ hy
  · intro h
    exact ⟨_, h, transferPoints_cancel e.symm _⟩

theorem transfer_vanishing :
    vanishingIdeal k B (algPoints (A := B) (H.map (transferPoints (A := A) (B := B) e))) =
    (vanishingIdeal k A (algPoints (A := A) H)).map e.symm.toAlgEquiv.toAlgHom := by
  ext b
  rw [Ideal.mem_map_iff_of_surjective _ e.symm.surjective]
  constructor
  · intro h
    refine ⟨e b, fun x hx => ?_, e.symm_apply_apply b⟩
    exact h _ (show Spec.mapMulEquiv (kPointsPullHom (k := k) e.toBialgHom x) ∈
      H.map (transferPoints (A := A) (B := B) e) from ⟨_, hx, affinePoints_apply _ _⟩)
  · rintro ⟨a,ha,rfl⟩ x hx
    exact ha _ ((transfer_member e H x).mp hx)

theorem transfer_closed (hh : IsZariskiClosedPoints (algPoints (A := A) H)) :
    IsZariskiClosedPoints (algPoints (A := B) (H.map (transferPoints (A := A) (B := B) e))) := by
  intro x hx
  rw [transfer_member]
  apply hh
  intro a ha
  apply hx (e.symm a)
  rw [transfer_vanishing]
  exact Ideal.mem_map_of_mem _ ha

theorem transfer_centralizer {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Bijective f) (D : Subgroup X) :
    (centralizer (D : Set X)).map f = centralizer (D.map f : Set Y) := by
  ext x
  obtain ⟨z,rfl⟩ := hf.2 x
  rw [mem_map_iff_mem hf.1, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · rintro h _ ⟨a,ha,rfl⟩
    rw [← map_mul, ← map_mul, h a ha]
  · intro h a ha
    apply hf.1
    rw [map_mul,map_mul]
    exact h _ ⟨a,ha,rfl⟩

end Geometric

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A]
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}

local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))
local notation "α" => towerEquiv F E k A

variable (E) in
/-- The same geometric subgroup, in the coordinates over E. -/
noncomputable abbrev extendedSubgroup (H : Subgroup (Points (Spec[k] Gr) (baseSpec k))) :
    Subgroup (Points (Spec[k] Ge) (baseSpec k)) :=
  H.map (transferPoints (A := Gr) (B := Ge) (α).symm)

variable (E) in
theorem defined_in_tower (h : IsDefinedOver F H) :
    IsDefinedOver E (H.map (transferPoints (A := Gr) (B := Ge) (α).symm)) := by
  obtain ⟨hc, I, hi⟩ := h
  refine ⟨transfer_closed _ _ hc, I.map (Algebra.TensorProduct.includeRight :
    A →ₐ[F] (E ⊗[F] A)), ?_⟩
  rw [transfer_vanishing, hi, Ideal.map_map, Ideal.map_map]
  congr 1

variable (E) in
/-- Rationality over E in the coordinates of the original fibre. -/
def RationalAt (c : Cocharacter k (Spec[k] Gr)) : Prop :=
  ∀ (a : A) (n : ℤ), ∃ r : E,
    (cocharAlg (A := Gr) k c (1 ⊗ₜ[F] a)).coeff n = algebraMap E k r

variable (E) in
def RationalPointAt (x : WithConv (Gr →ₐ[k] k)) : Prop :=
  ∀ a : A, ∃ r : E, x.ofConv (1 ⊗ₜ[F] a) = algebraMap E k r

private theorem extend_linear (φ : Gr → k)
    (hadd : ∀ u v, φ (u + v) = φ u + φ v)
    (hsm : ∀ (x : k) u, φ (x • u) = x * φ u)
    (h : ∀ a : A, ∃ r : E, φ (1 ⊗ₜ[F] a) = algebraMap E k r) (b : E ⊗[F] A) :
    ∃ r : E, φ ((α).symm (1 ⊗ₜ[E] b)) = algebraMap E k r := by
  induction b using TensorProduct.inductionOn with
  | add b c hb hc =>
    obtain ⟨x,hx⟩ := hb
    obtain ⟨y,hy⟩ := hc
    exact ⟨x + y, by rw [TensorProduct.tmul_add, map_add, hadd, hx, hy, map_add]⟩
  | tmul y a =>
    obtain ⟨x,hx⟩ := h a
    refine ⟨y * x, ?_⟩
    rw [towerEquiv_symm_tmul, Algebra.smul_def, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', hsm, hx, map_mul]

variable (E) in
theorem rationalPointAt_iff (x : WithConv (Gr →ₐ[k] k)) :
    RationalPointAt E x ↔ transferPoints (A := Gr) (B := Ge) (α).symm (Spec.mapMulEquiv x) ∈
      rationalPoints E k (E ⊗[F] A) := by
  rw [transferPoints, affinePoints_apply, mapMulEquiv_mem_rationalPoints_iff]
  constructor
  · intro h b
    exact extend_linear x.ofConv (map_add _) (map_smul _) h b
  · intro h a
    obtain ⟨r,hr⟩ := h (1 ⊗ₜ[F] a)
    change x.ofConv ((α).symm ((1 : k) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))) = _ at hr
    rw [towerEquiv_symm_tmul, one_smul] at hr
    exact ⟨r,hr⟩

variable (E) in
theorem rationalAt_iff (c : Cocharacter k (Spec[k] Gr)) :
    RationalAt E c ↔ RationalCochar (k := k) (A₀ := E ⊗[F] A) E (transferCochar (A := Gr) (B := Ge) (α).symm c) := by
  constructor
  · intro h
    apply WeightFiltration.exists_cocharExt_eq_of_coeff
    intro b n
    rw [transferCochar, cocharAlg_cocharPush]
    exact extend_linear (fun x => (cocharAlg (A := Gr) k c x).coeff n)
      (fun _ _ => by rw [map_add]; rfl)
      (fun _ _ => by rw [map_smul]; rfl)
      (fun a => h a n) b
  · rintro ⟨d,hd⟩ a n
    have hh := cocharAlg_cocharPush (α).symm.toBialgHom c ((1 : k) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))
    change cocharAlg (A := Ge) k (transferCochar (A := Gr) (B := Ge) (α).symm c) _ =
      cocharAlg (A := Gr) k c ((α).symm ((1 : k) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))) at hh
    rw [← hd, cocharAlg_cocharExt_one_tmul, towerEquiv_symm_tmul, one_smul] at hh
    rw [← hh, laurentMap_coeff]
    exact ⟨_, rfl⟩

end AlgebraicGeometry.GroupScheme
