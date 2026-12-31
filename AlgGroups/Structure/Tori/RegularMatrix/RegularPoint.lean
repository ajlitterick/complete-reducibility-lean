import AlgGroups.Structure.Tori.RegularMatrix.Curves
import AlgGroups.Structure.Tori.RegularMatrix.Family
import AlgGroups.Structure.Tori.RegularMatrix.OpenSet
import AlgGroups.Structure.Tori.RegularMatrix.RationalImage

/-! # A rational matrix with torus stabiliser up to finite index -/

open AlgebraicGeometry WithConv
open scoped Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
  [Algebra.FiniteType k A] [IsDomain A]
  {n : Type} [Fintype n] [DecidableEq n] (m : GLHopf k n →ₐc[k] A)
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)
local notation "Mat" => Matrix n n k
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "V" => killSubgroup (k := k) I

theorem regular_point (F : Type u) [Field F] [Algebra F k] [Infinite F]
    (hm : Function.Surjective m)
    (hs : ∀ γ : k ≃ₐ[F] k, ∀ X ∈ space m, γ.mapMatrix X ∈ space m) :
    ∃ (g : Pt) (X : Mat), X ∈ fixed m V ∧ Regular m I hr ht X ∧
      ∀ γ : k ≃ₐ[F] k, γ.mapMatrix (act m g X) = act m g X := by
  obtain ⟨f,c,hc,hn⟩ := regular_function I hr ht
  let D := direction m I ht f
  have hd := direction_mem m I hr ht f c hc
  have hD : Regular m I hr ht D := by
    intro α hα he
    have hne : tangent m (rootDer I hr ht hα) ≠ 0 := fun h =>
      rootDer_ne_zero I hr ht hα (tangent_inj m hm (h.trans (map_zero _).symm))
    exact smul_ne_zero (hn ⟨α,hα⟩) hne
      ((direction_root_der m I hr ht f hα (hc ⟨α,hα⟩)).symm.trans (sub_eq_zero.mpr he))
  obtain ⟨R,_,_,_,_,Y,Z,hyz⟩ := conjugate_family m (fixed m V)
  obtain ⟨w,hw,_⟩ := (hyz D D).mp ⟨hd,1,(act_one _ _).symm⟩
  obtain ⟨r,hr',hreg⟩ := regular_condition m I hr ht Y w (hw.symm ▸ hD)
  have hconj (z : R →ₐ[k] k) := (hyz _ _).mpr ⟨z,rfl,rfl⟩
  have hwz (z : R →ₐ[k] k) : Z.map z ∈ space m := by
    obtain ⟨hy,g,hg⟩ := hconj z
    rw [hg]
    exact act_mem m g hy.1
  obtain ⟨z,hz,hσ⟩ := rational_matrix F (space m) hs Z hwz D (fun W hw => by
    obtain ⟨U,hu,hpath⟩ := all_paths m I hr ht f c hc hn hw
    refine ⟨U,hu,fun s => ?_⟩
    obtain ⟨g,B,hb,he⟩ := hpath s
    obtain ⟨z,_,hz⟩ := (hyz B _).mp ⟨hb,g,he⟩
    exact ⟨z,hz.symm⟩) r hr'
  obtain ⟨hy,g,hg⟩ := hconj z
  rw [hg] at hσ
  exact ⟨g,Y.map z,hy,hreg z hz,hσ⟩

end AlgebraicGeometry.GroupScheme.StableTorus
