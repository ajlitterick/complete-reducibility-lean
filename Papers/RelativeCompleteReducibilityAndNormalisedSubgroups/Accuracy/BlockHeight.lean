import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Radical.UnipotentRadicalRelative
import ReductiveReps.LowHeight.CoxeterRank
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.BlockRoots

/-! # The three-block Levi satisfies the strict bound at three -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

namespace ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
section
variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
local notation "D₀" => identityComponentIdeal k B
local notation "U" => B ⧸ D₀

/-- A witness for the same strict bound on K° as in Theorem 4.3(2),
including attainment of the maximum on the nonempty root system. -/
def StrictBound (hB : IsReductive k (Spec[k] B)) : Prop :=
  let hZ := isReductive_quotient_identityComponentIdeal hB
  ∃ (I : Ideal U) (_ : I.IsHopfIdeal k) (_ : IsDomain (U ⧸ I))
    (hI : IsMaxTorusIdeal k U I) (b : (reductiveRootDatum I hZ hI).Base),
      IsGreatest (Set.range fun i : rootSet I hI.isTorus => serreHeight I hZ hI b i.val) 2 ∧
      AboveTwiceCoxeter I hZ hI b 3

private theorem bound_of_roots (hB : IsReductive k (Spec[k] B)) (J : Ideal B)
    [J.IsHopfIdeal k] [IsDomain (B ⧸ J)] (hT : IsMaxTorusIdeal k B J)
    (hroots : Nonempty (rootSet J hT.isTorus) ∧
      ∀ α β : rootSet J hT.isTorus, α.val - β.val ∉ rootSet J hT.isTorus) :
    StrictBound hB := by
  have hZ := isReductive_quotient_identityComponentIdeal hB
  have hz := (connectedSpace_spec_iff_identityComponentIdeal_eq_bot k B).mp
    ((connectedSpace_spec_iff_isDomain k B).mpr inferInstance)
  let I := J.map (Ideal.Quotient.mk D₀)
  have hI : IsMaxTorusIdeal k U I := hT.map_mk D₀ (by rw [hz];exact bot_le)
  have := hI.isHopfIdeal
  have := hI.isDomain
  have he : Ideal.comap (Ideal.Quotient.mk D₀) I = J := by
    rw [show I = Ideal.map (Ideal.Quotient.mk D₀) J from rfl,comap_map_mk_eq_sup,hz]
    simp
  let e := subgroupCharEquiv k D₀ J I he
  have hp (χ : CharLattice k J) : e χ ∈ rootSet I hI.isTorus ↔ χ ∈ rootSet J hT.isTorus :=
    subgroupCharEquiv_mem_rootSet_iff_of_kill_eq_top D₀ J I he hT.isTorus hI.isTorus
      (pointDerivationKill_identityComponentIdeal k _) χ
  obtain ⟨⟨x⟩,hno⟩ := hroots
  have : Nonempty (rootSet I hI.isTorus) := ⟨⟨e x.val,(hp _).mpr x.property⟩⟩
  -- No difference of roots of the Levi is a root, also on K°.
  have hn (a b : rootSet I hI.isTorus) : a.val - b.val ∉ rootSet I hI.isTorus := by
    obtain ⟨χ,hχ⟩ := e.surjective a.val
    obtain ⟨ψ,hψ⟩ := e.surjective b.val
    rw [← hχ,← hψ,← map_sub,hp]
    exact hno ⟨χ,(hp _).mp (hχ.symm ▸ a.property)⟩ ⟨ψ,(hp _).mp (hψ.symm ▸ b.property)⟩
  have := finite_rootSet_subtype I hI
  have := moduleFinite_charLattice I hI.isTorus
  have := isReduced_reductiveRootDatum I hZ hI
  obtain ⟨b,_⟩ := (reductiveRootDatum I hZ hI).exists_base_dominant 0
  obtain ⟨j,hj⟩ := b.support_nonempty
  have hb (i : rootSet I hI.isTorus) : serreHeight I hZ hI b i.val ≤ 2 := by
    rw [serreHeight_root]
    by_cases hi : b.IsPos i
    · -- Every positive root is simple.
      obtain ⟨l,hl,hp⟩ := hi.exists_mem_support_pos_pairingIn
      have he' : l = i := by
        by_contra h
        obtain ⟨m,hm⟩ := (reductiveRootDatum I hZ hI).root_sub_root_mem_of_pairingIn_pos hp h
        exact hn l i ((show m.val = l.val - i.val from hm) ▸ m.property)
      rw [← he',b.height_one_of_mem_support hl,mul_one]
    · rw [b.isPos_iff] at hi
      omega
  refine ⟨I,inferInstance,inferInstance,hI,b,⟨⟨j,?_⟩,?_⟩,?_⟩
  · change serreHeight I hZ hI b j.val = 2
    rw [serreHeight_root,b.height_one_of_mem_support hj,mul_one]
  · rintro _ ⟨i,rfl⟩
    exact hb i
  · exact fun i => lt_of_le_of_lt (hb i) (by decide)

end

local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "T" => glTorusIdeal k 6
local notation "J" => Ideal.map (Ideal.Quotient.mk K) T

local instance conn : IsDomain (A ⧸ K) := isDomain_dynamicLevi c

theorem strict_bound : StrictBound (reductive (k := k)) := by
  have hT := max_torus (k := k)
  have := hT.isHopfIdeal
  have := hT.isDomain
  exact bound_of_roots (k := k) (B := A ⧸ K) (reductive (k := k)) J hT (roots (k := k))

end ThreeBlocks

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
