import BGG.Verma.ExtremalWeights
import BGG.Verma.RootPartitionIndex
import BGG.Weight.LongestWeylRho
import BGG.CategoryO.FiniteRepresentation
import BGG.CategoryO.CharacterExpansion

noncomputable section
namespace BGG.Contragredient
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [FiniteDimensional K M]
  [IsSimpleModule (UniversalEnvelopingAlgebra K L) M]

/-- A finite simple module has simple ordinary contragredient. -/
theorem finiteDual_isSimple :
    letI := envelopingModule (K:=K) (L:=L) (M:=M)
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Module.Dual K M) := by
  letI := envelopingModule (K:=K) (L:=L) (M:=M)
  letI := tower (K:=K) (L:=L) (M:=M)
  letI : Nontrivial M := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K L) M
  apply (isSimpleModule_iff _ _).mpr
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  let W := S.restrictScalars K
  let A := W.dualCoannihilator
  have stable (x : L) (v : M) (hv : v ∈ A) : UniversalEnvelopingAlgebra.ι K x • v ∈ A := by
    apply (Submodule.mem_dualCoannihilator _).2
    intro φ hφ
    have h := (Submodule.mem_dualCoannihilator _).1 hv
      (UniversalEnvelopingAlgebra.ι K x • φ) (S.smul_mem _ hφ)
    rw [iota_apply] at h
    exact neg_eq_zero.mp h
  let T : Submodule (UniversalEnvelopingAlgebra K L) M :=
    { A.toAddSubmonoid with smul_mem' := enveloping_smul_mem A stable }
  have hd : A.dualAnnihilator = W := Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases eq_bot_or_eq_top T with h | h
  · right
    have ha : A = ⊥ := by
      ext v
      change v ∈ T ↔ _
      rw [h] <;> rfl
    apply (Submodule.restrictScalars_eq_top_iff K (UniversalEnvelopingAlgebra K L) (Module.Dual K M)).mp
    change W = ⊤
    rw [← hd,ha,Submodule.dualAnnihilator_bot]
  · left
    have ha : A = ⊤ := by
      ext v
      change v ∈ T ↔ _
      rw [h] <;> rfl
    apply (Submodule.restrictScalars_eq_bot_iff K (UniversalEnvelopingAlgebra K L) (Module.Dual K M)).mp
    change W = ⊥
    rw [← hd,ha,Submodule.dualAnnihilator_top]
end BGG.Contragredient
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction

namespace BGG.Verma.FiniteSimpleOrdinaryDual
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] simpleLieRingModule simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "P" => rootSystem H
local notation "long" => RootWords.longest (rootSystem H) Δ

/-- Minus the longest Weyl element preserves the positive root cone on arbitrary weights. -/
theorem neg_longest_monotone {μ ν : H →ₗ[K] K}
    (h : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν) :
    WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) (-(long • μ)) (-(long • ν)) := by
  classical
  letI := (rootSystem H).indexNeg
  let g := RootWords.longest (rootSystem H) Δ
  have hex (i : Δ.support) : ∃ d : Δ.support →₀ ℕ, -(g • (rootSystem H).root i) =
      positiveCombination (k:=K) (fun j : Δ.support => (rootSystem H).root j) d := by
    let a := (rootSystem H).weylGroupToPerm g i
    have hn : ¬ Δ.IsPos a := fun hp =>
      (RootWords.sign_of_max_length P Δ g (RootWords.length_longest P Δ) i).mp hp
        (Δ.isPos_of_mem_support i.property)
    have hp : Δ.IsPos (-a) := (RootPairing.Base.IsPos.neg_iff_not Δ a).2 hn
    obtain ⟨d,hd⟩ := positive_root_combination H Δ (-a) hp
    refine ⟨d,?_⟩
    rw [RootPairing.weylGroup_apply_root]
    change -((rootSystem H).root a) = _
    change (rootSystem H).root ((rootSystem H).reflectionPerm a a) = _ at hd
    simpa only [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self] using hd
  choose D hD using hex
  obtain ⟨c,hc⟩ := h
  refine ⟨∑ i, c i • D i,?_⟩
  change -(g • ν) - -(g • μ) = _
  calc
    _ = -(g • (ν - μ)) := by rw [smul_sub]; abel
    _ = -(g • (∑ i : Δ.support, c i • (rootSystem H).root i)) := by
      rw [hc,positiveCombination_eq_finite_sum]; simp only [Nat.cast_smul_eq_nsmul]
    _ = _ := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib, map_sum]
      apply Finset.sum_congr rfl; intro i _; rw [map_nsmul, ← hD, smul_comm g, smul_neg]

/-- Every actual ordinary-dual weight lies below the negative longest translate. -/
theorem dual_weight_le (lam χ : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (hχ : weightCharacter (M:=Module.Dual K (SimpleQuotient H Δ lam)) χ ≠ 0) :
    WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) χ (-(long • lam)) := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  let g := RootWords.longest (rootSystem H) Δ
  have hnon : weightCharacter (M:=SimpleQuotient H Δ lam) (g⁻¹ • (-χ)) ≠ 0 := by
    rw [WeightReflection.weightCharacter_weyl, ← FiniteRepresentation.weightCharacter_dual H χ]
    exact hχ
  have hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) (g⁻¹ • (-χ)) lam := by
    by_contra h
    exact hnon (simple_character_eq_zero_of_not_le H Δ lam _ h)
  have h := neg_longest_monotone H Δ hle
  change WeightLE (k:=K) _ (-(g • (g⁻¹ • (-χ)))) (-(g • lam)) at h
  simpa only [smul_inv_smul,neg_neg] using h


/-- Actual ordinary contragredient duality sends a finite simple to the simple of
highest weight minus the longest ordinary Weyl translate. -/
theorem dual_equiv_simple (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=SimpleQuotient H Δ lam)
    Nonempty (Module.Dual K (SimpleQuotient H Δ lam) ≃ₗ[UniversalEnvelopingAlgebra K L]
      SimpleQuotient H Δ (-(long • lam))) := by
  let E := SimpleQuotient H Δ lam
  let D := Module.Dual K E
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  letI := simpleQuotient_isSimple H Δ lam
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=E)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=E)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=E)
  letI := Contragredient.finiteDual_isSimple (K:=K) (L:=L) (M:=E)
  obtain ⟨ν,⟨e⟩⟩ := (isInCategoryO_of_finite H (nPos H Δ) (M:=D)).exists_simpleQuotient_equiv H Δ
  let f : D →ₗ⁅K,L⁆ SimpleQuotient H Δ ν := {
    toLinearMap := e.toLinearMap.restrictScalars K
    map_lie' := by
      intro x φ
      change e ⁅x,φ⁆ = UniversalEnvelopingAlgebra.ι K x • e φ
      rw [← e.map_smul]
      apply congrArg e
      apply LinearMap.ext
      intro v
      exact (Contragredient.iota_apply (K:=K) (L:=L) (M:=E) x φ v).symm }
  have hc (χ : H →ₗ[K] K) : weightCharacter (M:=D) χ = weightCharacter (M:=SimpleQuotient H Δ ν) χ := by
    let g := weightSpaceMap (f.restrictLie H) χ
    have hg : Function.Bijective g := ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      weightSpaceMap_surjective (FiniteRepresentation.weightSemisimple (M:=D) H) (f.restrictLie H) e.surjective χ⟩
    exact (LinearEquiv.ofBijective g hg).finrank_eq
  have h1 : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν (-(long • lam)) := by
    apply dual_weight_le H Δ lam ν hl
    rw [hc ν,simple_character_highest]
    exact one_ne_zero
  have h2 : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) (-(long • lam)) ν := by
    by_contra hn
    have hz := simple_character_eq_zero_of_not_le H Δ ν _ hn
    rw [← hc, simple_dual_character_extremal H Δ lam hl] at hz
    exact one_ne_zero hz
  have hν := weightLE_antisymm Δ.linearIndepOn_root h1 h2
  subst ν
  exact ⟨e⟩

end BGG.Verma.FiniteSimpleOrdinaryDual
