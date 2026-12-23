import BGG.Jantzen.WeightFiltration
import BGG.Jantzen.DeformationNondegeneracy
import BGG.CategoryO.FiniteLengthTheorem

/-! The actual weightwise Jantzen sum and global finite termination. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsLocalRing IsDiscreteValuationRing
open scoped TensorProduct Classical
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ ν : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "κ" => ResidueField R
local notation "W" => weightSpace H Δ μ (localParameter K) ν
local notation "F" => BGG.Jantzen.filtration (N := Module.Dual R W)
  (weightAdjoint H Δ μ (localParameter K) ν) (localParameter K)

/-- Restriction from the actual residue field to K preserves dimension, because the residue field is K. -/
theorem finrank_residue_module (M : Type*) [AddCommGroup M] [Module κ M] [Module K M]
    [IsScalarTower K κ M] : finrank K M = finrank κ M := by
  have hk : finrank K κ = 1 := (residueEquiv K).toLinearEquiv.finrank_eq.trans (finrank_self K)
  have he := Module.finrank_mul_finrank K κ M
  simpa only [hk, one_mul] using he.symm

/-- The same residue-field dimension identity for a submodule with its actual restricted scalar action. -/
theorem finrank_residue_submodule {M : Type*} [AddCommGroup M] [Module κ M] [Module K M]
    [IsScalarTower K κ M] (P : Submodule κ M) :
    finrank K (P.restrictScalars K) = finrank κ P := by
  exact finrank_residue_module (K := K) P

/-- The actual comparison preserves the finite weight dimension, including the residue-field change. -/
theorem finrank_filtration_weight (i : ℕ) :
    finrank K (reducedWeightFiltration H Δ μ ν i) = finrank κ (F i) := by
  rw [← filtration_weight_comparison]
  rw [← (Submodule.equivMapOfInjective (residueWeightEquiv H Δ μ ν).toLinearMap
    (residueWeightEquiv H Δ μ ν).injective ((F i).restrictScalars K)).finrank_eq]
  generalize hP : F i = P
  exact finrank_residue_submodule (K := K) P

/-- The finite-weight adjoint matrix in the actual basis and its dual is the actual Gram matrix. -/
theorem weightAdjoint_matrix :
    LinearMap.toMatrix (weightBasis H Δ μ (localParameter K) ν)
      (weightBasis H Δ μ (localParameter K) ν).dualBasis
      (weightAdjoint H Δ μ (localParameter K) ν) = weightMatrix H Δ μ (localParameter K) ν := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Basis.dualBasis_repr, weightAdjoint, weightMatrix,
    LinearMap.BilinForm.toMatrix_apply]
  exact form_symmetric H Δ μ (localParameter K) _ _

/-- The genuine Verma weight filtration terminates and its dimensions sum to its actual Gram valuation. -/
theorem actual_weight_sum_det :
    ∃ bound : ℕ,
      (∀ i, bound ≤ i → reducedWeightFiltration H Δ μ ν (i + 1) = ⊥) ∧
      ((∑ i ∈ Finset.range bound, finrank K (reducedWeightFiltration H Δ μ ν (i + 1)) : ℕ) : ℕ∞) =
        addVal R (weightMatrix H Δ μ (localParameter K) ν).det := by
  obtain ⟨bound,hzero,hsum⟩ := BGG.Jantzen.filtration_sum_det
    (N := Module.Dual R W) (weightAdjoint H Δ μ (localParameter K) ν)
    (local_weightAdjoint_injective H Δ μ ν) (weightBasis H Δ μ (localParameter K) ν)
    (weightBasis H Δ μ (localParameter K) ν).dualBasis (localParameter K) (localParameter_irreducible K)
  refine ⟨bound,?_,?_⟩
  · intro i hi
    rw [← filtration_weight_comparison, hzero i hi]
    simp
  · simp_rw [finrank_filtration_weight]
    rw [weightAdjoint_matrix] at hsum
    exact hsum

/-- Finite length first stabilizes the whole descending chain; weightwise termination forces its stable term to vanish. -/
theorem reducedFiltration_eventually_bot :
    ∃ bound : ℕ, ∀ i, bound ≤ i → reducedFiltration H Δ μ i = ⊥ := by
  letI : IsArtinian (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp ((Verma.isInCategoryO H Δ μ).isFiniteLength H Δ)).2
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes
    (⟨reducedFiltration H Δ μ, reducedFiltration_antitone H Δ μ⟩ :
      ℕ →o (Submodule (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ))ᵒᵈ)
  change ∀ m, n ≤ m → reducedFiltration H Δ μ n = reducedFiltration H Δ μ m at hn
  have hz : reducedFiltration H Δ μ n = ⊥ := by
    by_contra hne
    let Q := reducedFiltration H Δ μ n
    letI : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hne
    letI := enveloping_isNoetherianRing (K := K) (L := L)
    obtain ⟨χ,v,hv,hhighest⟩ := ((Verma.isInCategoryO H Δ μ).submodule Q).exists_highestWeightVector H Δ
    have hw : (v : Verma.Space H Δ μ) ∈ LieModule.weightSpace (Verma.Space H Δ μ) (μ + (χ - μ)) := by
      rw [show μ + (χ-μ) = χ by abel, LieModule.mem_weightSpace]
      intro h
      change UniversalEnvelopingAlgebra.ι K (h:L) • (v : Verma.Space H Δ μ) = χ h • (v : Verma.Space H Δ μ)
      have he := congrArg Q.subtype (hhighest.2 h)
      simpa only [map_smul, LinearMap.map_smul_of_tower, Submodule.subtype_apply] using he
    obtain ⟨b,hb,hsum⟩ := actual_weight_sum_det H Δ μ (χ - μ)
    let j := max n b
    have hvj : (v : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ (j + 1) := by
      rw [← hn (j+1) (by dsimp [j]; omega)]
      exact v.property
    have hvw : (⟨v,hw⟩ : LieModule.weightSpace (Verma.Space H Δ μ) (μ + (χ-μ))) ∈
        reducedWeightFiltration H Δ μ (χ-μ) (j+1) := hvj
    rw [hb j (by exact le_max_right n b)] at hvw
    apply hv
    have hzv : (⟨v,hw⟩ : LieModule.weightSpace (Verma.Space H Δ μ) (μ + (χ-μ))) = 0 := by simpa using hvw
    apply Subtype.ext
    exact congrArg (fun z : LieModule.weightSpace (Verma.Space H Δ μ) (μ + (χ-μ)) =>
      (z : Verma.Space H Δ μ)) hzv
  refine ⟨n,fun i hi => ?_⟩
  exact (hn i hi).symm.trans hz

end BGG.Jantzen.Deformation


