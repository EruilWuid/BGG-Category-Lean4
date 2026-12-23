import BGG.CategoryO.HighestWeight
import BGG.Verma.Irreducible
import BGG.Verma.InCategoryO
import BGG.Verma.Support
import BGG.CategoryO.WeightExact

/-! Simple objects of category O are the irreducible highest-weight quotients. -/
noncomputable section
namespace BGG
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The irreducible highest-weight quotient is itself an object of category O. -/
theorem Verma.simpleQuotient_isInCategoryO (μ : H →ₗ[K] K) :
    IsInCategoryO K L H (nPos H Δ) (Verma.SimpleQuotient H Δ μ) :=
  (Verma.isInCategoryO H Δ μ).quotient (Verma.maximalSubmodule H Δ μ)

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [IsSimpleModule (UniversalEnvelopingAlgebra K L) M]

/-- Every simple object of category O is isomorphic to an actual irreducible Verma quotient. -/
theorem IsInCategoryO.exists_simpleQuotient_equiv
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ μ : H →ₗ[K] K, Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ μ) := by
  let := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K L) M
  obtain ⟨μ, v, hv, hhighest⟩ := hO.exists_highestWeightVector H Δ
  let f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M :=
    HighestWeightQuotient.lift H (nPos H Δ) μ hhighest
  have hfgen : f (Verma.generator H Δ μ) = v := HighestWeightQuotient.lift_generator _ _ _ _
  have hf : Function.Surjective f := LinearMap.surjective_of_ne_zero (by
    intro hz
    apply hv
    rw [← hfgen, hz, LinearMap.zero_apply])
  let e := f.quotKerEquivOfSurjective hf
  have hk : IsCoatom f.ker := isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
  obtain ⟨Q, hQ, huniq⟩ := Verma.existsUnique_maximal H Δ μ
  have hker : f.ker = Verma.maximalSubmodule H Δ μ :=
    (huniq f.ker hk).trans (huniq _ (Verma.maximalSubmodule_isCoatom H Δ μ)).symm
  refine ⟨μ, ?_⟩
  change Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L] (Verma.Space H Δ μ ⧸ Verma.maximalSubmodule H Δ μ))
  rw [← hker]
  exact ⟨e.symm⟩

/-- Weights in any quotient of a Verma module remain below its highest weight. -/
theorem Verma.weight_le_highest_of_surjective {P : Type*} [AddCommGroup P] [Module K P]
    [Module (UniversalEnvelopingAlgebra K L) P]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]
    (μ : H →ₗ[K] K) (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] P)
    (hf : Function.Surjective f) {χ : H →ₗ[K] K} {v : P}
    (hv : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h : L) • v = χ h • v) (hn : v ≠ 0) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) χ μ := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := Verma.Space H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := Verma.Space H Δ μ)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := P)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := P)
  let g := (envelopingLinearMapToLie f).restrictLie H
  have hw : v ∈ LieModule.weightSpace P χ := (LieModule.mem_weightSpace χ v).mpr hv
  obtain ⟨w, hw, hfw⟩ := exists_weight_preimage (Verma.weightSemisimple H Δ μ) g hf χ hw
  exact Verma.weight_le_highest H Δ μ hw (by
    intro hz
    apply hn
    rw [← hfw, hz, map_zero])

/-- The distinguished highest-weight vector in the irreducible quotient. -/
def Verma.simpleGenerator (μ : H →ₗ[K] K) : Verma.SimpleQuotient H Δ μ :=
  (Verma.maximalSubmodule H Δ μ).mkQ (Verma.generator H Δ μ)

theorem Verma.simpleGenerator_ne_zero (μ : H →ₗ[K] K) : Verma.simpleGenerator H Δ μ ≠ 0 := by
  intro hz
  have hmem : Verma.generator H Δ μ ∈ Verma.maximalSubmodule H Δ μ :=
    (Submodule.Quotient.mk_eq_zero (Verma.maximalSubmodule H Δ μ)).mp hz
  have htop : Verma.maximalSubmodule H Δ μ = ⊤ := by
    apply top_unique
    rw [← HighestWeightQuotient.cyclic H (nPos H Δ) μ]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact (Verma.maximalSubmodule_isCoatom H Δ μ).ne_top htop

theorem Verma.simpleGenerator_weight (μ : H →ₗ[K] K) (h : H) :
    UniversalEnvelopingAlgebra.ι K (h : L) • Verma.simpleGenerator H Δ μ =
      μ h • Verma.simpleGenerator H Δ μ := by
  change UniversalEnvelopingAlgebra.ι K (h : L) •
    (Verma.maximalSubmodule H Δ μ).mkQ (Verma.generator H Δ μ) = _
  rw [← map_smul, HighestWeightQuotient.cartan_generator]
  exact ((Verma.maximalSubmodule H Δ μ).mkQ.restrictScalars K).map_smul _ _

/-- The highest weight uniquely determines the isomorphism class of an irreducible Verma quotient. -/
theorem Verma.simpleQuotient_equiv_iff (μ ν : H →ₗ[K] K) :
    Nonempty (Verma.SimpleQuotient H Δ μ ≃ₗ[UniversalEnvelopingAlgebra K L]
      Verma.SimpleQuotient H Δ ν) ↔ μ = ν := by
  constructor
  · rintro ⟨e⟩
    have hνμ := Verma.weight_le_highest_of_surjective H Δ μ
      (e.toLinearMap.comp (Verma.maximalSubmodule H Δ μ).mkQ)
      (e.surjective.comp (Verma.maximalSubmodule H Δ μ).mkQ_surjective)
      (Verma.simpleGenerator_weight H Δ ν) (Verma.simpleGenerator_ne_zero H Δ ν)
    have hμν := Verma.weight_le_highest_of_surjective H Δ ν
      (e.symm.toLinearMap.comp (Verma.maximalSubmodule H Δ ν).mkQ)
      (e.symm.surjective.comp (Verma.maximalSubmodule H Δ ν).mkQ_surjective)
      (Verma.simpleGenerator_weight H Δ μ) (Verma.simpleGenerator_ne_zero H Δ μ)
    exact weightLE_antisymm Δ.linearIndepOn_root hμν hνμ
  · rintro rfl
    exact ⟨LinearEquiv.refl _ _⟩

/-- Simple objects of category O are classified by a unique highest weight. -/
theorem IsInCategoryO.existsUnique_simpleQuotient_equiv
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ∃! μ : H →ₗ[K] K, Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ μ) := by
  obtain ⟨μ, ⟨e⟩⟩ := hO.exists_simpleQuotient_equiv H Δ
  refine ⟨μ, ⟨e⟩, ?_⟩
  rintro ν ⟨f⟩
  exact (Verma.simpleQuotient_equiv_iff H Δ ν μ).mp ⟨f.symm.trans e⟩

end BGG


