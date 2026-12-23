import BGG.Verma.BorelInductionFiltration
import BGG.Lie.BorelExteriorWeights
import BGG.Enveloping.TensorAction

/-! Actual Verma flags of the induced exterior terms in the weak BGG construction. -/
noncomputable section
namespace BGG.Verma.WeakBGGTerms
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Lie.BorelExteriorWeights
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (n : ℕ)

/-- The genuine exterior power of the actual Borel quotient. -/
abbrev Fiber := ⋀[K]^n (BGG.Lie.BorelQuotient.Space H Δ)

local instance borelModule : Module (UniversalEnvelopingAlgebra K (bPos H Δ)) (Fiber H Δ n) :=
  envelopingModule (LieModule.toEnd K (bPos H Δ) (Fiber H Δ n))
local instance borelTower :
    IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) (Fiber H Δ n) :=
  envelopingModule_isScalarTower (LieModule.toEnd K (bPos H Δ) (Fiber H Δ n))
local instance borelComm :
    SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K (Fiber H Δ n) :=
  (envelopingModule_smulCommClass (LieModule.toEnd K (bPos H Δ) (Fiber H Δ n))).symm

/-- The induced module in degree n, over the full enveloping algebra. -/
abbrev Term := Induction.Space (V := Fiber H Δ n) (PBW.envelopingMap (bPos H Δ).incl)

/-- Restriction of the enveloping action has the exterior basis as an eigenbasis. -/
theorem cartanGenerator_basis (h : H) (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • exteriorBasis H Δ n s =
      exteriorWeight H Δ n s h • exteriorBasis H Δ n s := by
  change (envelopingModule (LieModule.toEnd K (bPos H Δ) (Fiber H Δ n))).smul _ _ = _
  rw [envelopingModule_ι_smul]
  exact lie_exteriorBasis H Δ n h s

/-- All vectors are spanned by ordinary Cartan weight vectors for the inducing action. -/
theorem fiber_hasWeights : BorelFlag.HasEnvelopingWeights H Δ (M := Fiber H Δ n) := by
  letI := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := Fiber H Δ n)
  letI := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := Fiber H Δ n)
  letI := LieRingModule.compLieHom (Fiber H Δ n) (BorelFlag.cartanInclusion H Δ)
  letI := LieModule.compLieHom (Fiber H Δ n) (BorelFlag.cartanInclusion H Δ)
  apply weightSemisimple_of_basis (M := Fiber H Δ n) (exteriorBasis H Δ n) (exteriorWeight H Δ n)
  intro s h
  exact cartanGenerator_basis H Δ n h s

/-- The inducing character equals the genuine Cartan weight-space dimension. -/
theorem fiber_character (μ : H →ₗ[K] K) :
    BorelFlag.cartanCharacter H Δ (Fiber H Δ n) μ =
      finrank K (LieModule.weightSpace (Fiber H Δ n) μ) := by
  rw [finrank_weightSpace]
  letI := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := Fiber H Δ n)
  letI := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := Fiber H Δ n)
  letI := LieRingModule.compLieHom (Fiber H Δ n) (BorelFlag.cartanInclusion H Δ)
  letI := LieModule.compLieHom (Fiber H Δ n) (BorelFlag.cartanInclusion H Δ)
  apply BGG.Lie.WeightBasisFiber.finrank_weightSpace (M := Fiber H Δ n) (exteriorBasis H Δ n)
    (fun s => exteriorWeight H Δ n s)
  exact cartanGenerator_basis H Δ n

/-- One actual flag simultaneously realizes the exterior character and all special multiplicities. -/
theorem exists_flag :
    ∃ F : BGG.StandardFiltration (A := UniversalEnvelopingAlgebra K L) (Verma.Space H Δ)
        (Term H Δ n),
      F.length = finrank K (Fiber H Δ n) ∧
      (∀ μ, F.multiplicity μ = finrank K (LieModule.weightSpace (Fiber H Δ n) μ)) ∧
      ∀ w : (rootSystem H).weylGroup,
        F.multiplicity (w • Center.rho H Δ - Center.rho H Δ) =
          if n = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
  obtain ⟨F, hlen, hm⟩ := exists_inducedVermaFiltration_with_multiplicities H Δ
    (fiber_hasWeights H Δ n)
  refine ⟨F, hlen, fun μ => (hm μ).trans (fiber_character H Δ n μ), ?_⟩
  intro w
  rw [hm, fiber_character, finrank_special_weightSpace]

end BGG.Verma.WeakBGGTerms