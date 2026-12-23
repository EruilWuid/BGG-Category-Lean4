import BGG.CategoryO.RelativeBorelCETerms
import BGG.CategoryO.RelativeBorelNegativeAction

/-! Field-linear maps and generators for the actual free relative Borel terms. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule
attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

/-- A linear map intertwining the Cartan and positive generators is Borel-equivariant. -/
def of_generators {X Y : ModuleCat.{u} Uᵇ} (f : X →ₗ[K] Y)
    (hc : ∀ h : H, ∀ x : X, f (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • x) =
      UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • f x)
    (hn : ∀ b : nPos H Δ, ∀ x : X,
      f (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ b) • x) =
        UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ b) • f x) :
    X →ₗ[Uᵇ] Y :=
  envelopingMapOfIota f (by
    intro b x
    obtain ⟨⟨h,z⟩,rfl⟩ := (decomposition H Δ).surjective b
    simp only [decomposition_apply,map_add,add_smul,hc,hn])

/-- Cartan generator action in the scalar chart. -/
theorem scalarEquiv_cartan (n : ℕ) (h : H) (z : moduleTerm H Δ μ n) :
    scalarEquiv H Δ μ n (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • z) =
      cartanOperator H Δ μ n h (scalarEquiv H Δ μ n z) := by
  rw [scalarEquiv_iota]
  change borelOperator H Δ μ n (BorelFlag.cartanInclusion H Δ h) _ = _
  rw [borelOperator_cartan]

/-- Positive generator action in the scalar chart is ordinary negative left multiplication. -/
theorem scalarEquiv_positive (n : ℕ) (x : nPos H Δ) (z : moduleTerm H Δ μ n) :
    scalarEquiv H Δ μ n (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • z) =
      UniversalEnvelopingAlgebra.ι K ((θ) x) • scalarEquiv H Δ μ n z := by
  rw [scalarEquiv_iota]
  change borelOperator H Δ μ n (BorelFlag.positiveInclusion H Δ x) _ = _
  rw [borelOperator_nilradical,nilradicalHom_apply]

/-- Restricting the free term back to the negative enveloping algebra recovers its free action. -/
theorem scalarEquiv_negative (n : ℕ) (a : U₋) (z : moduleTerm H Δ μ n) :
    scalarEquiv H Δ μ n (negativeEnvelopingMap H Δ a • z) = a • scalarEquiv H Δ μ n z := by
  induction a using BGG.enveloping_induction generalizing z with
  | hscalar r =>
    rw [AlgHom.commutes,algebraMap_smul,algebraMap_smul,map_smul]
  | hlie x =>
    rw [negativeEnvelopingMap_iota,scalarEquiv_positive,(θ).apply_symm_apply]
  | hadd a b ha hb => rw [map_add,add_smul,map_add,ha,hb,add_smul]
  | hmul a b ha hb => rw [map_mul,mul_smul,ha,hb,mul_smul]

/-- The basis-indexed free generator in the relative term is the unit tensored with the negative wedge. -/
def generator (n : ℕ) (i : Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n) :
    moduleTerm H Δ μ n :=
  (scalarEquiv H Δ μ n).symm ((1 : U₋) ⊗ₜ[K] ((negativeRootBasis H Δ).exteriorPower n) i)

/-- The generator has the shifted Borel weight of its wedge basis index. -/
theorem generator_weight (n : ℕ) (i : Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n) :
    generator H Δ μ n i ∈ LieModule.weightSpace (moduleTerm H Δ μ n)
      (restrictWeight H Δ (μ-Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)) :=
  weight_of_negative H Δ μ n _
    ⟨_,Verma.DualCochainFiniteSupport.negativeGenerator_weight H Δ n i⟩

end BGG.RelativeBorelFreeCE