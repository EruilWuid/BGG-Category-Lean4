import BGG.CategoryO.RelativeBorelCEGenerators
import BGG.Lie.CENegativeWeightedAugmentation

/-! The actual relative Borel CE terms augment exactly to the one-dimensional weight. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation RelativeBorel
open scoped ModuleCat.Algebra TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule
attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- The ordinary free augmentation is equivariant for the Borel weight line. -/
def augmentation : term H Δ μ 0 ⟶ line H Δ μ := by
  let s := scalarEquiv H Δ μ 0
  let t := lineScalars H Δ μ
  letI : IsScalarTower K U₋ K := IsScalarTower.of_algebraMap_smul (fun r x => by
    change (Center.augmentation : U₋ →ₐ[K] K) (algebraMap K U₋ r) * x = r*x
    rw [AlgHom.commutes]
    rfl)
  let q := (freeAugmentation (K := K) (L := nNeg H Δ)).restrictScalars K
  let f : moduleTerm H Δ μ 0 →ₗ[K] lineModule H Δ μ :=
    t.symm.toLinearMap.comp (q.comp s.toLinearMap)
  let g := of_generators H Δ f (by
    intro h z
    apply t.injective
    have hc : Verma.borelCharacter H Δ μ (BorelFlag.cartanInclusion H Δ h) = μ h :=
      Lie.Triangular.borelCharacter_cartan (generatorBasis H Δ) μ h
    have hz : q (CENegativeCartan.operator H Δ 0 h (s z)) = 0 :=
      CENegativeCartan.freeAugmentation_operator H Δ h (s z)
    change t (t.symm (q (s (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • z)))) =
      t (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • f z)
    rw [t.apply_symm_apply,scalarEquiv_cartan,cartanOperator_apply,map_sub,map_smul,hz,sub_zero]
    change μ h • q (s z) =
      (show K from UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • f z)
    rw [line_iota,hc]
    change μ h * q (s z) = μ h * t (t.symm (q (s z)))
    rw [t.apply_symm_apply]) (by
    intro x z
    apply t.injective
    have hx : Verma.borelCharacter H Δ μ (BorelFlag.positiveInclusion H Δ x) = 0 :=
      Lie.Triangular.borelCharacter_positive (generatorBasis H Δ) μ x
    change t (t.symm (q (s (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • z)))) =
      t (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • f z)
    rw [t.apply_symm_apply,scalarEquiv_positive]
    change freeAugmentation (UniversalEnvelopingAlgebra.ι K ((θ) x) • s z) =
      (show K from UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • f z)
    rw [LinearMap.map_smul,line_iota,hx,zero_mul]
    change (Center.augmentation : U₋ →ₐ[K] K) (UniversalEnvelopingAlgebra.ι K ((θ) x)) *
      freeAugmentation (s z) = 0
    rw [Center.augmentation_iota,zero_mul])
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := moduleTerm H Δ μ 0) (Y := lineModule H Δ μ) g)

/-- The actual free terms are exact at every positive degree. -/
theorem boundary_exact (n : ℕ) :
    Function.Exact (boundary H Δ μ (n+1)).hom.hom (boundary H Δ μ n).hom.hom := by
  change Function.Exact (freeBoundaryU (K := K) (L := nNeg H Δ) (n+1))
    (freeBoundaryU (K := K) (L := nNeg H Δ) n)
  exact CEFreeExactness.freeBoundaryU_exact (Module.finBasis K (nNeg H Δ)) n

/-- The free augmentation is exact at the degree-zero term. -/
theorem augmentation_exact :
    Function.Exact (boundary H Δ μ 0).hom.hom (augmentation H Δ μ).hom.hom := by
  change Function.Exact (freeBoundaryU (K := K) (L := nNeg H Δ) 0)
    (freeAugmentation (K := K) (L := nNeg H Δ))
  exact freeAugmentation_exact

/-- The degree-zero augmentation maps onto the actual weight line. -/
theorem augmentation_surjective : Function.Surjective (augmentation H Δ μ).hom.hom := by
  change Function.Surjective (freeAugmentation (K := K) (L := nNeg H Δ))
  exact freeAugmentation_surjective

end BGG.RelativeBorelFreeCE