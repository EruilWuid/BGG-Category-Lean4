import BGG.CategoryO.RelativeBorelFreeCE
import BGG.CategoryO.RelativeBorelLine
import BGG.Verma.DualCochainFiniteSupport

/-! The free relative Borel CE terms belong to the actual weight category. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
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
local notation "T" n => (U₋ ⊗[K] (⋀[K]^n (nNeg H Δ)))
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (RelativeBorel.cartan H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Bundle the free term with its shifted Borel action. -/
def moduleTerm (n : ℕ) : ModuleCat.{u} Uᵇ := by
  letI := termModule H Δ μ n
  exact ModuleCat.of Uᵇ (T n)

/-- The bundled term has the original field-vector-space structure on the free term. -/
def scalarEquiv (n : ℕ) : moduleTerm H Δ μ n ≃ₗ[K] (T n) where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    let A := representation H Δ μ n
    letI := termModule H Δ μ n
    letI : IsScalarTower K Uᵇ (T n) := envelopingModule_isScalarTower A
    let v : T n := z
    change algebraMap K Uᵇ r • v = r • v
    rw [algebraMap_smul]

/-- The actual Borel generator acts through the specified representation. -/
theorem scalarEquiv_iota (n : ℕ) (b : bPos H Δ) (z : moduleTerm H Δ μ n) :
    scalarEquiv H Δ μ n (UniversalEnvelopingAlgebra.ι K b • z) =
      representation H Δ μ n b (scalarEquiv H Δ μ n z) := by
  letI := termModule H Δ μ n
  let v : T n := z
  change UniversalEnvelopingAlgebra.ι K b • v = representation H Δ μ n b v
  exact envelopingModule_ι_smul (representation H Δ μ n) b v

/-- The ordinary negative chart weight chi becomes the Borel Cartan weight mu minus chi. -/
theorem weight_of_negative (n : ℕ) (χ : H →ₗ[K] K) (z : LieModule.weightSpace (T n) χ) :
    (scalarEquiv H Δ μ n).symm z.val ∈ LieModule.weightSpace (moduleTerm H Δ μ n)
      (RelativeBorel.restrictWeight H Δ (μ-χ)) := by
  rw [LieModule.mem_weightSpace]
  intro t
  let h := (RelativeBorel.cartanEquiv H Δ).symm t
  let e := scalarEquiv H Δ μ n
  apply e.injective
  rw [map_smul]
  change e (UniversalEnvelopingAlgebra.ι K t.val • e.symm z.val) = (μ-χ) h • e (e.symm z.val)
  rw [scalarEquiv_iota,e.apply_symm_apply]
  change borelOperator H Δ μ n (BorelFlag.cartanInclusion H Δ h) z.val = _
  rw [borelOperator_cartan,cartanOperator_apply,CENegativeCartan.operator_eq_lie,LieModule.toEnd_apply_apply]
  rw [(LieModule.mem_weightSpace χ z.val).mp z.property h,LinearMap.sub_apply,sub_smul]

/-- Each actual free term is a relative weight module. -/
theorem moduleTerm_property (n : ℕ) :
    RelativeWeightModules.property K (bPos H Δ) (RelativeBorel.cartan H Δ) (moduleTerm H Δ μ n) := by
  let X := moduleTerm H Δ μ n
  let f := (scalarEquiv H Δ μ n).symm.toLinearMap
  have hn := CENegativeCartan.chain_weightSemisimple H Δ n
  have hmap : (⨆ χ : H →ₗ[K] K, (LieModule.weightSpace (T n) χ).toSubmodule).map f ≤
      ⨆ ψ : RelativeBorel.cartan H Δ →ₗ[K] K, (LieModule.weightSpace X ψ).toSubmodule := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro χ
    rintro y ⟨z,hz,rfl⟩
    exact Submodule.mem_iSup_of_mem (RelativeBorel.restrictWeight H Δ (μ-χ)) (weight_of_negative H Δ μ n χ ⟨z,hz⟩)
  rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hn,Submodule.map_top,
    LinearMap.range_eq_top.mpr (scalarEquiv H Δ μ n).symm.surjective] at hmap
  exact LieSubmodule.iSup_toSubmodule_eq_top.mp (top_le_iff.mp hmap)

/-- The free term bundled in the relative Borel category. -/
def term (n : ℕ) : W := ⟨moduleTerm H Δ μ n,moduleTerm_property H Δ μ n⟩

/-- The free boundary is a morphism of relative Borel modules. -/
def boundary (n : ℕ) : term H Δ μ (n+1) ⟶ term H Δ μ n := by
  let e := scalarEquiv H Δ μ n
  let e' := scalarEquiv H Δ μ (n+1)
  let d : moduleTerm H Δ μ (n+1) →ₗ[K] moduleTerm H Δ μ n :=
    e.symm.toLinearMap.comp ((freeComplexD (K := K) (L := nNeg H Δ) n).comp e'.toLinearMap)
  let d' : moduleTerm H Δ μ (n+1) →ₗ[Uᵇ] moduleTerm H Δ μ n := envelopingMapOfIota d (by
    intro b z
    letI : Module Uᵇ (T n) := termModule H Δ μ n
    letI : Module Uᵇ (T (n+1)) := termModule H Δ μ (n+1)
    apply e.injective
    change e (e.symm (freeComplexD n (e' (UniversalEnvelopingAlgebra.ι K b • z)))) =
      e (UniversalEnvelopingAlgebra.ι K b • e.symm (freeComplexD n (e' z)))
    rw [e.apply_symm_apply,scalarEquiv_iota,scalarEquiv_iota,e.apply_symm_apply]
    exact boundary_operator H Δ μ n b (e' z))
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := moduleTerm H Δ μ (n+1))
    (Y := moduleTerm H Δ μ n) d')

end BGG.RelativeBorelFreeCE