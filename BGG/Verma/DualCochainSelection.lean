import BGG.Verma.DualCochainCoefficients
import BGG.Weight.SelectedWeightComponents

/-! Weight selection in positive CE cochains into the full and restricted Verma duals. -/

noncomputable section

namespace BGG.Verma.DualCochainSelection

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CEAugmentation CEFreeSignedComparison WeightHomogeneous DualCochainCoefficients
open scoped ModuleCat.Algebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] DualCochainCoefficients.fullPositive DualCochainCoefficients.restrictedPositive
  DualCochainCoefficients.fullPositiveTower DualCochainCoefficients.restrictedPositiveTower
  DualCochainCoefficients.fullPositiveComm DualCochainCoefficients.restrictedPositiveComm
attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "A" n => (U₊ ⊗[K] (⋀[K]^n (nPos H Δ)))
local notation "B" n => (U₋ ⊗[K] (⋀[K]^n (nNeg H Δ)))
local notation "D" => Module.Dual K (Verma.Space H Δ μ)
local notation "Q" => Restricted H Δ μ
local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "π" => DualCochainCoefficients.projection H Δ μ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

/-- A selected cochain component is still linear over the positive enveloping algebra. -/
def selected (n : ℕ) (α : H →ₗ[K] K) (f : (A n) →ₗ[U₊] D) : (A n) →ₗ[U₊] Q := by
  let e := termEquiv H Δ n
  let hB := CENegativeCartan.chain_weightSemisimple H Δ n
  let F : (B n) →ₗ[K] D := (f.restrictScalars K).comp e.symm.toLinearMap
  let s := select hB (π) α F
  let g := s.comp e.toLinearMap
  apply envelopingMapOfIota g
  intro x v
  let b := (negativeRootBasis H Δ).map (θ).symm.toLinearEquiv
  let a : nPos H Δ →ₗ[K] ((A n) →ₗ[K] Q) :=
    (g.compRight K).comp (EnvelopingHomogeneous.generator (K := K) (L := nPos H Δ) (A n))
  let c : nPos H Δ →ₗ[K] ((A n) →ₗ[K] Q) :=
    { toFun := fun y => (EnvelopingHomogeneous.generator (K := K) (L := nPos H Δ) Q y).comp g
      map_add' := by intro y z; rw [map_add,LinearMap.add_comp]
      map_smul' := by intro r y; rw [map_smul,LinearMap.smul_comp]; rfl }
  have hg : a = c := by
    apply b.ext
    intro i
    let y := (θ).symm (negativeRootBasis H Δ i)
    let neg := EnvelopingHomogeneous.generator (K := K) (L := nNeg H Δ) (B n) (negativeRootBasis H Δ i)
    let full := EnvelopingHomogeneous.generator (K := K) (L := nPos H Δ) D y
    let res := EnvelopingHomogeneous.generator (K := K) (L := nPos H Δ) Q y
    have he (z : A n) : e (UniversalEnvelopingAlgebra.ι K y • z) =
        UniversalEnvelopingAlgebra.ι K (negativeRootBasis H Δ i) • e z := by
      rw [termEquiv_smul H Δ n,PBW.envelopingMap_iota]
      change UniversalEnvelopingAlgebra.ι K ((θ) ((θ).symm (negativeRootBasis H Δ i))) •
        e z = _
      rw [(θ).apply_symm_apply]
    have hf : F.comp neg = full.comp F := by
      apply LinearMap.ext
      intro z
      have hh := he (e.symm z)
      rw [e.apply_symm_apply] at hh
      change f (e.symm (UniversalEnvelopingAlgebra.ι K (negativeRootBasis H Δ i) • z)) =
        UniversalEnvelopingAlgebra.ι K y • f (e.symm z)
      rw [← hh,e.symm_apply_apply,f.map_smul]
    have hπ (χ : H →ₗ[K] K) :
        ((π) (negativeRootWeight H Δ i+χ)).comp full = res.comp ((π) χ) := by
      apply LinearMap.ext
      intro z
      exact projection_generator H Δ μ i χ z
    have hsel := select_intertwines hB (π) α (negativeRootWeight H Δ i) F neg full res
      (CENegativeCartan.generator_shifts H Δ n i) hf hπ
    apply LinearMap.ext
    intro z
    change s (e (UniversalEnvelopingAlgebra.ι K y • z)) =
      UniversalEnvelopingAlgebra.ι K y • s (e z)
    rw [he]
    exact LinearMap.congr_fun hsel (e z)
  exact LinearMap.congr_fun (LinearMap.congr_fun hg x) v

theorem selected_apply (n : ℕ) (α : H →ₗ[K] K) (f : (A n) →ₗ[U₊] D) (z : A n) :
    selected H Δ μ n α f z =
      select (CENegativeCartan.chain_weightSemisimple H Δ n) (π) α
        ((f.restrictScalars K).comp (termEquiv H Δ n).symm.toLinearMap) (termEquiv H Δ n z) := rfl

/-- The actual negative boundary is weight preserving for the chart used in selection. -/
private theorem boundary_shifts_zero (n : ℕ) :
    Shifts (0 : H →ₗ[K] K)
      (freeComplexD (K := K) (L := nNeg H Δ) n) := by
  intro χ v
  rw [zero_add,LieModule.mem_weightSpace]
  intro h
  change ⁅h,freeComplexD n v.val⁆ = χ h • freeComplexD n v.val
  rw [← CENegativeCartan.boundary_lie H Δ n h,
    (LieModule.mem_weightSpace χ v.val).mp v.property h,map_smul]

/-- Selection commutes with the actual free-complex coboundary given by precomposition. -/
theorem selected_boundary (n : ℕ) (α : H →ₗ[K] K) (f : (A n) →ₗ[U₊] D) :
    selected H Δ μ (n+1) α (f.comp (freeBoundaryU n)) =
      (selected H Δ μ n α f).comp (freeBoundaryU n) := by
  let e := termEquiv H Δ n
  let e' := termEquiv H Δ (n+1)
  let F : (B n) →ₗ[K] D := (f.restrictScalars K).comp e.symm.toLinearMap
  let d := freeComplexD (K := K) (L := nNeg H Δ) n
  let p := freeBoundaryU (K := K) (L := nPos H Δ) n
  have he (z : A (n+1)) : e (p z) = d (e' z) :=
    termEquiv_boundary H Δ n z
  have hF : ((f.comp p).restrictScalars K).comp e'.symm.toLinearMap = F.comp d := by
    apply LinearMap.ext
    intro z
    have h := he (e'.symm z)
    rw [e'.apply_symm_apply] at h
    change f (p (e'.symm z)) = f (e.symm (d z))
    rw [← h,e.symm_apply_apply]
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply,selected_apply,selected_apply]
  change select (CENegativeCartan.chain_weightSemisimple H Δ (n+1)) (π) α
      (((f.comp p).restrictScalars K).comp e'.symm.toLinearMap) (e' z) =
    select (CENegativeCartan.chain_weightSemisimple H Δ n) (π) α F (e (p z))
  rw [hF,select_precompose _ _ _ _ _ d (boundary_shifts_zero H Δ n),LinearMap.comp_apply,he]

end BGG.Verma.DualCochainSelection