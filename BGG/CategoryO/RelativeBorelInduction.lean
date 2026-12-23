import BGG.CategoryO.RelativeAmbientRestriction
import BGG.Enveloping.NegativeCartan
import BGG.Verma.TensorInductionPBW

/-! Borel induction preserves actual ordinary Cartan weight decompositions. -/

noncomputable section

namespace BGG.RelativeBorelInduction

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel Enveloping.NegativeCartan BGG.PBW
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U⁻" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "Hᵇ" => cartan H Δ
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "W" => RelativeWeightModules.Category K L H
local notation "fᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "j" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "b" => rootPBWBasis H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- Actual Borel induction bundled as an ambient enveloping module. -/
def induceModule (X : ModuleCat.{u} Uᵇ) : ModuleCat.{u} U :=
  ModuleCat.of U (Induction.Space (V := X) (fᵇ))

/-- Ordinary scalar-linear coordinates of the induced module from triangular PBW. -/
def coordinates (X : ModuleCat.{u} Uᵇ) :
    induceModule H Δ X ≃ₗ[K] U⁻ ⊗[K] X :=
  Induction.borelPBWEquiv (V := X) H Δ

theorem coordinates_symm_tensor (X : ModuleCat.{u} Uᵇ) (c : U⁻) (v : X) :
    (coordinates H Δ X).symm (c ⊗ₜ[K] v) = Induction.tensor (fᵇ) ((j) c) v := rfl

/-- A homogeneous negative PBW word tensored with a Borel weight vector has the sum weight. -/
theorem tensor_weight (X : ModuleCat.{u} Uᵇ) (χ : Hᵇ →ₗ[K] K) (v : LieModule.weightSpace X χ)
    (a : OrderedWord (finrank K (nNeg H Δ))) :
    (coordinates H Δ X).symm ((b) a ⊗ₜ[K] v.val) ∈
      LieModule.weightSpace (induceModule H Δ X)
        (negativeWordWeight H Δ a.val + χ.comp (cartanEquiv H Δ).toLinearMap) := by
  rw [LieModule.mem_weightSpace]
  intro h
  let c := (b) a
  let z : U := UniversalEnvelopingAlgebra.ι K (h:L)
  let cartanGenerator : Uᵇ := UniversalEnvelopingAlgebra.ι K ((cartanEquiv H Δ h : Hᵇ) : bPos H Δ)
  let s := negativeWordWeight H Δ a.val h
  let t := χ (cartanEquiv H Δ h)
  let E := coordinates H Δ X
  have hc := inclusion_operator H Δ h c
  change (j) (operator H Δ h ((b) a)) = z*(j) c-(j) c*z at hc
  rw [operator_basis,map_smul] at hc
  have hz : (fᵇ) cartanGenerator = z := PBW.envelopingMap_iota _ _
  have he : z*(j) c = (j) (s • c)+(j) c*(fᵇ) cartanGenerator := by
    rw [map_smul,hz]
    exact sub_eq_iff_eq_add.mp hc.symm
  have hv : cartanGenerator • v.val = t • v.val :=
    (LieModule.mem_weightSpace χ v.val).mp v.property (cartanEquiv H Δ h)
  let A := Induction.tensor (fᵇ) ((j) c) v.val
  change z • E.symm (c ⊗ₜ[K] v.val) = (s+t) • E.symm (c ⊗ₜ[K] v.val)
  rw [coordinates_symm_tensor,Induction.smul_tensor,he]
  have hAdd : Induction.tensor (fᵇ) ((j) (s • c)+(j) c*(fᵇ) cartanGenerator) v.val =
      Induction.tensor (fᵇ) ((j) (s • c)) v.val +
        Induction.tensor (fᵇ) ((j) c*(fᵇ) cartanGenerator) v.val := by
    unfold Induction.tensor
    rw [TensorProduct.add_tmul,Submodule.Quotient.mk_add]
  rw [hAdd,Induction.tensor_balance,hv]
  have hLeft : Induction.tensor (fᵇ) ((j) (s • c)) v.val = s • A := by
    calc
      _ = E.symm ((s • c) ⊗ₜ[K] v.val) :=
        (coordinates_symm_tensor H Δ X (s • c) v.val).symm
      _ = E.symm (s • (c ⊗ₜ[K] v.val)) :=
        congrArg E.symm (TensorProduct.smul_tmul' s c v.val).symm
      _ = s • A := E.symm.map_smul s _
  have hRight : Induction.tensor (fᵇ) ((j) c) (t • v.val) = t • A := by
    calc
      _ = E.symm (c ⊗ₜ[K] (t • v.val)) :=
        (coordinates_symm_tensor H Δ X c (t • v.val)).symm
      _ = E.symm (t • (c ⊗ₜ[K] v.val)) :=
        congrArg E.symm (TensorProduct.tmul_smul t c v.val)
      _ = t • A := E.symm.map_smul t _
  rw [hLeft,hRight,add_smul]

/-- Actual Borel induction of a Cartan-weight representation is again a Cartan-weight representation. -/
theorem induced_weight_semisimple (X : Wᵇ) : WeightSemisimple K H (induceModule H Δ X.obj) := by
  let E := coordinates H Δ X.obj
  let S := ⨆ ξ : H →ₗ[K] K, (LieModule.weightSpace (induceModule H Δ X.obj) ξ).toSubmodule
  have hpart (a : OrderedWord (finrank K (nNeg H Δ))) (v : X.obj) :
      E.symm ((b) a ⊗ₜ[K] v) ∈ S := by
    let F : X.obj →ₗ[K] induceModule H Δ X.obj :=
      E.symm.toLinearMap.comp (TensorProduct.mk K U⁻ X.obj ((b) a))
    have hf : (⨆ χ : Hᵇ →ₗ[K] K, (LieModule.weightSpace X.obj χ).toSubmodule).map F ≤ S := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro χ
      rintro _ ⟨v,hv,rfl⟩
      exact Submodule.mem_iSup_of_mem _ (tensor_weight H Δ X.obj χ ⟨v,hv⟩ a)
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr X.property,Submodule.map_top] at hf
    exact hf ⟨v,rfl⟩
  have htensor (c : U⁻) (v : X.obj) : E.symm (c ⊗ₜ[K] v) ∈ S := by
    let F : U⁻ →ₗ[K] induceModule H Δ X.obj :=
      E.symm.toLinearMap.comp ((TensorProduct.mk K U⁻ X.obj).flip v)
    have hspan : Submodule.span K (Set.range (b)) ≤ S.comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact hpart a v
    rw [(b).span_eq] at hspan
    exact hspan (show c ∈ (⊤ : Submodule K U⁻) from trivial)
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  change S = ⊤
  apply top_unique
  intro m hm
  clear hm
  obtain ⟨z,rfl⟩ := E.symm.surjective m
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul c v => exact htensor c v
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy

/-- Induction on morphisms is the actual induced linear map on balanced tensors. -/
def induce : Wᵇ ⥤ W where
  obj X := ⟨induceModule H Δ X.obj,induced_weight_semisimple H Δ X⟩
  map g := ObjectProperty.homMk (ModuleCat.ofHom (Induction.map (fᵇ) g.hom.hom))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact Induction.map_id (V := X.obj) (fᵇ)
  map_comp g h := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact Induction.map_comp (fᵇ) g.hom.hom h.hom.hom

end BGG.RelativeBorelInduction

