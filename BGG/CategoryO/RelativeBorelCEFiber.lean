import BGG.CategoryO.RelativeBorelCEGenerators

/-! The relative Borel free terms represent the families of their generator weight spaces. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel CEFreeCochains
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
local notation "V" n => (⋀[K]^n (nNeg H Δ))
local notation "T" n => (U₋ ⊗[K] (V n))
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (RelativeBorel.cartan H Δ)
local notation "Idx" n => Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

/-- The weight spaces that contain the values on the free generators. -/
abbrev fiber (n : ℕ) (X : W) (i : Idx n) :=
  LieModule.weightSpace X.obj (restrictWeight H Δ (μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)))

/-- Every Borel map supplies a value of the required weight for each generator. -/
def evaluate (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) (i : Idx n) : fiber H Δ μ n X i :=
  ⟨f.hom.hom (generator H Δ μ n i),
    map_weightSpace_le ((envelopingLinearMapToLie f.hom.hom).restrictLie (RelativeBorel.cartan H Δ))
      (restrictWeight H Δ (μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i))) (LieSubmodule.mem_map_of_mem (generator_weight H Δ μ n i))⟩

/-- Extend an indicated weight-vector family through the ordinary negative free term. -/
def scalarMap (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i) : (T n) →ₗ[K] X.obj :=
  (negativeRestrictionScalars H Δ X.obj).toLinearMap.comp
    ((extend (K := K) (L := nNeg H Δ) (((negativeRootBasis H Δ).exteriorPower n).constr K
      (fun i => (negativeRestrictionScalars H Δ X.obj).symm (v i).val))).restrictScalars K)

theorem scalarMap_tmul_basis (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i)
    (a : U₋) (i : Idx n) :
    scalarMap H Δ μ n X v (a ⊗ₜ[K] (((negativeRootBasis H Δ).exteriorPower n) i)) =
      negativeEnvelopingMap H Δ a • (v i).val := by
  let b := (negativeRootBasis H Δ).exteriorPower n
  let e := negativeRestrictionScalars H Δ X.obj
  change e (extend (K := K) (L := nNeg H Δ) (b.constr K (fun j => e.symm (v j).val)) (a ⊗ₜ[K] b i)) = _
  rw [extend_tmul,Module.Basis.constr_basis]
  rfl

theorem scalarMap_negative (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i)
    (a : U₋) (z : T n) :
    scalarMap H Δ μ n X v (a • z) =
      negativeEnvelopingMap H Δ a • scalarMap H Δ μ n X v z := by
  let e := negativeRestrictionScalars H Δ X.obj
  let b := (negativeRootBasis H Δ).exteriorPower n
  let g := extend (K := K) (L := nNeg H Δ) (b.constr K (fun i => e.symm (v i).val))
  change e (g (a • z)) = _
  rw [g.map_smul]
  rfl

/-- The extension commutes with the Cartan action because the generator values have the chosen weights. -/
theorem scalarMap_cartan (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i)
    (h : H) (z : T n) :
    scalarMap H Δ μ n X v (cartanOperator H Δ μ n h z) =
      UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • scalarMap H Δ μ n X v z := by
  let q := scalarMap H Δ μ n X v
  let c := UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h)
  let b := (negativeRootBasis H Δ).exteriorPower n
  let F := q.comp (cartanOperator H Δ μ n h)
  let G := (Algebra.lsmul K K (A := Uᵇ) X.obj c).comp q
  have hFG : F = G := by
    apply TensorProduct.ext'
    intro a w
    let t := TensorProduct.mk K U₋ (V n) a
    have he : F.comp t = G.comp t := by
      apply b.ext
      intro i
      let D := Enveloping.NegativeCartan.operator H Δ h a
      let g := negativeEnvelopingMap H Δ
      have hw : c • (v i).val = (μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)) h • (v i).val := by
        have hh := (LieModule.mem_weightSpace (restrictWeight H Δ (μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i))) (v i).val).mp
          (v i).property (cartanEquiv H Δ h)
        change c • (v i).val = (μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)) ((cartanEquiv H Δ).symm (cartanEquiv H Δ h)) • (v i).val at hh
        rw [(cartanEquiv H Δ).symm_apply_apply] at hh
        exact hh
      have hwedge : ExteriorPowerAction.induced n (CENegativeCartan.nilradicalOperator H Δ h) (b i) =
          (Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i) h • b i := by
        let r := negativeRootBasis H Δ
        have hroot (j) : ⁅h,r j⁆ = negativeRootWeight H Δ j h • r j :=
          Subtype.ext (lie_negativeRootBasis H Δ h j)
        change ⁅h,b i⁆ = _
        simpa only [Verma.DualCochainFiniteSupport.exteriorBasisWeight,LinearMap.sum_apply] using
          ExteriorPowerAction.lie_exteriorBasis r n h (fun j => negativeRootWeight H Δ j h) hroot i
      have hd : CENegativeCartan.operator H Δ n h (a ⊗ₜ[K] b i) =
          D ⊗ₜ[K] b i + (Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i) h • (a ⊗ₜ[K] b i) := by
        simp only [CENegativeCartan.operator,LinearMap.add_apply,TensorProduct.map_tmul,
          LinearMap.id_apply,hwedge,TensorProduct.tmul_smul]
        rfl
      have hmul := cartan_commutator H Δ h a
      change c*g a-g a*c = -g D at hmul
      have hcg : c*g a = -g D+g a*c := sub_eq_iff_eq_add.mp hmul
      change q (cartanOperator H Δ μ n h (a ⊗ₜ[K] b i)) = c • q (a ⊗ₜ[K] b i)
      rw [cartanOperator_apply,hd]
      have ha : q (a ⊗ₜ[K] b i) = g a • (v i).val := scalarMap_tmul_basis H Δ μ n X v a i
      have hD : q (D ⊗ₜ[K] b i) = g D • (v i).val := scalarMap_tmul_basis H Δ μ n X v D i
      simp only [map_sub,map_add,map_smul,ha,hD]
      rw [← mul_smul c (g a) (v i).val,hcg,add_smul,neg_smul,mul_smul,hw,
        smul_comm (g a) ((μ-(Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)) h),LinearMap.sub_apply,sub_smul]
      abel
    exact LinearMap.congr_fun he w
  exact LinearMap.congr_fun hFG z

/-- A family of generator weight vectors produces an actual Borel morphism. -/
def fromFiber (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i) : term H Δ μ n ⟶ X := by
  let s := scalarEquiv H Δ μ n
  let q := scalarMap H Δ μ n X v
  let f : moduleTerm H Δ μ n →ₗ[K] X.obj := q.comp s.toLinearMap
  let g := of_generators H Δ f (by
    intro h z
    change q (s (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h) • z)) = _
    rw [scalarEquiv_cartan,scalarMap_cartan]
    rfl) (by
    intro x z
    change q (s (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • z)) = _
    rw [scalarEquiv_positive,scalarMap_negative,negativeEnvelopingMap_iota,(θ).symm_apply_apply]
    rfl)
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := moduleTerm H Δ μ n) (Y := X.obj) g)

/-- Evaluating the extended morphism returns each original generator value. -/
theorem fromFiber_generator (n : ℕ) (X : W) (v : ∀ i : Idx n, fiber H Δ μ n X i) (i : Idx n) :
    (fromFiber H Δ μ n X v).hom.hom (generator H Δ μ n i) = (v i).val := by
  let s := scalarEquiv H Δ μ n
  let w := ((negativeRootBasis H Δ).exteriorPower n) i
  change scalarMap H Δ μ n X v (s (s.symm ((1 : U₋) ⊗ₜ[K] w))) = _
  rw [s.apply_symm_apply,scalarMap_tmul_basis,map_one,one_smul]

end BGG.RelativeBorelFreeCE