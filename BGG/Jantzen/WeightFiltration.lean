import BGG.Jantzen.DeformationOrthogonality
import BGG.Jantzen.ResidueComparison

/-! The actual weight part of the reduced Jantzen filtration equals the intrinsic finite free filtration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ ν : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "κ" => ResidueField R
local notation "W" => weightSpace H Δ μ (localParameter K) ν
local notation "V" => LieModule.weightSpace (Verma.Space H Δ μ) (μ + ν)

/-- Evaluation in the finite weight PBW bases. -/
def weightEvaluate : W →ₛₗ[(localEval K).toRingHom] V :=
  (Verma.weightWordBasis H Δ μ ν).repr.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (localEval K).toRingHom.toSemilinearMap).comp
      (weightBasis H Δ μ (localParameter K) ν).repr.toLinearMap)

@[simp] theorem weightEvaluate_basis (w : WeightWords H Δ ν) :
    weightEvaluate H Δ μ ν (weightBasis H Δ μ (localParameter K) ν w) =
      Verma.weightWordBasis H Δ μ ν w := by
  simp [weightEvaluate]

/-- Finite-weight evaluation is the restriction of the actual induced-module evaluation. -/
@[simp] theorem weightEvaluate_coe (x : W) :
    (weightEvaluate H Δ μ ν x : Verma.Space H Δ μ) = localEvaluate H Δ μ x := by
  have he : (LieModule.weightSpace (Verma.Space H Δ μ) (μ + ν)).toSubmodule.subtype.comp
      (weightEvaluate H Δ μ ν) =
      (localEvaluateSemilinear H Δ μ).comp (weightSpace H Δ μ (localParameter K) ν).subtype := by
    apply (weightBasis H Δ μ (localParameter K) ν).ext
    intro w
    change (weightEvaluate H Δ μ ν (weightBasis H Δ μ (localParameter K) ν w) : Verma.Space H Δ μ) =
      localEvaluate H Δ μ (weightBasis H Δ μ (localParameter K) ν w)
    calc
      _ = (Verma.weightWordBasis H Δ μ ν w : Verma.Space H Δ μ) :=
        congrArg Subtype.val (weightEvaluate_basis H Δ μ ν w)
      _ = Verma.monomialBasis H Δ μ w.val := Verma.weightWordBasis_coe H Δ μ ν w
      _ = localEvaluate H Δ μ (weightBasis H Δ μ (localParameter K) ν w) := by
        rw [weightBasis_coe]
        exact (localEvaluate_monomial H Δ μ w.val).symm
  exact LinearMap.congr_fun he x

/-- Actual tensor reduction of the finite free weight lattice. -/
def residueWeightEquiv : (κ ⊗[R] W) ≃ₗ[K] V :=
  (((weightBasis H Δ μ (localParameter K) ν).baseChange κ).repr.restrictScalars K).trans
    ((Finsupp.mapRange.linearEquiv (residueEquiv K).toLinearEquiv).trans
      (Verma.weightWordBasis H Δ μ ν).repr.symm)

/-- The finite tensor comparison commutes with the actual weight evaluation. -/
@[simp] theorem residueWeightEquiv_reduce (x : W) :
    residueWeightEquiv H Δ μ ν (BGG.Jantzen.reduce x) = weightEvaluate H Δ μ ν x := by
  apply (Verma.weightWordBasis H Δ μ ν).repr.injective
  simp only [residueWeightEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    weightEvaluate, LinearMap.comp_apply, LinearEquiv.coe_coe]
  ext w
  simp [BGG.Jantzen.reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
    ResidueField.algebraMap_eq]

/-- The original PBW projection onto its actual Cartan weight space. -/
def originalWeightProjection : Verma.Space H Δ μ →ₗ[K] V :=
  (Verma.monomialBasis H Δ μ).constr K (fun w =>
    if h : negativeWordWeight H Δ w.val = ν then Verma.weightWordBasis H Δ μ ν ⟨w,h⟩ else 0)

@[simp] theorem originalWeightProjection_monomial
    (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    (originalWeightProjection H Δ μ ν (Verma.monomialBasis H Δ μ w) : Verma.Space H Δ μ) =
      if negativeWordWeight H Δ w.val = ν then Verma.monomialBasis H Δ μ w else 0 := by
  simp only [originalWeightProjection, Basis.constr_basis]
  split_ifs with h
  · exact Verma.weightWordBasis_coe H Δ μ ν ⟨w,h⟩
  · rfl

@[simp] theorem originalWeightProjection_self (z : V) : originalWeightProjection H Δ μ ν z = z := by
  have he : (originalWeightProjection H Δ μ ν).comp
      (LieModule.weightSpace (Verma.Space H Δ μ) (μ + ν)).toSubmodule.subtype = LinearMap.id := by
    apply (Verma.weightWordBasis H Δ μ ν).ext
    intro w
    apply Subtype.ext
    change (originalWeightProjection H Δ μ ν (Verma.weightWordBasis H Δ μ ν w) : Verma.Space H Δ μ) =
      (Verma.weightWordBasis H Δ μ ν w : Verma.Space H Δ μ)
    rw [Verma.weightWordBasis_coe H Δ μ ν w, originalWeightProjection_monomial]
    simp only [w.property, if_pos]
  exact LinearMap.congr_fun he z

/-- Actual specialization commutes with selecting one PBW weight. -/
theorem weightEvaluate_projection (x : LocalSpace H Δ μ) :
    weightEvaluate H Δ μ ν (weightProjection H Δ μ (localParameter K) ν x) =
      originalWeightProjection H Δ μ ν (localEvaluate H Δ μ x) := by
  have he : (weightEvaluate H Δ μ ν).comp (weightProjection H Δ μ (localParameter K) ν) =
      (originalWeightProjection H Δ μ ν).comp (localEvaluateSemilinear H Δ μ) := by
    apply (monomialBasis H Δ μ (localParameter K)).ext
    intro w
    apply Subtype.ext
    change (weightEvaluate H Δ μ ν (weightProjection H Δ μ (localParameter K) ν
      (monomialBasis H Δ μ (localParameter K) w)) : Verma.Space H Δ μ) =
      (originalWeightProjection H Δ μ ν
        (localEvaluate H Δ μ (monomialBasis H Δ μ (localParameter K) w)) : Verma.Space H Δ μ)
    rw [weightEvaluate_coe, weightProjection_monomial, localEvaluate_monomial,
      originalWeightProjection_monomial]
    split_ifs <;> simp only [localEvaluate_monomial, map_zero]
  exact LinearMap.congr_fun he x

/-- The actual reduced Jantzen submodule restricted to the original Verma weight space. -/
def reducedWeightFiltration (i : ℕ) : Submodule K V :=
  ((reducedFiltration H Δ μ i).restrictScalars K).comap
    (LieModule.weightSpace (Verma.Space H Δ μ) (μ + ν)).toSubmodule.subtype

local instance : RingHomSurjective (residue R) := ⟨residue_surjective⟩

/-- The intrinsic finite-free Jantzen filtration and the actual reduced Verma weight filtration coincide. -/
theorem filtration_weight_comparison (i : ℕ) :
    ((BGG.Jantzen.filtration (N := Module.Dual R W)
      (weightAdjoint H Δ μ (localParameter K) ν) (localParameter K) i).restrictScalars K).map
        (residueWeightEquiv H Δ μ ν).toLinearMap = reducedWeightFiltration H Δ μ ν i := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
    change (residueWeightEquiv H Δ μ ν (BGG.Jantzen.reduce x) : Verma.Space H Δ μ) ∈
      reducedFiltration H Δ μ i
    rw [residueWeightEquiv_reduce, weightEvaluate_coe]
    apply Submodule.mem_map.mpr
    exact ⟨x,(weight_mem_lattice_iff H Δ μ ν x i).mp hx,rfl⟩
  · intro hz
    obtain ⟨x,hx,hxz⟩ := Submodule.mem_map.mp hz
    refine ⟨BGG.Jantzen.reduce (weightProjection H Δ μ (localParameter K) ν x), ?_, ?_⟩
    · apply Submodule.mem_map.mpr
      exact ⟨_,weightProjection_mem_lattice H Δ μ ν i hx,rfl⟩
    · change residueWeightEquiv H Δ μ ν
        (BGG.Jantzen.reduce (weightProjection H Δ μ (localParameter K) ν x)) = z
      rw [residueWeightEquiv_reduce, weightEvaluate_projection, hxz]
      exact originalWeightProjection_self H Δ μ ν z

end BGG.Jantzen.Deformation
