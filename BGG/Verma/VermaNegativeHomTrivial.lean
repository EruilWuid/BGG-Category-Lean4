import BGG.Verma.Hom
import BGG.Verma.TensorIdentityEnveloping
import BGG.Lie.CEFreeAugmented

noncomputable section
namespace BGG.Verma.NegativeHomTrivial
open BGG.Lie.RootTriangular LieAlgebra.IsKilling Module
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "ε" => (Center.augmentation : UN →ₐ[K] K)

local instance negativeModule (ν : H →ₗ[K] K) : Module UN (Space H Δ ν) :=
  TensorIdentity.restrictedModule (E := Space H Δ ν) (nNeg H Δ).incl

local instance trivialComm : SMulCommClass UN K K where
  smul_comm a c z := by change ε a * (c * z) = c * (ε a * z); ring

def coefficient (ν : H →ₗ[K] K) : Space H Δ ν →ₗ[UN] K where
  toFun v := ε (pbwEquiv H Δ ν v)
  map_add' := by simp
  map_smul' a v := by
    change ε (pbwEquiv H Δ ν (PBW.envelopingMap (nNeg H Δ).incl a • v)) = ε a * _
    rw [pbwEquiv_negative_smul, map_mul]

theorem apply_eq (ν : H →ₗ[K] K) (f : Space H Δ ν →ₗ[UN] K) (v : Space H Δ ν) :
    f v = coefficient H Δ ν v * f (generator H Δ ν) := by
  have hv : (pbwEquiv H Δ ν v) • generator H Δ ν = v := by
    change PBW.envelopingMap (nNeg H Δ).incl (pbwEquiv H Δ ν v) • generator H Δ ν = v
    rw [← pbwEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  exact (congrArg f hv.symm).trans (f.map_smul _ _)

def evaluationEquiv (ν : H →ₗ[K] K) : (Space H Δ ν →ₗ[UN] K) ≃ₗ[K] K :=
  LinearEquiv.ofBijective
    { toFun := fun f => f (generator H Δ ν)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun f g h => LinearMap.ext fun v => (apply_eq H Δ ν f v).trans
        ((congrArg (coefficient H Δ ν v * ·) h).trans (apply_eq H Δ ν g v).symm),
      fun c => ⟨c • coefficient H Δ ν, by
        change c * ε (pbwEquiv H Δ ν (generator H Δ ν)) = c
        simp⟩⟩

theorem hom_finrank (ν : H →ₗ[K] K) : finrank K (Space H Δ ν →ₗ[UN] K) = 1 := by
  rw [(evaluationEquiv H Δ ν).finrank_eq, Module.finrank_self]

theorem coefficient_generatorImage {μ ν : H →ₗ[K] K} (hne : μ ≠ ν)
    (g : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ ν) :
    coefficient H Δ ν (g (generator H Δ μ)) = 0 := by
  let c := (Center.augmentation : UN →ₐ[K] K).toLinearMap.comp (pbwEquiv H Δ ν).toLinearMap
  have hm : g (generator H Δ μ) ∈ LieModule.weightSpace (Space H Δ ν) μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • g (generator H Δ μ) = _
    rw [← map_smul, HighestWeightQuotient.cartan_generator]
    exact (g.restrictScalars K).map_smul _ _
  change g (generator H Δ μ) ∈ (LieModule.weightSpace (Space H Δ ν) μ).toSubmodule at hm
  rw [weightSpace_eq_span_basis (monomialBasis H Δ ν) (monomialWeight H Δ ν)
    (monomialBasis_weight H Δ ν)] at hm
  apply (show _ ≤ LinearMap.ker c from Submodule.span_le.mpr ?_) hm
  rintro _ ⟨w,hw,rfl⟩
  change monomialWeight H Δ ν w = μ at hw
  have hn : w.val ≠ [] := by
    intro h
    apply hne
    simpa [monomialWeight, negativeWordWeight, h] using hw.symm
  obtain ⟨i,l,hl⟩ := List.exists_cons_of_ne_nil hn
  change ε (pbwEquiv H Δ ν (monomialBasis H Δ ν w)) = 0
  rw [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, PBW.orderedMonomialBasis_apply,
    hl, PBW.word_cons, map_mul, Center.augmentation_iota, zero_mul]

theorem precomposition_zero {μ ν : H →ₗ[K] K} (hne : μ ≠ ν)
    (g : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ ν)
    (f : Space H Δ ν →ₗ[UN] K) (v : Space H Δ μ) : f (g v) = 0 := by
  rw [apply_eq H Δ ν f]
  change ε (pbwEquiv H Δ ν (g v)) * _ = 0
  rw [pbwEquiv_hom, map_mul]
  have h := coefficient_generatorImage H Δ hne g
  change ε (pbwEquiv H Δ ν (g (generator H Δ μ))) = 0 at h
  rw [h, mul_zero, zero_mul]

end BGG.Verma.NegativeHomTrivial
