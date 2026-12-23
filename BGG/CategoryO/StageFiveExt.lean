import BGG.CategoryO.NativeHighestExtensions
import BGG.CategoryO.SimpleExtHom
import BGG.CategoryO.ProjectiveEnoughInjectives
import BGG.Lie.ChevalleyExistence

/-! Concrete native Ext groups: all infrastructure is supplied by proved O theorems. -/
noncomputable section
namespace BGG.StageFiveExt
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
abbrev O := CategoryO.{u,u,u} K L H (nPos H Δ)
local instance enoughProjectives : EnoughProjectives (O H Δ) := CategoryO.enoughProjectives H Δ
local instance hasExt : HasExt.{u} (O H Δ) := hasExt_of_enoughProjectives.{u} (O H Δ)

/-- The native Ext-one space, with its smallness instance proved rather than assumed. -/
abbrev ExtOne (X Y : O H Δ) := Ext X Y 1

theorem verma_self_subsingleton (μ : H →ₗ[K] K) :
    Subsingleton (ExtOne H Δ (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.vermaObj H Δ μ)) :=
  HighestWeightExt.verma_self_subsingleton H Δ μ

theorem simple_self_subsingleton (μ : H →ₗ[K] K) :
    Subsingleton (ExtOne H Δ (NativeVermaExtensions.simpleObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ μ)) :=
  SimpleSelfExt.simple_self_subsingleton H Δ μ

theorem verma_simple_subsingleton (μ ν : H →ₗ[K] K)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Subsingleton (ExtOne H Δ (NativeVermaExtensions.vermaObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ ν)) :=
  SimpleExtHom.verma_simple_ext_subsingleton_of_not_lt H Δ μ ν hnot

theorem verma_dualVerma_subsingleton (μ ν : H →ₗ[K] K) :
    Subsingleton (ExtOne H Δ (NativeVermaExtensions.vermaObj H Δ μ)
      (HighestWeightDuality.dualVermaObj H Δ (Chevalley.rootAntiInvolution H Δ)
        (Chevalley.rootAntiInvolution_cartan H Δ) ν)) :=
  HighestWeightExt.verma_dualVerma_subsingleton H Δ (Chevalley.rootAntiInvolution H Δ)
    (Chevalley.rootAntiInvolution_cartan H Δ) μ ν

/-- Humphreys 3.1(c), with no Ext or projective-existence parameter. -/
def simpleExtHomEquiv (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    ExtOne H Δ (NativeVermaExtensions.simpleObj H Δ μ) (NativeVermaExtensions.simpleObj H Δ ν) ≃ₗ[K]
      (Verma.maximalSubmodule H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν) :=
  SimpleExtHom.simpleExtRawHomEquiv H Δ μ ν hne hnot

/-- Native Ext-one vanishes for every highest-weight quotient under 3.1(a)'s hypothesis. -/
theorem verma_highestQuotient_subsingleton {Y : O H Δ} (μ ν : H →ₗ[K] K)
    (r : NativeVermaExtensions.vermaObj H Δ ν ⟶ Y) [Epi r]
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν)) :
    Subsingleton (ExtOne H Δ (NativeVermaExtensions.vermaObj H Δ μ) Y) :=
  NativeHighestExtensions.quotient_ext_subsingleton H Δ μ ν r hnot

end BGG.StageFiveExt
