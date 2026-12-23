import BGG.Verma.HighestWeight
import BGG.CategoryO.NativeVermaExtensions
import BGG.CategoryO.ExtFinite

/-! The degree-zero Verma/positive-nilradical comparison in category O. -/
noncomputable section
namespace BGG.VermaExtZeroInvariants
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

section Linear
variable (M : Type u) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Positive-nilradical invariants in the actual Cartan weight `μ`. -/
def invariantWeight (μ : H →ₗ[K] K) : Submodule K M where
  carrier := {v | HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v}
  zero_mem' := ⟨fun _ => smul_zero _, fun _ => by simp⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨fun x => by rw [smul_add, hv.1 x, hw.1 x, add_zero],
      fun h => by rw [smul_add, hv.2 h, hw.2 h, smul_add]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨fun x => by rw [smul_comm (UniversalEnvelopingAlgebra.ι K (x : L)) c, hv.1 x, smul_zero],
      fun h => by rw [smul_comm (UniversalEnvelopingAlgebra.ι K (h : L)) c, hv.2 h, smul_comm c (μ h)]⟩

/-- Evaluating at the Verma generator identifies Hom linearly with these invariants. -/
def evaluate (μ : H →ₗ[K] K) :
    (Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) ≃ₗ[K]
      invariantWeight H Δ M μ where
  toEquiv := HighestWeightQuotient.homEquiv H (nPos H Δ) μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Linear

variable [IsAlgClosed K]
attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

/-- Degree zero of the native Ext comparison is the weight-μ invariant space. -/
def extZeroEquiv (μ : H →ₗ[K] K)
    (N : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    Ext (NativeVermaExtensions.vermaObj H Δ μ) N 0 ≃ₗ[K] invariantWeight H Δ N.obj μ :=
  (Ext.linearEquiv₀ (R := K)).trans
    ((InducedCategory.homLinearEquiv (R := K)).trans
      ((ModuleCat.homLinearEquiv (S := K)).trans (evaluate H Δ N.obj μ)))

end BGG.VermaExtZeroInvariants
