import BGG.Verma.Irreducible
import BGG.Verma.Hom
import BGG.Center.SimpleReflection
import BGG.CategoryO.Simple

/-! Indecomposability of highest-weight quotients and actual simple-reflection embeddings. -/
noncomputable section
namespace BGG

/-- A nonzero module admits no decomposition into two nonzero complementary submodules. -/
def ModuleIndecomposable (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

namespace Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Every proper submodule is contained in the canonical maximal submodule. -/
theorem proper_le_maximalSubmodule (P : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ))
    (hP : P ≠ ⊤) : P ≤ maximalSubmodule H Δ μ := le_sSup hP

/-- Every nonzero highest-weight quotient is indecomposable. -/
theorem quotient_indecomposable {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Nontrivial M]
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f) :
    ModuleIndecomposable (UniversalEnvelopingAlgebra K L) M := by
  refine ⟨inferInstance, ?_⟩
  intro P Q hPQ
  by_cases hP : P = ⊤
  · right
    exact eq_bot_of_top_isCompl (hP ▸ hPQ)
  by_cases hQ : Q = ⊤
  · left
    exact eq_bot_of_isCompl_top (hQ ▸ hPQ)
  exfalso
  have hpre (T : Submodule (UniversalEnvelopingAlgebra K L) M) (hT : T ≠ ⊤) :
      T.comap f ≤ maximalSubmodule H Δ μ := by
    apply proper_le_maximalSubmodule H Δ μ
    intro he
    apply hT
    apply Submodule.comap_injective_of_surjective hf
    simpa only [Submodule.comap_top] using he
  have hk : f.ker ≤ maximalSubmodule H Δ μ := hpre ⊥ bot_ne_top
  have himage : (maximalSubmodule H Δ μ).map f ≠ ⊤ := by
    intro he
    have hh := congrArg (Submodule.comap f) he
    rw [Submodule.comap_map_eq_self hk, Submodule.comap_top] at hh
    exact (maximalSubmodule_isCoatom H Δ μ).ne_top hh
  apply himage
  apply top_unique
  rw [← hPQ.sup_eq_top]
  apply sup_le
  · rw [← Submodule.map_comap_eq_of_surjective hf P]
    exact Submodule.map_mono (hpre P hP)
  · rw [← Submodule.map_comap_eq_of_surjective hf Q]
    exact Submodule.map_mono (hpre Q hQ)

/-- Verma modules are nonzero indecomposable objects. -/
theorem indecomposable : ModuleIndecomposable (UniversalEnvelopingAlgebra K L) (Space H Δ μ) :=
  quotient_indecomposable H Δ μ LinearMap.id Function.surjective_id

/-- The singular-vector map on an integral simple-root wall is a genuine embedding. -/
theorem reflectionVermaHom_injective (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    Function.Injective (Center.reflectionVermaHom H Δ μ i n hμ) := by
  apply hom_injective H Δ
  intro he
  have hh := LinearMap.congr_fun he (generator H Δ
    (μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i))
  rw [Center.reflectionVermaHom_generator, LinearMap.zero_apply] at hh
  exact Center.lowerVector_ne_zero H Δ μ i (n+1) hh

end Verma
end BGG
