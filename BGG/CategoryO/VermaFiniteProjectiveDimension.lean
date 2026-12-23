import BGG.CategoryO.RegularProjectiveDimension
import BGG.CategoryO.VermaCharacterBasis

noncomputable section
namespace BGG.VermaFiniteProjectiveDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

def upperFiber (μ : H →ₗ[K] K) : Set (H →ₗ[K] K) :=
  {ν | Center.centralCharacter H Δ ν = Center.centralCharacter H Δ μ ∧
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ ν}

theorem upperFiber_finite (μ : H →ₗ[K] K) : (upperFiber H Δ μ).Finite :=
  (Center.centralCharacter_fiber_finite H Δ (Center.harishChandraInvariantHom_surjective H Δ) μ).subset
    (fun _ h => h.1)

theorem upperFiber_strict {μ ν : H →ₗ[K] K} (h : Verma.StrongLinkage H Δ μ ν) (hne : ν ≠ μ) :
    (upperFiber H Δ ν).ncard < (upperFiber H Δ μ).ncard := by
  letI := rootWeightOrder Δ
  have hle : μ ≤ ν := Verma.strongLinkage_weightLE H Δ h
  obtain ⟨f, hf⟩ := Verma.strongLinkage_embeds H Δ h
  have hc := CategoryO.centralCharacter_eq_of_verma_embedding H Δ f hf
  apply Set.ncard_lt_ncard _ (upperFiber_finite H Δ μ)
  constructor
  · intro z hz
    exact ⟨hz.1.trans hc, le_trans hle hz.2⟩
  · intro hsub
    have hm : μ ∈ upperFiber H Δ μ := ⟨rfl, le_refl μ⟩
    exact hne (le_antisymm (hsub hm).2 hle)

theorem ext_above_card (μ : H →ₗ[K] K) (Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    (n : ℕ) (hn : (upperFiber H Δ μ).ncard < n) :
    Subsingleton (Ext (NativeVermaExtensions.vermaObj H Δ μ) Y n) := by
  induction n generalizing μ with
  | zero => omega
  | succ n ih =>
    apply VermaHigherExtBounds.ext_succ_of_strict_factors H Δ
    intro ν hlink hne
    have hlt := upperFiber_strict H Δ hlink hne
    exact ih ν (by omega)

theorem verma_hasProjectiveDimensionLE (μ : H →ₗ[K] K) :
    HasProjectiveDimensionLE (NativeVermaExtensions.vermaObj H Δ μ) (upperFiber H Δ μ).ncard := by
  apply HasProjectiveDimensionLT.mk
  intro i hi Y e
  exact (ext_above_card H Δ μ Y i hi).elim _ _

end BGG.VermaFiniteProjectiveDimension
