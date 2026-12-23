import BGG.Verma.WeakBGGRegularSplitting
import BGG.CategoryO.FinBiproductRecursive

noncomputable section
namespace BGG.Verma.WeakBGGCanonicalBiproduct
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGRegularSplitting
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

abbrev Layer (n : ℕ) := {w : (rootSystem H).weylGroup // RootWords.length (rootSystem H) Δ w = n}

instance layerFinite (n : ℕ) : Finite (Layer H Δ n) := by
  have h₀ : DominantIntegral H Δ 0 := fun _ => ⟨0, by simp⟩
  obtain ⟨F,e,_,_⟩ := exists_orderedSum H Δ 0 h₀ n
  exact Finite.of_injective e.symm e.symm.injective

def summand (lam : H →ₗ[K] K) {n : ℕ} (w : Layer H Δ n) :=
  NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val.val lam)

def term (lam : H →ₗ[K] K) (n : ℕ) := ⨁ (summand H Δ lam (n := n))

def splitIso (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    termObj H Δ lam hlam n ≅ term H Δ lam n := by
  classical
  apply Classical.choice
  obtain ⟨F,e,he,⟨s⟩⟩ := exists_orderedSum H Δ lam hlam n
  refine ⟨s ≪≫ SameLengthVermaFlags.factorSumIsoBiproduct H Δ _ F F.length le_rfl ≪≫
    biproduct.whiskerEquiv e (fun i => ?_)⟩
  exact eqToIso (congrArg (NativeVermaExtensions.vermaObj H Δ) (he i).symm)

def projectedD (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    termObj H Δ lam hlam (n+1) ⟶ termObj H Δ lam hlam n :=
  ObjectProperty.homMk (ModuleCat.ofHom (WeakBGGRegularResolution.differential H Δ lam n))

theorem projectedD_squared (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    projectedD H Δ lam hlam (n+1) ≫ projectedD H Δ lam hlam n = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact WeakBGGRegularResolution.squared H Δ lam hlam n

def differential (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    term H Δ lam (n+1) ⟶ term H Δ lam n :=
  (splitIso H Δ lam hlam (n+1)).inv ≫ projectedD H Δ lam hlam n ≫ (splitIso H Δ lam hlam n).hom

theorem squared (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    differential H Δ lam hlam (n+1) ≫ differential H Δ lam hlam n = 0 := by
  simp only [differential, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (projectedD H Δ lam hlam (n+1)), projectedD_squared, zero_comp, comp_zero]

def component (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) {n : ℕ}
    (w : Layer H Δ (n+1)) (v : Layer H Δ n) : summand H Δ lam w ⟶ summand H Δ lam v :=
  biproduct.ι _ w ≫ differential H Δ lam hlam n ≫ biproduct.π _ v

end BGG.Verma.WeakBGGCanonicalBiproduct
