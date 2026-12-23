import BGG.CategoryO.ProjectiveMultiplicity
import BGG.CategoryO.CentralProjective
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Composition multiplicities of finite biproducts in a central
category, allowing a label type in an arbitrary universe. -/
set_option Elab.async false
noncomputable section
namespace BGG.BiproductMultiplicity
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO
open scoped Classical ModuleCat.Algebra
universe u v
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

def homEquiv (k : Type*) [Field k] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear k D] {I : Type v} [Fintype I]
    (M : I → C) [HasBiproduct M] (F : C ⥤ D) [F.Additive] (Z : D) :
    (Z ⟶ F.obj (⨁ M)) ≃ₗ[k] (∀ i, Z ⟶ F.obj (M i)) where
  toFun f i := f ≫ F.map (biproduct.π M i)
  invFun a := ∑ i, a i ≫ F.map (biproduct.ι M i)
  left_inv f := by
    have ht : ∑ i, biproduct.π M i ≫ biproduct.ι M i = 𝟙 (⨁ M) :=
      IsBilimit.total (biproduct.isBilimit M)
    simp only [Category.assoc,← F.map_comp,← Preadditive.comp_sum,← F.map_sum,ht,F.map_id,
      Category.comp_id]
  right_inv a := by
    funext j
    dsimp only
    rw [Preadditive.sum_comp,Finset.sum_eq_single j]
    · rw [Category.assoc,← F.map_comp,biproduct.ι_π_self,F.map_id,Category.comp_id]
    · intro i _ hi
      rw [Category.assoc,← F.map_comp,biproduct.ι_π_ne _ hi,F.map_zero,comp_zero]
    · simp
  map_add' f g := by funext i; simp only [Pi.add_apply,Preadditive.add_comp]
  map_smul' c f := by funext i; simp only [Pi.smul_apply,Linear.smul_comp,RingHom.id_apply]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)

theorem sum {I : Type v} [Fintype I] (M : I → CentralCategory H Δ χ) (z : H →ₗ[K] K) :
    characterMultiplicity H Δ (⨁ M).property.1 z =
      ∑ i, characterMultiplicity H Δ (M i).property.1 z := by
  let J := centralCategoryToO H Δ χ
  let : J.Additive := ⟨rfl⟩
  let P := ProjectiveClassification.P H Δ z
  have he (X : CentralCategory H Δ χ) :
      characterMultiplicity H Δ X.property.1 z = (finrank K (P ⟶ J.obj X) : ℤ) :=
    (ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ z (J.obj X)).symm
  let : ∀ i : I, Module.Finite K (P ⟶ J.obj (M i)) := fun i => categoryO_hom_finite H Δ P _
  rw [he,(homEquiv K M J P).finrank_eq,Module.finrank_pi_fintype,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (he _).symm

end BGG.BiproductMultiplicity
