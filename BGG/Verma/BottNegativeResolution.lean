import BGG.Verma.WeakBGGMatrixRelations
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Preadditive.Biproducts

noncomputable section
namespace BGG.Verma.BottNegativeResolution
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "N" => UniversalEnvelopingAlgebra K (nNeg H Δ)

abbrev restrictNegative : ModuleCat.{u} U ⥤ ModuleCat.{u} N :=
  ModuleCat.restrictScalars (PBW.envelopingMap (nNeg H Δ).incl).toRingHom

abbrev forgetToNegative := categoryOInclusion K L H (nPos H Δ) ⋙ restrictNegative H Δ

def vermaPBW (μ : H →ₗ[K] K) : N ≃ₗ[N] (restrictNegative H Δ).obj (ModuleCat.of U (Space H Δ μ)) := by
  let p : N →ₗ[N] (restrictNegative H Δ).obj (ModuleCat.of U (Space H Δ μ)) :=
    { toFun := fun a => PBW.envelopingMap (nNeg H Δ).incl a • generator H Δ μ
      map_add' := by intros; rw [map_add,add_smul]; rfl
      map_smul' := by
        intro a b
        change PBW.envelopingMap (nNeg H Δ).incl (a*b) • generator H Δ μ =
          PBW.envelopingMap (nNeg H Δ).incl a • (PBW.envelopingMap (nNeg H Δ).incl b • generator H Δ μ)
        rw [map_mul,mul_smul] }
  apply LinearEquiv.ofBijective p
  change Function.Bijective (fun a : N => PBW.envelopingMap (nNeg H Δ).incl a • generator H Δ μ)
  convert (pbwEquiv H Δ μ).symm.bijective using 1; exact funext (fun a => (pbwEquiv_symm_apply H Δ μ a).symm)

theorem verma_projective (μ : H →ₗ[K] K) :
    Projective ((restrictNegative H Δ).obj (ModuleCat.of U (Space H Δ μ))) :=
  ModuleCat.projective_of_free ((Basis.singleton Unit N).map (vermaPBW H Δ μ))

variable (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

abbrev term (n : ℕ) := (forgetToNegative H Δ).obj (WeakBGGCanonicalBiproduct.term H Δ lam n)

set_option backward.isDefEq.respectTransparency false in
theorem preserves_layer (n : ℕ) :
    PreservesBiproduct (summand H Δ lam (n := n)) (forgetToNegative H Δ) := by
  classical
  letI := Fintype.ofFinite (Layer H Δ n)
  let F := forgetToNegative H Δ
  letI : F.Additive := { map_add := rfl }
  refine ⟨fun {b} hb => ⟨CategoryTheory.Limits.isBilimitOfTotal (F.mapBicone b) ?_⟩⟩
  change ∑ j, F.map (b.π j) ≫ F.map (b.ι j) = 𝟙 (F.obj b.pt)
  calc
    _ = ∑ j, F.map (b.π j ≫ b.ι j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (F.map_comp _ _).symm
    _ = F.map (∑ j, b.π j ≫ b.ι j) := (F.map_sum _ _).symm
    _ = _ := by rw [IsBilimit.total hb,F.map_id]

theorem term_projective (n : ℕ) : Projective (term H Δ lam n) := by
  classical
  letI : Fintype (Layer H Δ n) := Fintype.ofFinite _
  let F := forgetToNegative H Δ
  let J := summand H Δ lam (n := n)
  letI : F.Additive := { map_add := rfl }
  letI : PreservesBiproduct J F := preserves_layer H Δ lam n
  letI (j : Layer H Δ n) : Projective ((F.obj ∘ J) j) :=
    verma_projective H Δ (Center.dotAction H Δ j.val.val lam)
  exact Projective.of_iso (F.mapBiproduct J).symm inferInstance

def differential (n : ℕ) : term H Δ lam (n+1) ⟶ term H Δ lam n :=
  (forgetToNegative H Δ).map (WeakBGGCanonicalBiproduct.differential H Δ lam hlam n)

theorem squared (n : ℕ) : differential H Δ lam hlam (n+1) ≫ differential H Δ lam hlam n = 0 := by
  rw [differential,differential,← Functor.map_comp,WeakBGGCanonicalBiproduct.squared,Functor.map_zero]

def chain : ChainComplex (ModuleCat N) ℕ :=
  ChainComplex.of (term H Δ lam) (differential H Δ lam hlam) (squared H Δ lam hlam)

theorem exact_succ (n : ℕ) : Function.Exact (differential H Δ lam hlam (n+1)).hom
    (differential H Δ lam hlam n).hom := WeakBGGMatrixRelations.exact_succ H Δ lam hlam n

def splitUnderlying (n : ℕ) :=
  ((categoryOInclusion K L H (nPos H Δ)).mapIso (splitIso H Δ lam hlam n)).toLinearEquiv

def augmentation : term H Δ lam 0 ⟶ (restrictNegative H Δ).obj (ModuleCat.of U (SimpleQuotient H Δ lam)) :=
  (restrictNegative H Δ).map (ModuleCat.ofHom
    ((WeakBGGRegularResolution.augmentation H Δ lam).comp (splitUnderlying H Δ lam hlam 0).symm.toLinearMap))

theorem exact_zero : Function.Exact (differential H Δ lam hlam 0).hom (augmentation H Δ lam hlam).hom := by
  let e := splitUnderlying H Δ lam hlam
  have hh : (splitIso H Δ lam hlam 1).hom ≫ WeakBGGCanonicalBiproduct.differential H Δ lam hlam 0 =
      projectedD H Δ lam hlam 0 ≫ (splitIso H Δ lam hlam 0).hom := by simp [WeakBGGCanonicalBiproduct.differential]
  have hsq := congrArg (fun f => f.hom.hom) hh
  change Function.Exact (WeakBGGCanonicalBiproduct.differential H Δ lam hlam 0).hom.hom
    ((WeakBGGRegularResolution.augmentation H Δ lam).comp (e 0).symm.toLinearMap)
  apply Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := e 1) (e₂ := e 0)
    (e₃ := LinearEquiv.refl U (SimpleQuotient H Δ lam)) hsq _ (WeakBGGRegularResolution.exact_zero H Δ lam hlam)
  ext x
  exact congrArg (WeakBGGRegularResolution.augmentation H Δ lam) ((e 0).symm_apply_apply x)

theorem augmentation_surjective : Function.Surjective (augmentation H Δ lam hlam).hom :=
  (WeakBGGRegularResolution.augmentation_surjective H Δ lam hlam).comp (splitUnderlying H Δ lam hlam 0).symm.surjective

end BGG.Verma.BottNegativeResolution
