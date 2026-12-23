import BGG.CategoryO.Shuffling
import BGG.CategoryO.TranslationOnCategory
import BGG.CategoryO.TranslationRootCosetWallVerma

/-! §7.15. The unit and its cokernel on a central block and on the entire category O. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationShuffling
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
open CategoryO TranslationFunctors CentralProjectionHom
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
local notation "χ" => Center.centralCharacter H Δ
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "J" => centralCategoryToO H Δ
local notation "P" => projection H Δ
local notation "T" => translation H Δ

open TranslationRootCosetSingleWall
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "A" => TranslationAdjunction.adjunction H Δ lam mu h
  (TranslationAdjunction.reverseCompatible H Δ lam mu h)
local notation "A₀" => TranslationOnCategory.adjunction H Δ lam mu h
  (TranslationAdjunction.reverseCompatible H Δ lam mu h)
local notation "C" => CentralCategory H Δ (χ lam)
local notation "Θ" => wallCrossing H Δ lam mu h

def unit : 𝟭 (C) ⟶ (Θ) := (A).unit

def shuffle : (C) ⥤ (C) := Shuffling.functor (A)

def quotient : (Θ) ⟶ shuffle H Δ lam mu h := Shuffling.projection (A)

def globalCrossing : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) :=
  TranslationOnCategory.functor H Δ lam mu h ⋙
    TranslationOnCategory.functor H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)

def globalUnit : 𝟭 (O) ⟶ globalCrossing H Δ lam mu h := (A₀).unit

def globalShuffle : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) :=
  Shuffling.functor (A₀)

def globalQuotient : globalCrossing H Δ lam mu h ⟶ globalShuffle H Δ lam mu h :=
  Shuffling.projection (A₀)

theorem unit_is_adjoint (X : C) :
    (A).homEquiv X ((T lam mu h).obj X) (𝟙 _) = (unit H Δ lam mu h).app X :=
  (A).homEquiv_id X

theorem sequence (X : C) :
    (unit H Δ lam mu h).app X ≫ (quotient H Δ lam mu h).app X = 0 ∧
    Epi ((quotient H Δ lam mu h).app X) ∧
    ∀ (Y : C) (q : (Θ).obj X ⟶ Y), (unit H Δ lam mu h).app X ≫ q = 0 →
      ∃! f : (shuffle H Δ lam mu h).obj X ⟶ Y, (quotient H Δ lam mu h).app X ≫ f = q := by
  refine ⟨Shuffling.condition (A) X,Shuffling.projection_epi (A) X,?_⟩
  intro Y q hq
  exact ⟨Shuffling.desc (A) q hq,Shuffling.projection_desc (A) q hq,
    fun f hf => Shuffling.desc_unique (A) q hq f hf⟩

theorem unit_zero_iff (X : C) :
    (unit H Δ lam mu h).app X = 0 ↔ IsZero ((T lam mu h).obj X) :=
  Shuffling.unit_zero_iff (A) X

theorem killed (X : C) (hx : IsZero ((T lam mu h).obj X)) :
    IsZero ((Θ).obj X) ∧ IsZero ((shuffle H Δ lam mu h).obj X) :=
  ⟨(T mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).map_isZero hx,
    Shuffling.vanishes_of_killed (A) hx⟩

theorem global_sequence (X : O) :
    (globalUnit H Δ lam mu h).app X ≫ (globalQuotient H Δ lam mu h).app X = 0 ∧
    Epi ((globalQuotient H Δ lam mu h).app X) ∧
    ∀ (Y : O) (q : (globalCrossing H Δ lam mu h).obj X ⟶ Y),
      (globalUnit H Δ lam mu h).app X ≫ q = 0 →
      ∃! f : (globalShuffle H Δ lam mu h).obj X ⟶ Y,
        (globalQuotient H Δ lam mu h).app X ≫ f = q := by
  refine ⟨Shuffling.condition (A₀) X,Shuffling.projection_epi (A₀) X,?_⟩
  intro Y q hq
  exact ⟨Shuffling.desc (A₀) q hq,Shuffling.projection_desc (A₀) q hq,
    fun f hf => Shuffling.desc_unique (A₀) q hq f hf⟩

end BGG.TranslationShuffling
