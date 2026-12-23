import BGG.CategoryO.TranslationHomological
import BGG.CategoryO.TranslationDuality
import BGG.CategoryO.ExtFinite

/-! The actual endofunctors of O in §§7.1–7.2, including the source
projection and the final inclusion, with adjunctions on the whole category. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationOnCategory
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

variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
  (hr : Center.IntegralWeight H Δ (lam-mu))

def functor : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) :=
  P (χ lam) ⋙ T lam mu h ⋙ J (χ mu)

def adjunction : functor H Δ lam mu h ⊣ functor H Δ mu lam hr :=
  (projectionLeft H Δ (χ lam)).comp
    ((TranslationAdjunction.adjunction H Δ lam mu h hr).comp (projectionRight H Δ (χ mu)))

instance leftAdjoint : (functor H Δ lam mu h).IsLeftAdjoint :=
  (adjunction H Δ lam mu h (TranslationAdjunction.reverseCompatible H Δ lam mu h)).isLeftAdjoint

instance rightAdjoint : (functor H Δ lam mu h).IsRightAdjoint :=
  (adjunction H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h) h).isRightAdjoint

instance additive : (functor H Δ lam mu h).Additive :=
  (functor H Δ lam mu h).additive_of_preserves_binary_products

instance linear : Functor.Linear K (functor H Δ lam mu h) := by
  unfold functor
  infer_instance

theorem preserves_projectives (M : O) (hm : Projective M) :
    Projective ((functor H Δ lam mu h).obj M) :=
  (adjunction H Δ lam mu h (TranslationAdjunction.reverseCompatible H Δ lam mu h)).map_projective M hm

theorem exact_pair {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) (hz : f ≫ g = 0)
    (he : (ShortComplex.mk f g hz).Exact) :
    ((ShortComplex.mk f g hz).map (functor H Δ lam mu h)).Exact :=
  he.map _

attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

def extEquiv (M N : O) (n : ℕ) :
    Ext ((functor H Δ lam mu h).obj M) N n ≃ₗ[K]
      Ext M ((functor H Δ mu lam hr).obj N) n :=
  (adjunction H Δ lam mu h hr).extLinearEquiv K

def dualIso :
    CategoryODuality.functor H Δ (τ) (hτ) ⋙ functor H Δ lam mu h ≅
      (functor H Δ lam mu h).op ⋙ CategoryODuality.functor H Δ (τ) (hτ) := by
  let a := Functor.isoWhiskerRight (CentralDuality.projectDualIso H Δ (τ) (hτ) (χ lam))
    (T lam mu h ⋙ J (χ mu))
  let b := Functor.isoWhiskerLeft (P (χ lam)).op
    (Functor.isoWhiskerRight (TranslationDuality.translationDualIso H Δ (τ) (hτ) lam mu h) (J (χ mu)))
  exact a ≪≫ b

end BGG.TranslationOnCategory
