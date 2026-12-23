import BGG.Weight.TensorRootCoset
import BGG.CategoryO.JointBasisTranslation

/-! Translation always carries the joint block into the corresponding
joint block. Compatibility suffices, in either direction, including
when some simple objects disappear. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ

attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "F" => translation H Δ lam mu h
local notation "Dλ" => representative H Δ lam mu h
local notation "q" => rootCosetOf H


omit [IsAlgClosed K] in
theorem representative_coset :
    q (Dλ) = q (mu-lam) := by
  apply (rootCosetOf_eq_iff H _ _).mpr
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  exact weyl_displacement_mem_rootLattice H Δ (mu-lam) h
    ⟨a.val,Center.simpleReflectionGroup_le_weylGroup H Δ a.property⟩

omit [IsAlgClosed K] in
theorem tensor_factor_pure :
    rootCosetSubmodule (M:=Verma.SimpleQuotient H Δ (Dλ)) H (q (mu-lam)) = ⊤ := by
  let : IsSimpleModule U (Verma.SimpleQuotient H Δ (Dλ)) := Verma.simpleQuotient_isSimple H Δ (Dλ)
  have hg : Submodule.span U ({Verma.simpleGenerator H Δ (Dλ)} :
      Set (Verma.SimpleQuotient H Δ (Dλ))) = ⊤ :=
    IsSimpleModule.span_singleton_eq_top _ (Verma.simpleGenerator_ne_zero H Δ (Dλ))
  rw [← representative_coset H Δ lam mu h]
  exact rootCosetSubmodule_eq_top_of_cyclic_weight H (Dλ) _ (Verma.simpleGenerator_weight H Δ (Dλ)) hg

theorem projection_preserves_coset (X : O) (hx : rootCosetSubmodule (M:=X.obj) H (q mu) = ⊤) :
    propB mu ((projection H Δ (χ mu)).obj X) := by
  let A := (projection H Δ (χ mu)).obj X
  have hc : Center.centralCharacterSpace (M:=A.obj) (χ mu) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ A)
  let p : X.obj →ₗ[U] A.obj := CentralProjectionExact.projection H Δ X.property (χ mu)
  have hp : Function.Surjective p := fun x => ⟨x.val,
    CentralProjectionExact.projection_mem H Δ X.property («χ» := ((χ mu) : _ → K)) x.property⟩
  have hr := rootCosetSubmodule_of_surjective H p hp hx
  change Center.rootCentralComponent (M:=A.obj) H (q mu,χ mu) = ⊤
  rw [Center.rootCentralComponent,hr,hc,inf_top_eq]

open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem carries_block (X : CentralCategory H Δ (χ lam)) (hX : propB lam X) :
    propB mu ((F).obj X) := by
  let := Verma.simpleQuotient_finite_of_dominantIntegral H Δ (Dλ) (representative_dominant H Δ lam mu h)
  let A := (J (χ lam)).obj X
  let T := tensorObj H Δ (Verma.SimpleQuotient H Δ (Dλ)) A
  change Center.rootCentralComponent (M:=A.obj) H (q lam,χ lam) = ⊤ at hX
  rw [Center.rootCentralComponent,inf_eq_top_iff] at hX
  apply projection_preserves_coset H Δ mu T
  have ht := rootCosetSubmodule_tensor H (tensor_factor_pure H Δ lam mu h) hX.1
  rw [map_sub,sub_add_cancel] at ht
  let E := Verma.SimpleQuotient H Δ (Dλ)
  let := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=A.obj)
  let := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E) (N:=A.obj)
  let := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E) (N:=A.obj)
  let f : E ⊗[K] A.obj →ₗ[U] T.obj := LinearMap.id
  exact rootCosetSubmodule_of_surjective H (N:=T.obj) f (fun x => ⟨x,rfl⟩) ht

def jointTranslation : B lam ⥤ B mu :=
  (propB mu).lift ((propB lam).ι ⋙ (F))
    fun X => carries_block H Δ lam mu h X.obj X.property

def push : KZero H Δ lam →ₗ[ℤ] KZero H Δ mu :=
  FullSubcategoryKZero.induced (propB lam) (propB mu) (F) (carries_block H Δ lam mu h)

theorem push_class (X : B lam) :
    push H Δ lam mu h (classOf H Δ lam X) =
      classOf H Δ mu ((jointTranslation H Δ lam mu h).obj X) :=
  FullSubcategoryKZero.induced_cls _ _ _ _ _

end BGG.TranslationBlockClasses
