import BGG.CategoryO.TranslationRootCosetHeadSocle
import BGG.CategoryO.TranslationWallExt

/-! The actual radical Hom and Ext-one comparison for arbitrary compatible wall translation. -/

noncomputable section

namespace BGG.TranslationRootCosetReverseSimple

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- If the middle object is acyclic against the target in degrees zero and one,
its actual radical sequence gives the linear Ext-one comparison. -/
def extOne_equiv_radicalHom_of_head
    (χ : Subalgebra.center K U →ₐ[K] K) (X Y Z : CentralCategory H Δ χ)
    (e : (Z.obj ⧸ Module.jacobson U Z.obj) ≃ₗ[U] X.obj)
    (h₀ : Subsingleton (Ext ((centralCategoryToO H Δ χ).obj Z) ((centralCategoryToO H Δ χ).obj Y) 0))
    (h₁ : Subsingleton (Ext ((centralCategoryToO H Δ χ).obj Z) ((centralCategoryToO H Δ χ).obj Y) 1)) :
    Ext ((centralCategoryToO H Δ χ).obj X) ((centralCategoryToO H Δ χ).obj Y) 1 ≃ₗ[K]
      (Module.jacobson U Z.obj →ₗ[U] Y.obj) := by
  let J := centralCategoryToO H Δ χ
  let Q : Submodule U Z.obj := Module.jacobson U Z.obj
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  have hO : IsInCategoryO K L H (nPos H Δ) Z.obj := Z.property.1
  have hB : IsInCategoryO K L H (nPos H Δ) Q := hO.submodule Q
  let B : CategoryO.{u,u,u} K L H (nPos H Δ) :=
    ⟨ModuleCat.of U Q,categoryOProperty_of_isInCategoryO H Δ hB⟩
  let f : B ⟶ J.obj Z := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
  let g : J.obj Z ⟶ J.obj X := ObjectProperty.homMk (ModuleCat.ofHom (e.toLinearMap.comp Q.mkQ))
  let S := ShortComplex.mk f g (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    change e (Q.mkQ x.val) = 0
    have hq : Q.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr x.property
    rw [hq,map_zero])
  have hS : S.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful (categoryOInclusion K L H (nPos H Δ))
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change e (Q.mkQ x) = 0 ↔ ∃ y : Q, y.val = x
      constructor
      · intro hx
        have hq := (Submodule.Quotient.mk_eq_zero Q).mp (e.injective (hx.trans (map_zero e).symm))
        exact ⟨⟨x,hq⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        have hq : Q.mkQ y.val = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr y.property
        rw [hq,map_zero]
    · exact Q.subtype_injective
    · exact e.surjective.comp Q.mkQ_surjective
  have hHom (a : J.obj Z ⟶ J.obj Y) : a = 0 :=
    (Ext.mk₀_bijective _ _).injective (h₀.elim (Ext.mk₀ a) (Ext.mk₀ 0))
  let raw : (B ⟶ J.obj Y) ≃ₗ[K] (Q →ₗ[U] Y.obj) :=
    (InducedCategory.homLinearEquiv (R := K)).trans (ModuleCat.homLinearEquiv (S := K))
  exact (homKernelExt1Equiv (R := K) hS (J.obj Y) hHom h₁).symm.trans raw

/-- Humphreys 7.14(g) for arbitrary compatible weights, using the surviving source
simple and any killed simple of the source central category. -/
theorem extOne_equiv_radicalHom (B : (rationalPairing H).Base)
    (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (g : rootCosetStabilizer H (lam+ρ)) (hg : upperWalls H Δ lam mu g)
    (v : W) (hv : IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam v))) :
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
    let X := orbitSimple H Δ lam (label H Δ lam g)
    let Y := orbitSimple H Δ lam v
    let A := orbitSimple H Δ mu (label H Δ lam g)
    let Z := (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj A
    Nonempty (Ext (J.obj X) (J.obj Y) 1 ≃ₗ[K] (Module.jacobson U Z.obj →ₗ[U] Y.obj)) := by
  let χ := Center.centralCharacter H Δ lam
  let X := orbitSimple H Δ lam (label H Δ lam g)
  let Y := orbitSimple H Δ lam v
  let A := orbitSimple H Δ mu (label H Δ lam g)
  let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  let Z := R.obj A
  obtain ⟨e⟩ := (head_and_socle H Δ B lam mu h C hf g hg).1
  have hz (n : ℕ) := TranslationWallExt.ext_subsingleton_of_compatible_forward_isZero H Δ lam mu h A v hv n
  exact ⟨extOne_equiv_radicalHom_of_head H Δ χ X Y Z e (hz 0) (hz 1)⟩

end BGG.TranslationRootCosetReverseSimple

