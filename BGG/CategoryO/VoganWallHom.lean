import BGG.CategoryO.VoganWallCohomology
import BGG.CategoryO.TranslationWallExt

/-! The multiplicities in the head of the Vogan middle cohomology are controlled by Ext one. -/

noncomputable section

namespace BGG.VoganWallHom

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence VoganWallCohomology
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

section Quotients

variable {X Z Y : Type u} [AddCommGroup X] [Module (UniversalEnvelopingAlgebra K L) X] [AddCommGroup Z] [Module (UniversalEnvelopingAlgebra K L) Z]
  [AddCommGroup Y] [Module (UniversalEnvelopingAlgebra K L) Y] [Module K Z] [SMulCommClass (UniversalEnvelopingAlgebra K L) K Z] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Z]
  [Module K Y] [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y]

/-- Taking Hom into a target that admits no maps from the outside term ignores the
image removed from the middle kernel. -/
def homMiddleEquiv (i : X →ₗ[U] Z) (p : Z →ₗ[U] X) (h : p.comp i = 0)
    (hY : ∀ f : X →ₗ[U] Y, f = 0) :
    (Middle i p h →ₗ[U] Y) ≃ₗ[K] (LinearMap.ker p →ₗ[U] Y) := by
  let Q := LinearMap.range (intoKernel i p h)
  have hkill (f : LinearMap.ker p →ₗ[U] Y) : Q ≤ f.ker :=
    LinearMap.range_le_ker_iff.mpr (hY (f.comp (intoKernel i p h)))
  exact
    { toFun := fun f => f.comp Q.mkQ
      invFun := fun f => Q.liftQ f (hkill f)
      left_inv := by
        intro f
        apply LinearMap.ext
        intro x
        obtain ⟨a,rfl⟩ := Q.mkQ_surjective x
        rfl
      right_inv := by
        intro f
        ext x
        rfl
      map_add' := by
        intro f g
        ext x
        rfl
      map_smul' := by
        intro c f
        ext x
        rfl }

end Quotients

/-- For a killed simple, Hom from the actual middle cohomology is Ext one from the
original surviving simple. The isomorphism is obtained from the radical and quotient maps. -/
theorem hom_equiv_extOne (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm)) (w v : W)
    (hw : ¬ IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam w)))
    (hv : IsZero ((translation H Δ lam mu
      (Center.integralWeight_sub H Δ hm (Center.integralWeight_of_dominantIntegral H Δ hd))).obj
      (orbitSimple H Δ lam v))) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
    let X := orbitSimple H Δ lam w
    let Y := orbitSimple H Δ lam v
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
    ∀ (i : X.obj →ₗ[U] Z.obj) (p : Z.obj →ₗ[U] X.obj) (h : p.comp i = 0),
      Function.Surjective p → Nonempty
        ((Middle i p h →ₗ[U] Y.obj) ≃ₗ[K] Ext (J.obj X) (J.obj Y) 1) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let J := centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
  let X := orbitSimple H Δ lam w
  let Y := orbitSimple H Δ lam v
  let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj X
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let Q : Submodule U Z.obj := Module.jacobson U Z.obj
  change ∀ (i : X.obj →ₗ[U] Z.obj) (p : Z.obj →ₗ[U] X.obj) (h : p.comp i = 0),
    Function.Surjective p → Nonempty ((Middle i p h →ₗ[U] Y.obj) ≃ₗ[K] Ext (J.obj X) (J.obj Y) 1)
  intro i p h hp
  letI : IsSimpleModule U X.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ w.val lam)
  letI : IsSimpleModule U Y.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ v.val lam)
  have hxy (f : X.obj →ₗ[U] Y.obj) : f = 0 := by
    rcases f.bijective_or_eq_zero with hb | hz
    · let e : X ≅ Y := ObjectProperty.isoMk _ (LinearEquiv.ofBijective f hb).toModuleIso
      exact (hw (hv.of_iso (T.mapIso e))).elim
    · exact hz
  obtain ⟨e⟩ := (TranslationWallHeadSocle.head_and_socle H Δ lam mu hd hm hf w hw).1
  have hQ : IsCoatom Q := isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
  have hk := LinearMap.isCoatom_ker_of_surjective hp
  have heq : p.ker = Q := (hQ.le_iff_eq hk.ne_top).mp (sInf_le hk)
  let eKer : (LinearMap.ker p →ₗ[U] Y.obj) ≃ₗ[K] (Q →ₗ[U] Y.obj) := by
    rw [heq]
  obtain ⟨eExt⟩ := TranslationWallExt.extOne_equiv_radicalHom H Δ lam mu hd hm hf w v hw hv
  exact ⟨(homMiddleEquiv i p h hxy).trans (eKer.trans eExt.symm)⟩

end BGG.VoganWallHom