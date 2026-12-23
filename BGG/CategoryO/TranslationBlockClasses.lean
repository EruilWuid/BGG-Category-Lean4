import BGG.CategoryO.TranslationRootCosetBlock
import BGG.CategoryO.FullSubcategoryKZero

/-! The precise joint blocks and the classes of their Verma modules
and simples, including for nonintegral central characters. -/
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


abbrev KZero (lam : Wt) := FullSubcategoryKZero.Group (propB lam)

def classOf (lam : Wt) (M : B lam) : KZero H Δ lam := FullSubcategoryKZero.cls _ M

theorem simple_pure (lam : Wt) (w : W)
    (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) : propB lam (S lam w) := by
  have h := orbitSimple_pure H Δ lam w
  rw [(dot_coset_iff H Δ lam w).mpr hw] at h
  exact h

theorem verma_pure (lam : Wt) (w : W)
    (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) : propB lam (V lam w) := by
  let ν := dot w.val lam
  let A := V lam w
  have hr := rootCosetSubmodule_eq_top_of_cyclic_weight H ν (Verma.generator H Δ ν)
    (HighestWeightQuotient.cartan_generator H (nPos H Δ) ν)
    (HighestWeightQuotient.cyclic H (nPos H Δ) ν)
  rw [show rootCosetOf H ν = rootCosetOf H lam from (dot_coset_iff H Δ lam w).mpr hw] at hr
  have hc : Center.centralCharacterSpace (M:=A.obj) (χ lam) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ A)
  change Center.rootCentralComponent (M:=A.obj) H (rootCosetOf H lam,χ lam) = ⊤
  unfold Center.rootCentralComponent
  change rootCosetSubmodule (M:=A.obj) H (rootCosetOf H lam) = ⊤ at hr
  rw [hr,hc,inf_top_eq]

def verma (lam : Wt) (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    B lam := ⟨V lam w,verma_pure H Δ lam w hw⟩

def simple (lam : Wt) (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    B lam := ⟨S lam w,simple_pure H Δ lam w hw⟩

omit [IsAlgClosed K] in
theorem compatible_label (lam mu : Wt) (h : Center.IntegralWeight H Δ (mu-lam))
    (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    w.val ∈ rootCosetStabilizer H (mu+ρ) := by
  have he : mu+ρ-(lam+ρ) = mu-lam := by abel
  rw [← rootCosetStabilizer_eq_of_compatible H Δ (lam+ρ) (mu+ρ) (he.symm ▸ h)]
  exact hw

end BGG.TranslationBlockClasses
