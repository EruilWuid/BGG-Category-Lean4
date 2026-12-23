import BGG.CategoryO.DominantTensorHom
import BGG.CategoryO.RestrictedDualExt

/-! Transposing a Hom space from a projective Verma computes the
corresponding flag multiplicity of the target. -/
set_option Elab.async false
noncomputable section
namespace BGG.SocleCount
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO ProjectiveClassification Weight
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "dot" => Center.dotAction H Δ
local notation "V" => vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "P₀" => P H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000


open CategoryTheory.Abelian
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
local notation "D" => CategoryODuality.obj H Δ (τ) (hτ)

def transposeEquiv (X Y : O) : (X ⟶ D Y) ≃ₗ[K] (Y ⟶ D X) := by
  let e := CategoryODuality.extDual H Δ X (D Y) 0
  let u := CategoryODuality.evalIso H Δ (τ) (hτ) Y
  let h := CategoryODuality.changeObjects H Δ (D (D Y)) (D X) u.symm (Iso.refl _) 0
  exact (Ext.linearEquiv₀ (R:=K)).symm.trans (e.trans (h.trans (Ext.linearEquiv₀ (R:=K))))

theorem dimension (d : Wt) (hd : Verma.ShiftedDominant H Δ d)
    (Y : O) (F : VermaFiltration (M:=Y.obj) H Δ) :
    finrank K (V d ⟶ Y) = F.multiplicity d := by
  let : Projective (V d) := (verma_projective_iff_shiftedDominant H Δ d).mpr hd
  refine (projective_hom_dual H Δ (V d) Y).trans ?_
  refine (transposeEquiv H Δ (V d) Y).finrank_eq.trans ?_
  exact StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ (τ) (hτ) Y F d

end BGG.SocleCount
