import BGG.CategoryO.TranslationRootCosetFacet
import BGG.CategoryO.TranslationDualVerma

/-! Translation of actual Verma modules for compatible weights, including nonintegral ones. -/

noncomputable section

namespace BGG.TranslationRootCosetVerma

open CategoryTheory BGG.CategoryO Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.Weight BGG.TranslationFunctors BGG.TranslationVermaFiltration
open BGG.TranslationRootCosetFacet BGG.Verma BGG.Verma.FiniteSimpleRationalNorm
open BGG.Weight.RationalIntegralSubsystem
open scoped Classical ModuleCat.Algebra
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] simpleLieRingModule simpleLieModule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "P" => rationalPairing H
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- All occurring weights of the same highest-weight simple have a common root-lattice coset. -/
theorem coset_of_character_ne_zero (η θ : H →ₗ[K] K)
    (hθ : weightCharacter (M := SimpleQuotient H Δ η) θ ≠ 0) :
    rootCosetOf H θ = rootCosetOf H η := by
  have hle : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) θ η :=
    not_not.mp (fun h => hθ (simple_character_eq_zero_of_not_le H Δ η θ h))
  exact (coset_eq_of_weightLE H Δ hle).symm

/-- For any compatible source and target in the specified relative face position, the
actual translated Verma is the Verma at the simultaneous dot translate of the target. -/
theorem translated_verma (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (system H (lam+ρ)).Base)
    (hf : InFace H Δ lam mu C) (w : W) :
    Nonempty ((translation H Δ lam mu h).obj
      (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))) ≅
      blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))) := by
  let η := representative H Δ lam mu h
  have hd := representative_dominant H Δ lam mu h
  letI := simpleQuotient_finite_of_dominantIntegral H Δ η hd
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  let a' : W := ⟨a.val,Center.simpleReflectionGroup_le_weylGroup H Δ a.property⟩
  have hdiff : Center.dotAction H Δ w.val mu - Center.dotAction H Δ w.val lam = w • (mu-lam) := by
    change (w • (mu+ρ)-ρ) - (w • (lam+ρ)-ρ) = _
    simp only [smul_sub,smul_add]
    abel
  have he (v : W) : (v*a'⁻¹) • η = v • (mu-lam) := by
    change (v*a'⁻¹) • (a' • (mu-lam)) = _
    rw [mul_smul,inv_smul_smul]
  have hext (v : W) : weightCharacter (M:=SimpleQuotient H Δ η) (v • (mu-lam)) = 1 := by
    rw [← he v]
    exact simple_character_extremal H Δ η hd _
  apply iso_of_single_retained H Δ (SimpleQuotient H Δ η) _ _ _ _
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  · rw [TranslationIntegralFacet.factorCharacter_simple H Δ η _ hd,hdiff,hext]
  · intro ν hν hne
    rw [TranslationIntegralFacet.factorCharacter_simple H Δ η _ hd]
    by_contra hn
    obtain ⟨g,hg⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ν mu).mp hν
    let θ := w⁻¹ • (ν-Center.dotAction H Δ w.val lam)
    have hθ : weightCharacter (M:=SimpleQuotient H Δ η) θ ≠ 0 := by
      change weightCharacter (M:=SimpleQuotient H Δ η) (w⁻¹ • _) ≠ 0
      rwa [WeightReflection.weightCharacter_weyl]
    have hδ : weightCharacter (M:=SimpleQuotient H Δ η) (mu-lam) ≠ 0 := by
      have h1 := hext (1 : W)
      rw [one_smul] at h1
      rw [h1]
      exact one_ne_zero
    have hcos : rootCosetOf H (lam+θ) = rootCosetOf H mu := by
      rw [map_add,coset_of_character_ne_zero H Δ η θ hθ,
        ← coset_of_character_ne_zero H Δ η (mu-lam) hδ, ← map_add, show lam + (mu-lam) = mu by abel]
    have hdot : lam + θ = Center.dotAction H Δ (w⁻¹*g).val mu := by
      dsimp only [θ]
      rw [← hg]
      change lam + w⁻¹ • ((g • (mu+ρ)-ρ) - (w • (lam+ρ)-ρ)) = (w⁻¹*g) • (mu+ρ)-ρ
      simp only [smul_sub,inv_smul_smul,mul_smul]
      abel
    have hc : Center.centralCharacter H Δ (lam+θ) = Center.centralCharacter H Δ mu := by
      rw [hdot]
      exact AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (w⁻¹*g) mu)
    obtain ⟨u,hu,hdot'⟩ := (central_and_coset_eq_iff_stabilizer_dot H Δ (lam+θ) mu).mp ⟨hc,hcos⟩
    have hu' : u ∈ rootCosetStabilizer H (lam+ρ) := by
      rw [rootCosetStabilizer_add_rho,rootCosetStabilizer_eq_of_compatible H Δ lam mu h]
      exact hu
    have hk := key H Δ B lam mu θ h C hf hθ ⟨u,hu'⟩ hdot'.symm
    have hw := congrArg (fun z : H →ₗ[K] K => w • z) hk
    change w • (w⁻¹ • (ν-Center.dotAction H Δ w.val lam)) = w • (mu-lam) at hw
    rw [smul_inv_smul,← hdiff] at hw
    exact hne (sub_left_inj.mp hw)

/-- The corresponding restricted-dual Verma translates by the same weight formula. -/
theorem translated_dual_verma (τ : LieAntiInvolution K L) (hτ : ∀ a : H, τ.toLinearMap a = a)
    (B : (P).Base) (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    Nonempty ((translation H Δ lam mu h).obj (TranslationDualVerma.dualVerma H Δ τ hτ lam w) ≅
      TranslationDualVerma.dualVerma H Δ τ hτ mu w) := by
  let A := blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  obtain ⟨e⟩ := translated_verma H Δ B lam mu h C hf w
  exact ⟨(TranslationDuality.translationDualIso H Δ τ hτ lam mu h).app (Opposite.op A) ≪≫
    (CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ mu)).mapIso e.symm.op⟩

end BGG.TranslationRootCosetVerma