import BGG.CategoryO.TranslationRootCosetVerma
import BGG.CategoryO.TranslationReverseVerma

/-! Actual standard filtrations under translation and reverse translation for compatible weights. -/

noncomputable section

namespace BGG.TranslationRootCosetFlag

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO BGG.Verma TranslationFunctors TranslationVermaFiltration
open Weight.RationalIntegralSubsystem TranslationRootCosetFacet FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => rationalPairing H
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Tensor

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

local instance tensorU (N : Type u) [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N] :
    Module U (E ⊗[K] N) := tensorEnvelopingModule (K := K) (L := L)

/-- The actual tensor with a finite-dimensional factor preserves existence of Verma flags. -/
theorem tensor_flag {M : Type u} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] (F : VermaFiltration (M := M) H Δ) :
    Nonempty (VermaFiltration (M := E ⊗[K] M) H Δ) := by
  have hs (j : ℕ) (hj : j ≤ F.length) : Nonempty (VermaFiltration (M := E ⊗[K] (F.step j)) H Δ) := by
    induction j with
    | zero =>
      haveI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
      exact ⟨StandardFiltration.ofSubsingleton⟩
    | succ j ih =>
      let i : Fin F.length := ⟨j,by omega⟩
      let Q := (F.step j).comap (F.step (j+1)).subtype
      let f := Submodule.inclusion (F.step_le_successor j)
      let p := (F.factor i).toLinearMap.comp Q.mkQ
      have hf := Submodule.inclusion_injective (F.step_le_successor j)
      have hp := (F.factor i).surjective.comp Q.mkQ_surjective
      have he : Function.Exact f p := by
        intro x
        change F.factor i (Q.mkQ x) = 0 ↔ ∃ y, f y = x
        rw [(F.factor i).map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun hx => ⟨⟨x.val,hx⟩, Subtype.ext rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
      obtain ⟨G⟩ := ih (by omega)
      obtain ⟨R,_,_⟩ := Verma.exists_finite_tensorVermaFiltration_with_multiplicities
        (E := E) H Δ (F.label i)
      let f' := tensorEnvelopingMap (LinearMap.id (R := U) (M := E)) f
      let p' := tensorEnvelopingMap (LinearMap.id (R := U) (M := E)) p
      have hf' : Function.Injective f' := by
        change Function.Injective ((f.restrictScalars K).lTensor E)
        exact Module.Flat.lTensor_preserves_injective_linearMap _ hf
      have hp' : Function.Surjective p' := tensorEnvelopingMap_surjective_left p hp
      have he' : Function.Exact f' p' := tensorEnvelopingMap_exact_left f p he
      exact ⟨StandardFiltration.ofExact G R f' p' hf' hp' he'⟩
  obtain ⟨G⟩ := hs F.length le_rfl
  let e := LinearEquiv.ofTop (F.step F.length) F.exhaustive
  exact ⟨G.transport (tensorEnvelopingEquiv (LinearEquiv.refl U E) e)⟩

end Tensor

/-- The actual forward translation preserves existence of Verma flags. -/
theorem translation_flag (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (F : VermaFiltration (M := X.obj) H Δ) :
    Nonempty (VermaFiltration (M := ((translation H Δ lam mu h).obj X).obj) H Δ) := by
  let ν := representative H Δ lam mu h
  let E := SimpleQuotient H Δ ν
  letI : Module.Finite K E := simpleQuotient_finite_of_dominantIntegral H Δ ν (representative_dominant H Δ lam mu h)
  let Y := (tensorFunctor H Δ E).obj ((centralCategoryToO H Δ (Center.centralCharacter H Δ lam)).obj X)
  obtain ⟨G⟩ : Nonempty (VermaFiltration (M := Y.obj) H Δ) := tensor_flag H Δ E F
  obtain ⟨R,_⟩ := CentralProjectionFullFlag.exists_projectedFlag H Δ (Center.centralCharacter H Δ mu)
    Y.property G
  exact ⟨R⟩

/-- The reverse translation of a Verma has a standard flag with one factor for each
distinct source weight in the target dot-weight fiber. -/
theorem reverse_flag (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    let V := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam h').obj V
    ∃ F : VermaFiltration (M := N.obj) H Δ,
      (∀ v : W, F.multiplicity (Center.dotAction H Δ v.val lam) =
        if Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu then 1 else 0) ∧
      ∀ η, F.multiplicity η ≠ 0 → ∃ v : W, Center.dotAction H Δ v.val lam = η :=
  TranslationReverseVerma.exists_fiber_flag_of_forward_verma H Δ lam mu h h'
    (TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf) w

end BGG.TranslationRootCosetFlag