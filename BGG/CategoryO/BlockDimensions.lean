import BGG.CategoryO.IntegralBlockGlobalDimension
import BGG.CategoryO.RegularSimpleProjectiveDimension
import BGG.CategoryO.TranslationVermaFiltration
import BGG.CategoryO.TranslationIntegralEquivalence

/-! Humphreys §6.9. The projective dimensions of the standard and the
simple are computed in the block itself, including the principal block. -/
set_option Elab.async false
noncomputable section
namespace BGG.BlockDimensions
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open TranslationVermaFiltration TranslationIntegralEquivalence
universe u v

theorem inequalities {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}
    (h : S.ShortExact) :
    projectiveDimension S.X₁ + 1 ≤ (projectiveDimension S.X₂ + 1) ⊔ projectiveDimension S.X₃ ∧
    projectiveDimension S.X₂ ≤ projectiveDimension S.X₁ ⊔ projectiveDimension S.X₃ ∧
    projectiveDimension S.X₃ ≤ projectiveDimension S.X₂ ⊔ (projectiveDimension S.X₁ + 1) :=
  ⟨h.projectiveDimension_X₁_succ_le_sup,h.projectiveDimension_X₂_le_sup,
    h.projectiveDimension_X₃_le_sup⟩

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "len" => weylLength H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem orbit_dimensions (lam : H →ₗ[K] K) (h : DominantIntegral H Δ lam) (w : W) :
    projectiveDimension (orbitVerma H Δ lam w) = (len w : ℕ) ∧
    projectiveDimension (orbitSimple H Δ lam w) = (2 * len w₀ - len w : ℕ) := by
  constructor
  · rw [IntegralBlockGlobalDimension.projectiveDimension_eq H Δ]
    exact BGGVermaDimension.projectiveDimension_eq H Δ lam h w
  · rw [IntegralBlockGlobalDimension.projectiveDimension_eq H Δ]
    exact RegularSimpleProjectiveDimension.simple_projectiveDimension_eq H Δ lam h w

theorem principal_dimensions (w : W) :
    projectiveDimension (orbitVerma H Δ 0 w) = (len w : ℕ) ∧
    projectiveDimension (orbitSimple H Δ 0 w) = (2 * len w₀ - len w : ℕ) :=
  orbit_dimensions H Δ 0 (fun _ => ⟨0,by simp⟩) w

end BGG.BlockDimensions
