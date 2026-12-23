import BGG.CategoryO.TranslationWallWord

/-! A nonempty word of integral wall crossings annihilates the finite
dimensional dominant simple. This distinguishes the two possible inputs
in the last exercise of §7.16. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationWallWord
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
open CategoryO TranslationFunctors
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

local notation "T" => translation H Δ


open TranslationIntegralEquivalence TranslationSimpleWallWeight Weight
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
variable (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
local notation "A" => orbitSimple H Δ lam 1
local notation "C" => CentralCategory H Δ (Center.centralCharacter H Δ lam)

theorem atSimple_kills_dominant (i : Δ.support) :
    IsZero ((atSimple H Δ lam hd i).obj (A)) := by
  let mu := wallWeight H Δ lam i
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let hm := wall_integral H Δ lam hl i
  obtain ⟨hf,hi,hu⟩ := setup H Δ lam hd i
  have hz : IsZero ((T lam mu (Center.integralWeight_sub H Δ hm hl)).obj (A)) := by
    by_contra hn
    have he := (TranslationSingleWall.nonzero_iff_length_decreases H Δ lam mu hd hm i hf hi hu 1).mp hn
    rw [weylLength_one] at he
    exact Nat.not_lt_zero _ he
  exact (T mu lam (Center.integralWeight_sub H Δ hl hm)).map_isZero hz

theorem word_preserves_zero (l : List Δ.support) (X : C) (hx : IsZero X) :
    IsZero ((word H Δ lam hd l).obj X) := by
  induction l generalizing X with
  | nil => exact hx
  | cons i l ih =>
    obtain ⟨hc,_⟩ := atSimple_exact H Δ lam hd i
    let : (atSimple H Δ lam hd i).Additive :=
      (atSimple H Δ lam hd i).additive_of_preserves_binary_products
    exact ih _ ((atSimple H Δ lam hd i).map_isZero hx)

theorem word_kills_dominant (l : List Δ.support) (hl : l ≠ []) :
    IsZero ((word H Δ lam hd l).obj (A)) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons i l => exact word_preserves_zero H Δ lam hd l _ (atSimple_kills_dominant H Δ lam hd i)

end BGG.TranslationWallWord
