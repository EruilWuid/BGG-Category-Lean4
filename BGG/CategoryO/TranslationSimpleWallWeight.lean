import BGG.CategoryO.TranslationSingleWall

/-! An actual compatible integral weight on each single wall of a regular integral chamber. -/

noncomputable section

namespace BGG.TranslationSimpleWallWeight

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Verma.FiniteSimpleRationalNorm Weight.RationalRootBaseTransport Weight.RationalWeylDistance
open scoped Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Zero one shifted simple-coroot coordinate by subtracting its fundamental weight. -/
def wallWeight (lam : H →ₗ[K] K) (i : Δ.support) : H →ₗ[K] K :=
  lam - (lam + Center.rho H Δ) ((rootSystem H).coroot i) • (Center.cartanBasis H Δ).coord i

private theorem coroot_eq_h (j : Δ.support) : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
  (Subtype.ext (generatorBasis_h H Δ j)).symm

private theorem fundamental_eval (i j : Δ.support) :
    (Center.cartanBasis H Δ).coord i ((rootSystem H).coroot j) = if j = i then 1 else 0 := by
  rw [coroot_eq_h H Δ j, ← Center.cartanBasis_apply H Δ j, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] <;>
    (by_cases h : j = i <;> simp [h, Ne.symm h])

/-- The selected coordinate is zero and all other shifted coordinates stay fixed. -/
theorem wall_shifted_eval (lam : H →ₗ[K] K) (i j : Δ.support) :
    (wallWeight H Δ lam i + Center.rho H Δ) ((rootSystem H).coroot j) =
      if j = i then 0 else (lam + Center.rho H Δ) ((rootSystem H).coroot j) := by
  simp only [wallWeight, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    RingHom.id_apply, fundamental_eval, smul_eq_mul]
  split_ifs with h
  · subst j
    ring
  · ring

private theorem rho_eval (j : Δ.support) : Center.rho H Δ ((rootSystem H).coroot j) = 1 := by
  rw [coroot_eq_h H Δ j]
  exact Center.rho_coroot H Δ j

/-- Selecting a wall preserves integrality of the translation data. -/
theorem wall_integral (lam : H →ₗ[K] K) (hl : Center.IntegralWeight H Δ lam) (i : Δ.support) :
    Center.IntegralWeight H Δ (wallWeight H Δ lam i) := by
  intro j
  rw [← coroot_eq_h H Δ j]
  have he := wall_shifted_eval H Δ lam i j
  by_cases hj : j = i
  · subst j
    refine ⟨-1, ?_⟩
    simp only [if_pos rfl, LinearMap.add_apply, rho_eval H Δ i] at he
    simpa using eq_neg_of_add_eq_zero_left he
  · obtain ⟨z,hz⟩ := hl j
    rw [← coroot_eq_h H Δ j] at hz
    simp only [if_neg hj, LinearMap.add_apply] at he
    exact ⟨z,(add_right_cancel he).trans hz⟩

private theorem shifted_coroot_cast (lam : H →ₗ[K] K) (hl : Center.IntegralWeight H Δ lam)
    (j : Δ.support) : algebraMap ℚ K ((rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ lam hl)) =
      (lam + Center.rho H Δ) ((rootSystem H).coroot j) :=
  (rootSystem H).restrictScalars_toLinearMap_apply_apply ℚ (TranslationIntegralFacet.shifted H Δ lam hl)
    ((rootSystem H).corootSpanMem ℚ j)

/-- Each simple wall of a dominant integral chamber has an actual compatible weight lying on
that wall alone. -/
theorem setup (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let mu := wallWeight H Δ lam i
    let hm := wall_integral H Δ lam hl i
    InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam hl) (TranslationIntegralFacet.shifted H Δ mu hm) ∧
    (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0 ∧
    (∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = i) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let mu := wallWeight H Δ lam i
  let hm := wall_integral H Δ lam hl i
  let x := TranslationIntegralFacet.shifted H Δ lam hl
  let y := TranslationIntegralFacet.shifted H Δ mu hm
  have hx (j : Δ.support) : 0 < (rationalPairing H).coroot' j x := by
    obtain ⟨m,h⟩ := hd j
    have hm' : lam ((rootSystem H).coroot j) = (m : K) := by simpa only [coroot_eq_h H Δ j] using h
    have he : (rationalPairing H).coroot' j x = (m : ℚ)+1 := by
      apply FaithfulSMul.algebraMap_injective ℚ K
      change algebraMap ℚ K ((rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ lam hl)) = _
      rw [shifted_coroot_cast H Δ lam hl j, LinearMap.add_apply, hm', rho_eval]
      simp
    rw [he]
    positivity
  have hy (j : Δ.support) : (rationalPairing H).coroot' j y = if j = i then 0 else (rationalPairing H).coroot' j x := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    change algebraMap ℚ K ((rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm)) = _
    rw [shifted_coroot_cast H Δ mu hm j]
    change (wallWeight H Δ lam i + Center.rho H Δ) ((rootSystem H).coroot j) = _
    rw [wall_shifted_eval]
    split_ifs
    · exact (map_zero (algebraMap ℚ K)).symm
    · exact (shifted_coroot_cast H Δ lam hl j).symm
  change InFaceClosure (rationalPairing H) (base (rootSystem H) Δ) x y ∧
    (rationalPairing H).coroot' i y = 0 ∧ (∀ j : Δ.support, (rationalPairing H).coroot' j y = 0 → j = i)
  refine ⟨⟨fun j => (hx j).le, ?_, fun j h => ((ne_of_gt (hx j)) h).elim⟩, ?_, ?_⟩
  · intro j
    rw [hy j]
    split_ifs
    · exact le_rfl
    · exact (hx j).le
  · rw [hy i, if_pos rfl]
  · intro j hj
    by_contra he
    rw [hy j, if_neg he] at hj
    exact (ne_of_gt (hx j)) hj

end BGG.TranslationSimpleWallWeight
