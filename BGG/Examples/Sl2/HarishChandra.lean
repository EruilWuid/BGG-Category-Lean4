import BGG.Examples.Sl2.Casimir
import BGG.Examples.Sl2.Linkage
import BGG.Center.TwistedHarishChandra

/-! The actual rank one Casimir example of §§1.8–1.10. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
local notation "Δ" => standardBase
local notation "w" => diagonalWeight
local notation "Z" => UniversalEnvelopingAlgebra.ι ℂ hInDiagonal
local notation "U" => BGG.Sl2.Verma.U
local notation "UH" => UniversalEnvelopingAlgebra ℂ diagonalSubalgebra
local notation "ρ" => rho H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000


theorem casimir_central_value (z : ℂ) :
    centralCharacter H Δ (w z) centralCasimir = (z+1)^2-1 := by
  rw [centralCharacter_casimir,eigenvalue]
  ring

theorem casimir_unshifted_image :
    harishChandraHom H Δ centralCasimir = (Z)^2 + (2:ℂ) • (Z) := by
  apply cartan_ext_shifted_dominant H Δ
  intro μ _
  obtain ⟨z,hz⟩ := diagonalWeight_surjective (μ+ρ)
  rw [← hz]
  change centralCharacter H Δ (w z) centralCasimir = _
  rw [centralCharacter_casimir,eigenvalue,map_add,map_pow,map_smul,
    cartanEvaluation_iota,diagonalWeight_h,smul_eq_mul]

theorem casimir_twisted_image :
    twistedHarishChandraHom H Δ centralCasimir = (Z)^2 - 1 := by
  apply cartan_ext_shifted_dominant H Δ
  intro μ _
  rw [centralCharacter_twisted_eval]
  obtain ⟨z,rfl⟩ := diagonalWeight_surjective μ
  rw [casimir_central_value,map_sub,map_pow,map_one,cartanEvaluation_iota,
    LinearMap.add_apply,diagonalWeight_h,rho_h]

theorem casimir_twisted_polynomial :
    cartanPolynomial H Δ (twistedHarishChandraHom H Δ centralCasimir) =
      MvPolynomial.X simpleIndex ^ 2 - 1 := by
  have he : cartanBasis H Δ simpleIndex = hInDiagonal :=
    (cartanBasis_apply H Δ simpleIndex).trans (h_simple simpleIndex)
  rw [casimir_twisted_image,map_sub,map_pow,map_one,cartanPolynomial_iota,← he,
    cartanPolynomialGenerator,Module.Basis.constr_basis]

theorem casimir_separates_orbits (a b : ℂ) :
    centralCharacter H Δ (w a) centralCasimir = centralCharacter H Δ (w b) centralCasimir ↔
      a = b ∨ a = -b-2 := by
  rw [casimir_central_value,casimir_central_value,sub_left_inj,sq_eq_sq_iff_eq_or_eq_neg,
    add_left_inj]
  constructor
  · rintro (he|he)
    · exact Or.inl he
    · exact Or.inr (by linear_combination he)
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by ring)

theorem character_eq_iff_casimir (a b : ℂ) :
    centralCharacter H Δ (w a) = centralCharacter H Δ (w b) ↔
      centralCharacter H Δ (w a) centralCasimir = centralCharacter H Δ (w b) centralCasimir := by
  constructor
  · exact fun h => by rw [h]
  · rw [casimir_separates_orbits,central_fiber]
    rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

end BGG.Sl2
