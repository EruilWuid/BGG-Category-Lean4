import BGG.Examples.Sl3.SingularVermaChain
import BGG.Verma.AntidominantIntegralFlag
import BGG.Verma.RootEmbeddingDensity

/-! Actual Verma composition factors on the second singular wall in type A₂. -/

noncomputable section

namespace BGG.Examples.Sl3

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local notation "ρ" => BGG.Center.rho cartan standardBase
local notation "Wt" => (cartan →ₗ[ℂ] ℂ)

/-- The representatives on the second simple wall are the identity, the first reflection,
and the second reflection followed by the first. -/
def betaWallWeight (lam : Wt) (i : Fin 3) : Wt := orbitWeight lam (![0,1,4] i)

/-- Collapse the six Weyl labels on the second wall to their distinct orbit labels. -/
def betaWallRepresentative (i : Fin 6) : Fin 3 := ![0,1,0,1,2,2] i

/-- At the second wall, these are the negative simple-root coordinates from the orbit top. -/
def betaWallPositions (a : ℕ) (i : Fin 3) : ℕ × ℕ := ![(a,a),(0,a),(0,0)] i

variable (lam : Wt) (a : ℕ) (hα : (lam+ρ) (matrixCoroot 0 1) = -(a : ℂ))
  (hβ : (lam+ρ) (matrixCoroot 1 2) = 0)

include hα hβ in
/-- The explicit Weyl orbit collapses to the indicated three labels. -/
theorem orbitWeight_eq_betaWall (i : Fin 6) :
    orbitWeight lam i = betaWallWeight lam (betaWallRepresentative i) := by
  have h := orbitWeight_coordinates lam (a : ℂ) 0 hα (by simpa using hβ)
  rw [betaWallWeight,h,h]
  fin_cases i <;> simp [betaWallRepresentative,orbitIncrement,simpleWeight]

include hα hβ in
/-- Positions are measured from the upper orbit weight in negative simple coordinates. -/
theorem betaWallWeight_from_top (i : Fin 3) :
    betaWallWeight lam i = betaWallWeight lam 2 +
      negativeSimpleWeight (betaWallPositions a i).1 (betaWallPositions a i).2 := by
  have h := orbitWeight_coordinates lam (a : ℂ) 0 hα (by simpa using hβ)
  rw [betaWallWeight,betaWallWeight,h,h]
  fin_cases i <;> ext x <;> simp [betaWallPositions,orbitIncrement,negativeSimpleWeight,simpleWeight] <;> ring

include hα hβ in
/-- A strictly negative first coroot pairing gives three different labels. -/
theorem betaWallWeight_injective (ha : 0 < a) : Function.Injective (betaWallWeight lam) := by
  intro i j hij
  rw [betaWallWeight_from_top lam a hα hβ i,betaWallWeight_from_top lam a hα hβ j,
    add_right_inj,negativeSimpleWeight_eq_iff] at hij
  fin_cases i <;> fin_cases j <;> simp_all [betaWallPositions] <;> omega

include hα hβ in
private theorem beta_middle_embeds_top :
    BGG.Verma.Embeds cartan standardBase (betaWallWeight lam 1) (betaWallWeight lam 2) := by
  have h := orbitWeight_coordinates lam (a : ℂ) 0 hα (by simpa using hβ)
  have ht : betaWallWeight lam 2 = lam + simpleWeight (a : ℂ) (a : ℂ) := by
    simpa [betaWallWeight,orbitIncrement] using h 4
  have hm : betaWallWeight lam 1 = lam + simpleWeight (a : ℂ) 0 := by
    simpa [betaWallWeight,orbitIncrement] using h 1
  have hc : (betaWallWeight lam 2 + ρ) (matrixCoroot 1 2) = (a : ℂ) := by
    rw [ht,add_right_comm lam (simpleWeight (a : ℂ) (a : ℂ)) ρ]
    change (lam+ρ) (matrixCoroot 1 2) + simpleWeight (a : ℂ) (a : ℂ) (matrixCoroot 1 2) = _
    rw [hβ]
    simp [simpleWeight,rootWeight_matrixCoroot] <;> ring
  let root := matrixRoot 1 2 (by decide)
  have hroot : standardBase.IsPos root := standardBase.isPos_of_mem_support
    (show root ∈ standardBase.support by simp [root,standardBase,simpleSupport])
  have he := BGG.Verma.embeds_rootDot_of_nat cartan standardBase (betaWallWeight lam 2) root hroot a
    (by simpa only [root,rootSystem_coroot_apply,coroot_matrixRoot] using hc)
  have hdot : BGG.Center.dotAction cartan standardBase (RootPairing.Equiv.reflection (rootSystem cartan) root)
      (betaWallWeight lam 2) = betaWallWeight lam 1 := by
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 1).val (betaWallWeight lam 2) = _
    rw [dot_simple_one,hc,ht,hm]
    ext x
    simp [simpleWeight] <;> ring
  simpa only [hdot] using he

include hα hβ in
/-- The second-wall Verma composition factors have the same triangular multiplicity table. -/
theorem betaWallMultiplicity_table (ha : 0 < a)
    (hint : BGG.Center.IntegralWeight cartan standardBase lam)
    (hanti : ∀ r : cartan.root, standardBase.IsPos r → ∀ n : ℕ, 0 < n →
      (lam+ρ) ((rootSystem cartan).coroot r) ≠ (n : ℂ)) (i j : Fin 3) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (betaWallWeight lam i))
      (betaWallWeight lam j) = if j ≤ i then 1 else 0 := by
  apply singular_chain_table (betaWallWeight lam) (betaWallPositions a)
    (betaWallWeight_from_top lam a hα hβ) _ (by simp [betaWallPositions]) _
    (beta_middle_embeds_top lam a hα hβ)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [betaWallPositions,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
        Nat.not_le_of_lt ha,Fin.lt_def]
  · intro k
    have hzero : betaWallWeight lam 0 = lam := by
      simp [betaWallWeight,orbitWeight,weylElement,BGG.Center.dotAction]
    rw [hzero]
    exact BGG.Verma.antidominantIntegral_multiplicity_eq_one cartan standardBase lam hint hanti
      (weylElement (![0,1,4] k))

include hα hβ in
/-- No simple constituent from outside the second-wall orbit occurs. -/
theorem betaWallMultiplicity_off_orbit (i : Fin 3) (ν : Wt)
    (hn : ∀ j : Fin 3, ν ≠ betaWallWeight lam j) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (betaWallWeight lam i)) ν = 0 := by
  let μ := betaWallWeight lam i
  let hM := BGG.Verma.isInCategoryO cartan standardBase μ
  have hnonneg := BGG.characterMultiplicity_nonneg cartan standardBase hM ν
  by_contra hz
  have hp : 0 < BGG.characterMultiplicity cartan standardBase hM ν := by omega
  obtain ⟨w,hw⟩ := BGG.Verma.exists_dotAction_of_characterMultiplicity_pos cartan standardBase μ ν hp
  let k : Fin 6 := ![0,1,4] i
  obtain ⟨j,hj⟩ := weylElement_surjective (w * weylElement k)
  apply hn (betaWallRepresentative j)
  rw [← orbitWeight_eq_betaWall lam a hα hβ j,orbitWeight,hj]
  change ν = BGG.Center.dotAction cartan standardBase (w.val * (weylElement k).val) lam
  rw [BGG.Center.dotAction_mul]
  exact hw.symm

end BGG.Examples.Sl3