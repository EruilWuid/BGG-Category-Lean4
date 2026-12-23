import BGG.Examples.Sl3.SingularVermaChain
import BGG.Verma.AntidominantIntegralFlag
import BGG.Verma.RootEmbeddingDensity

/-! The three actual Verma characters on the first singular wall in type A₂. -/

noncomputable section

namespace BGG.Examples.Sl3

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local notation "ρ" => BGG.Center.rho cartan standardBase
local notation "Wt" => (cartan →ₗ[ℂ] ℂ)

/-- The three representatives `1`, `s₂`, `s₁s₂` of the first singular orbit. -/
def singularOrbitWeight (lam : Wt) (i : Fin 3) : Wt :=
  orbitWeight lam (![0, 2, 3] i)

/-- Collapse a Weyl label to its orbit label on the first simple wall. -/
def alphaWallRepresentative (i : Fin 6) : Fin 3 := ![0, 0, 1, 2, 1, 2] i

variable (lam : Wt) (b : ℕ) (hα : (lam + ρ) (matrixCoroot 0 1) = 0)
  (hβ : (lam + ρ) (matrixCoroot 1 2) = -(b : ℂ))

include hα hβ in
/-- On the first simple wall the six dot-action values reduce to the three listed representatives. -/
theorem orbitWeight_eq_alphaWall (i : Fin 6) :
    orbitWeight lam i = singularOrbitWeight lam (alphaWallRepresentative i) := by
  have h := orbitWeight_coordinates lam 0 (b : ℂ) (by simpa using hα) hβ
  rw [singularOrbitWeight, h, h]
  fin_cases i <;> simp [alphaWallRepresentative, orbitIncrement, simpleWeight]

/-- The differences from the top weight, measured in negative simple roots. -/
def singularPositions (b : ℕ) (i : Fin 3) : ℕ × ℕ := ![(b,b), (b,0), (0,0)] i

private theorem singularPositions_not_le (hb : 0 < b) (i j : Fin 3) (hij : i < j) :
    ¬ ((singularPositions b i).1 ≤ (singularPositions b j).1 ∧
      (singularPositions b i).2 ≤ (singularPositions b j).2) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [singularPositions, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.not_le_of_lt hb, Fin.lt_def]

include hα hβ in
/-- Measure the three labels downwards from the largest label in negative simple-root coordinates. -/
theorem singularOrbitWeight_from_top (i : Fin 3) :
    singularOrbitWeight lam i = singularOrbitWeight lam 2 +
      negativeSimpleWeight (singularPositions b i).1 (singularPositions b i).2 := by
  have h := orbitWeight_coordinates lam 0 (b : ℂ) (by simpa using hα) hβ
  rw [singularOrbitWeight, singularOrbitWeight, h, h]
  fin_cases i <;> ext x <;> simp [singularPositions, orbitIncrement, negativeSimpleWeight, simpleWeight] <;> ring

include hα hβ in
/-- If the second simple coroot pairing is negative, the three orbit labels are distinct. -/
theorem singularOrbitWeight_injective (hb : 0 < b) : Function.Injective (singularOrbitWeight lam) := by
  intro i j hij
  rw [singularOrbitWeight_from_top lam b hα hβ i, singularOrbitWeight_from_top lam b hα hβ j,
    add_right_inj, negativeSimpleWeight_eq_iff] at hij
  fin_cases i <;> fin_cases j <;> simp_all [singularPositions] <;> omega

include hα hβ in
/-- Every actual simple constituent is one of the three singular dot-orbit labels. -/
theorem singularMultiplicity_eq_zero_off_orbit (i : Fin 3) (ν : Wt)
    (hn : ∀ j : Fin 3, ν ≠ singularOrbitWeight lam j) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (singularOrbitWeight lam i)) ν = 0 := by
  let μ := singularOrbitWeight lam i
  let hM := BGG.Verma.isInCategoryO cartan standardBase μ
  have hnonneg := BGG.characterMultiplicity_nonneg cartan standardBase hM ν
  by_contra hz
  have hpos : 0 < BGG.characterMultiplicity cartan standardBase hM ν := by omega
  obtain ⟨w,hw⟩ := BGG.Verma.exists_dotAction_of_characterMultiplicity_pos cartan standardBase μ ν hpos
  let k : Fin 6 := ![0, 2, 3] i
  obtain ⟨j,hj⟩ := weylElement_surjective (w * weylElement k)
  apply hn (alphaWallRepresentative j)
  rw [← orbitWeight_eq_alphaWall lam b hα hβ j, orbitWeight, hj]
  change ν = BGG.Center.dotAction cartan standardBase (w.val * (weylElement k).val) lam
  rw [BGG.Center.dotAction_mul]
  exact hw.symm

include hα hβ in
private theorem middle_embeds_in_top : BGG.Verma.Embeds cartan standardBase
    (singularOrbitWeight lam 1) (singularOrbitWeight lam 2) := by
  have h := orbitWeight_coordinates lam 0 (b : ℂ) (by simpa using hα) hβ
  have ht : singularOrbitWeight lam 2 = lam + simpleWeight (b : ℂ) (b : ℂ) := by
    simpa [singularOrbitWeight, orbitIncrement] using h 3
  have hm : singularOrbitWeight lam 1 = lam + simpleWeight 0 (b : ℂ) := by
    simpa [singularOrbitWeight, orbitIncrement] using h 2
  have hc : (singularOrbitWeight lam 2 + ρ) (matrixCoroot 0 1) = (b : ℂ) := by
    rw [ht, add_right_comm lam (simpleWeight (b : ℂ) (b : ℂ)) ρ]
    change (lam + ρ) (matrixCoroot 0 1) + simpleWeight (b : ℂ) (b : ℂ) (matrixCoroot 0 1) = _
    rw [hα]
    simp [simpleWeight, rootWeight_matrixCoroot] <;> ring
  let a := matrixRoot 0 1 (by decide)
  have ha : standardBase.IsPos a := standardBase.isPos_of_mem_support
    (show a ∈ standardBase.support by simp [a, standardBase, simpleSupport])
  have he := BGG.Verma.embeds_rootDot_of_nat cartan standardBase (singularOrbitWeight lam 2) a ha b
    (by simpa only [a, rootSystem_coroot_apply, coroot_matrixRoot] using hc)
  have hd : BGG.Center.dotAction cartan standardBase (RootPairing.Equiv.reflection (rootSystem cartan) a)
      (singularOrbitWeight lam 2) = singularOrbitWeight lam 1 := by
    change BGG.Center.dotAction cartan standardBase (simpleWeyl 0).val (singularOrbitWeight lam 2) = _
    rw [dot_simple_zero, hc, ht, hm]
    ext x
    simp [simpleWeight] <;> ring
  simpa only [hd] using he

include hα hβ in
/-- The three distinct singular Vermas have multiplicity one precisely for the labels below their heads. -/
theorem singularMultiplicity_table (hb : 0 < b)
    (hint : BGG.Center.IntegralWeight cartan standardBase lam)
    (hanti : ∀ a : cartan.root, standardBase.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + ρ) ((rootSystem cartan).coroot a) ≠ (n : ℂ)) (i j : Fin 3) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (singularOrbitWeight lam i))
      (singularOrbitWeight lam j) = if j ≤ i then 1 else 0 := by
  have hzero : singularOrbitWeight lam 0 = lam := by
    simp [singularOrbitWeight, orbitWeight, weylElement, BGG.Center.dotAction]
  have hlo (k : Fin 3) : BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (singularOrbitWeight lam k))
      (singularOrbitWeight lam 0) = 1 := by
    rw [hzero]
    exact BGG.Verma.antidominantIntegral_multiplicity_eq_one cartan standardBase lam hint hanti
      (weylElement (![0, 2, 3] k))
  exact singular_chain_table (singularOrbitWeight lam) (singularPositions b)
    (singularOrbitWeight_from_top lam b hα hβ) (singularPositions_not_le b hb)
    (by simp [singularPositions]) hlo (middle_embeds_in_top lam b hα hβ) i j

end BGG.Examples.Sl3
