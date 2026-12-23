import BGG.Weight.WeylInversions
import Mathlib.GroupTheory.Coxeter.Length

noncomputable section
namespace BGG.WeylCoxeterPresentation
open Module LieAlgebra.IsKilling BGG.Weight
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "s" => weylSimple H Δ

theorem simple_injective : Function.Injective (weylSimple H Δ) := by
  intro i j he
  by_contra hn
  have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
  have hp := (simpleReflection_isPos_iff H Δ (Δ.isPos_of_mem_support i.property) j).mpr hne
  have hneg := (simpleReflection_isPos_iff H Δ (Δ.isPos_of_mem_support i.property) i).not.mpr (not_not.mpr rfl)
  have hact := congrArg (fun w : (rootSystem H).weylGroup => (rootSystem H).weylGroupToPerm w i) he
  change (rootSystem H).reflectionPerm i i = (rootSystem H).reflectionPerm j i at hact
  exact hneg (hact ▸ hp)

def matrix : CoxeterMatrix Δ.support where
  M i j := orderOf (s i * s j)
  isSymm := Matrix.IsSymm.ext (by
    intro i j
    simpa [mul_inv_rev] using orderOf_inv (s i * s j))
  diagonal i := by simp
  off_diagonal i j hn he := by
    have h := mul_eq_one_iff_eq_inv.mp (orderOf_eq_one_iff.mp he)
    exact hn (simple_injective H Δ (by simpa using h))

theorem relations : (matrix H Δ).IsLiftable (weylSimple H Δ) :=
  fun i j => pow_orderOf_eq_one _

def toWeyl : (matrix H Δ).Group →* (rootSystem H).weylGroup :=
  (matrix H Δ).toCoxeterSystem.lift ⟨weylSimple H Δ, relations H Δ⟩

theorem toWeyl_simple (i : Δ.support) :
    toWeyl H Δ ((matrix H Δ).toCoxeterSystem.simple i) = s i :=
  (matrix H Δ).toCoxeterSystem.lift_apply_simple (relations H Δ) i

theorem toWeyl_word (a : List Δ.support) :
    toWeyl H Δ ((matrix H Δ).toCoxeterSystem.wordProd a) = weylWord H Δ a := by
  induction a with
  | nil => simp [CoxeterSystem.wordProd, weylWord]
  | cons i a ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, toWeyl_simple, ih, weylWord_cons]

theorem toWeyl_surjective : Function.Surjective (toWeyl H Δ) := by
  intro w
  obtain ⟨a, _, ha⟩ := exists_weylReduced H Δ w
  exact ⟨(matrix H Δ).toCoxeterSystem.wordProd a, (toWeyl_word H Δ a).trans ha⟩

theorem actual_braid (i j : Δ.support) :
    weylWord H Δ (CoxeterSystem.braidWord (matrix H Δ) i j) =
      weylWord H Δ (CoxeterSystem.braidWord (matrix H Δ) j i) := by
  rw [← toWeyl_word H Δ (CoxeterSystem.braidWord (matrix H Δ) i j), ← toWeyl_word H Δ (CoxeterSystem.braidWord (matrix H Δ) j i)]
  exact congrArg (toWeyl H Δ) ((matrix H Δ).toCoxeterSystem.wordProd_braidWord_eq i j)

theorem length_image_le (x : (matrix H Δ).Group) :
    weylLength H Δ (toWeyl H Δ x) ≤ (matrix H Δ).toCoxeterSystem.length x := by
  obtain ⟨a,ha,rfl⟩ := (matrix H Δ).toCoxeterSystem.exists_isReduced x
  rw [toWeyl_word, ha.eq]
  exact weylLength_word_le H Δ a

theorem exists_length_preserving_lift (w : (rootSystem H).weylGroup) :
    ∃ x : (matrix H Δ).Group, toWeyl H Δ x = w ∧
      (matrix H Δ).toCoxeterSystem.length x = weylLength H Δ w := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  refine ⟨_, toWeyl_word H Δ a, le_antisymm ?_ ?_⟩
  · rw [show weylLength H Δ (weylWord H Δ a) = a.length from ha]
    exact (matrix H Δ).toCoxeterSystem.length_wordProd_le a
  · simpa only [toWeyl_word] using length_image_le H Δ ((matrix H Δ).toCoxeterSystem.wordProd a)

end BGG.WeylCoxeterPresentation
