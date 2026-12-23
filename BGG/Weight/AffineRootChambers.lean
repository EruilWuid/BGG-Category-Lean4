import BGG.Weight.AffineRootWalls
import Mathlib.Analysis.Convex.Basic

/-! Actual chambers defined by the strict sides of all integer affine root walls. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- Two actual weights lie on the same strict side of every integer affine root wall. -/
def SameAffineChamber (x y : M) : Prop :=
  ∀ a : ι, ∀ z : ℤ,
    (P.coroot' a x < (z : ℝ) ↔ P.coroot' a y < (z : ℝ))

/-- Every weight has its own wall-side pattern. -/
theorem sameAffineChamber_refl (x : M) : SameAffineChamber P x x :=
  fun _ _ => Iff.rfl

/-- Equality of all strict wall sides is symmetric. -/
theorem sameAffineChamber_symm {x y : M} (h : SameAffineChamber P x y) :
    SameAffineChamber P y x := fun a z => (h a z).symm

/-- Equality of all strict wall sides is transitive. -/
theorem sameAffineChamber_trans {x y z : M}
    (hxy : SameAffineChamber P x y) (hyz : SameAffineChamber P y z) :
    SameAffineChamber P x z := fun a n => (hxy a n).trans (hyz a n)

/-- A genuine affine root reflection preserves the entire wall-side equivalence relation. -/
theorem sameAffineChamber_reflection (a : ι) (n : ℤ) {x y : M}
    (h : SameAffineChamber P x y) :
    SameAffineChamber P (reflection P a n x) (reflection P a n y) := by
  intro b z
  rw [affineRootReflection_coroot, affineRootReflection_coroot,
    ← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt]
  rw [← Int.cast_sub]
  exact h _ _

/-- The regular chamber of a weight is its actual common strict-wall-side locus. -/
def affineChamber (x : M) : Set (M) :=
  {y | AffineRegular P y ∧ SameAffineChamber P x y}

/-- A regular base point belongs to its chamber. -/
theorem mem_affineChamber_self {x : M} (hx : AffineRegular P x) :
    x ∈ affineChamber P x := ⟨hx, sameAffineChamber_refl P x⟩

/-- Equal wall-side patterns define exactly the same actual chamber. -/
theorem affineChamber_eq_of_same {x y : M} (h : SameAffineChamber P x y) :
    affineChamber P x = affineChamber P y := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, sameAffineChamber_trans P (sameAffineChamber_symm P h) hz.2⟩
  · intro hz
    exact ⟨hz.1, sameAffineChamber_trans P h hz.2⟩

/-- The image of an actual chamber by an affine root reflection is the chamber of its image. -/
theorem affineRootReflection_image_chamber (a : ι) (n : ℤ) (x : M) :
    reflection P a n '' affineChamber P x =
      affineChamber P (reflection P a n x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨affineRegular_reflection P a n hz.1, sameAffineChamber_reflection P a n hz.2⟩
  · intro hy
    refine ⟨reflection P a n y, ?_, reflection_involutive P a n y⟩
    refine ⟨affineRegular_reflection P a n hy.1, ?_⟩
    simpa only [reflection_involutive P a n x] using
      sameAffineChamber_reflection P a n hy.2

/-- Actual chambers are convex: every strict root-wall side is preserved by convex combinations. -/
theorem convex_affineChamber (x : M) : Convex ℝ (affineChamber P x) := by
  intro y hy z hz a b ha hb hab
  have hside (r : ι) (n : ℤ) :
      P.coroot' r (a • y + b • z) ≠ (n : ℝ) ∧
      (P.coroot' r x < (n : ℝ) ↔
        P.coroot' r (a • y + b • z) < (n : ℝ)) := by
    by_cases hx : P.coroot' r x < (n : ℝ)
    · have hyl := (hy.2 r n).mp hx
      have hzl := (hz.2 r n).mp hx
      have hq := (convex_halfSpace_lt (P.coroot' r).isLinear (n : ℝ))
        hyl hzl ha hb hab
      exact ⟨ne_of_lt hq, iff_of_true hx hq⟩
    · have hyl : (n : ℝ) < P.coroot' r y := by
        have hn : P.coroot' r y ≠ (n : ℝ) := hy.1 r n
        have hle := le_of_not_gt (fun h => hx ((hy.2 r n).mpr h))
        exact lt_of_le_of_ne hle (Ne.symm hn)
      have hzl : (n : ℝ) < P.coroot' r z := by
        have hn : P.coroot' r z ≠ (n : ℝ) := hz.1 r n
        have hle := le_of_not_gt (fun h => hx ((hz.2 r n).mpr h))
        exact lt_of_le_of_ne hle (Ne.symm hn)
      have hq := (convex_halfSpace_gt (P.coroot' r).isLinear (n : ℝ))
        hyl hzl ha hb hab
      exact ⟨ne_of_gt hq, iff_of_false hx (not_lt_of_ge hq.le)⟩
  exact ⟨fun r n => (hside r n).1, fun r n => (hside r n).2⟩
end BGG.RootAffine

