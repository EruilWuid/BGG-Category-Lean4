import BGG.Weight.RationalWeylRegularStabilizer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! A nonreflection Weyl displacement cannot have rank one
in the rational root representation. -/

noncomputable section

namespace BGG.Weight.RationalWeylChambers

open Module RationalWeylInvariantForm

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option Elab.async false

/-- A nonidentity Weyl element fixing a root hyperplane pointwise
is the reflection in that root. -/
theorem weyl_eq_reflection_of_fixes_hyperplane (B : P.Base)
    (w : P.weylGroup) (hw : w ≠ 1) (a : ι)
    (ha : ∀ x : M, P.coroot' a x = 0 → w • x = x) :
    w = RootPairing.weylGroup.ofIdx P a := by
  let α := P.root a
  let φ := P.coroot' a
  let F := form P B
  let β := w • α
  let c := (1/2 : ℚ) * φ β
  let z := β - c • α
  have hα : φ α = 2 := P.root_coroot_two a
  have hSym (x y : M) : F x y = F y x := (invariantForm P B).symm.eq x y
  have h₀ : φ z = 0 := by
    change φ (β-c • α) = 0
    rw [φ.map_sub,φ.map_smul,hα,smul_eq_mul]
    dsimp only [c]
    ring
  have hz := ha z h₀
  have hFz : F z α = 0 := by
    change form P B z (P.root a) = 0
    rw [form_root, show P.coroot' a z = 0 from h₀,mul_zero,zero_mul]
  have hFβ : F β z = 0 := by
    have hv := form_invariant P B w α z
    change F β (w • z) = F α z at hv
    rw [hz,hSym α z,hFz] at hv
    exact hv
  have hzz : F z z = 0 := by
    change F (β - c • α) z = 0
    rw [LinearMap.map_sub₂,LinearMap.map_smul₂,hFβ,hSym α z,hFz,smul_zero,sub_zero]
  have hz₀ : z = 0 := by
    by_contra h
    exact (form_pos P B h).ne' hzz
  have hβ : β = c • α := sub_eq_zero.mp hz₀
  have hN : F α α ≠ 0 := (form_pos P B (P.ne_zero a)).ne'
  have norm := form_invariant P B w α α
  change F β β = F α α at norm
  rw [hβ,LinearMap.map_smul₂,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at norm
  have hcc : c*c = 1 := mul_right_cancel₀ hN (norm.trans (one_mul _).symm)
  have hc : c = 1 ∨ c = -1 := by
    have hh : (c-1)*(c+1) = 0 := by calc
      (c-1)*(c+1) = c*c-1 := by ring
      _ = 0 := by rw [hcc,sub_self]
    rcases mul_eq_zero.mp hh with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hdecomp (x : M) :
      w • x = (x - ((1/2 : ℚ)*φ x) • α) + ((1/2 : ℚ)*φ x) • β := by
    let q := (1/2 : ℚ)*φ x
    let y := x-q • α
    have hy : φ y = 0 := by
      change φ (x-q • α) = 0
      rw [φ.map_sub,φ.map_smul,hα,smul_eq_mul]
      dsimp only [q]
      ring
    have he : x = y+q • α := (sub_add_cancel x (q • α)).symm
    have hS : w • (q • α) = q • (w • α) := w.val.weightEquiv.map_smul q α
    calc
      w • x = w • (y+q • α) := congrArg (w • ·) he
      _ = y+q • β := by rw [smul_add,ha y hy,hS]
  rcases hc with hc|hc
  · have hId : w = 1 := by
      apply Subtype.ext
      apply RootPairing.Equiv.weightHom_injective P
      ext x
      change w • x = x
      rw [hdecomp,hβ,hc,one_smul,sub_add_cancel]
    exact (hw hId).elim
  · apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    ext x
    change w • x = P.reflection a x
    rw [hdecomp,hβ,hc,neg_one_smul,smul_neg,P.reflection_apply]
    change (x - ((1/2 : ℚ)*φ x) • α) + -(((1/2 : ℚ)*φ x) • α) = x - φ x • α
    rw [← sub_eq_add_neg,sub_sub,← add_smul,show (1/2 : ℚ)*φ x + (1/2 : ℚ)*φ x = φ x by ring]

/-- A nonidentity element that is not a root reflection has two
displacements that are nonproportional over the rational field. -/
theorem weyl_exists_nonproportional_displacements (B : P.Base)
    (w : P.weylGroup) (hw : w ≠ 1) (hr : ∀ a : ι, w ≠ RootPairing.weylGroup.ofIdx P a) :
    ∃ x y : M, w • x - x ≠ 0 ∧ ∀ c : ℚ, w • y-y ≠ c • (w • x-x) := by
  obtain ⟨a,ha⟩ := rationalWeylFixedSubmodule_le_coroot_ker_of_ne_one P B w hw
  let α := P.root a
  let φ := P.coroot' a
  have hα : φ α = 2 := P.root_coroot_two a
  have hα₀ : w • α - α ≠ 0 := by
    intro hh
    have h' := ha (show α ∈ rationalWeylFixedSubmodule P w from hh)
    change φ α = 0 at h'
    rw [hα] at h'
    norm_num at h'
  refine ⟨α,?_⟩
  by_contra! h
  apply hr a
  refine weyl_eq_reflection_of_fixes_hyperplane P B w hw a ?_
  intro y hy
  have hy' : φ y = 0 := hy
  have hex : ∃ c : ℚ, w • y-y = c • (w • α-α) := h y hα₀
  obtain ⟨c,hc⟩ := hex
  let z := y-c • α
  have hz : w • z - z = 0 := by
    change w • (y-c • α) - (y-c • α) = 0
    rw [smul_sub,show w • (c • α) = c • (w • α) from w.val.weightEquiv.map_smul c α]
    calc
      (w • y - c • (w • α)) - (y - c • α) =
          (w • y-y) - c • (w • α-α) := by rw [smul_sub]; abel
      _ = 0 := by rw [hc,sub_self]
  have hz' := ha (show z ∈ rationalWeylFixedSubmodule P w from hz)
  change φ (y-c • α) = 0 at hz'
  rw [map_sub,map_smul,hy',hα,smul_eq_mul] at hz'
  have hc₀ : c = 0 := by linarith
  rw [hc₀,zero_smul] at hc
  exact sub_eq_zero.mp hc

end BGG.Weight.RationalWeylChambers
