import BGG.Weight.AffineChamberTopology
import BGG.Weight.AffineRootWallUniqueness

/-! An actual smooth wall of a chamber gives precisely one reflected wall-side change. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*} [Finite ι]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- An incident wall has an actual boundary point lying on no other geometric root wall. -/
def IncidentWall (x : M) (a : ι) (n : ℤ) : Prop :=
  ∃ p ∈ closure (affineChamber P x), p ∈ affineRootWall P a n ∧
    ∀ b : ι, ∀ m : ℤ, p ∈ affineRootWall P b m →
      affineRootWall P b m = affineRootWall P a n

/-- The normal coroot coordinate is reflected across its actual integer level. -/
theorem reflection_normal_coordinate (a : ι) (n : ℤ) (x : M) :
    P.coroot' a (reflection P a n x) = 2 * (n : ℝ) - P.coroot' a x := by
  rw [reflection_apply, map_add, map_zsmul,RootPairing.reflection_apply,
    map_sub,map_smul]
  simp only [RootPairing.coroot_root_two,smul_eq_mul,zsmul_eq_mul]
  ring

/-- A genuine affine root reflection swaps the two strict sides of its own wall. -/
theorem reflection_wall_side_iff (a : ι) (n : ℤ) (x : M) :
    P.coroot' a (reflection P a n x) < (n : ℝ) ↔ (n : ℝ) < P.coroot' a x := by
  rw [reflection_normal_coordinate]
  constructor <;> intro h <;> linarith

/-- Reflecting across an actual incident wall changes precisely that geometric wall side. -/
theorem incidentWall_reflection_step
    (hc : ∀ a : ι, Continuous (P.coroot' a)) {x : M} (hx : AffineRegular P x)
    (a : ι) (n : ℤ) (hi : IncidentWall P x a n) (b : ι) (m : ℤ) :
    ((P.coroot' b (reflection P a n x) < (m : ℝ) ↔ P.coroot' b x < (m : ℝ)) ↔
      affineRootWall P b m ≠ affineRootWall P a n) := by
  obtain ⟨p,hpcl,hpwall,hunique⟩ := hi
  by_cases hw : affineRootWall P b m = affineRootWall P a n
  · have hr : reflection P b m = reflection P a n :=
      affineRootReflection_eq_of_wall_eq P b a m n hw
    rw [← hr,reflection_wall_side_iff]
    have hn : P.coroot' b x ≠ (m : ℝ) := hx b m
    constructor
    · intro he
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact False.elim ((not_lt_of_gt hlt) (he.mpr hlt))
      · exact False.elim ((not_lt_of_gt hgt) (he.mp hgt))
    · intro h
      exact False.elim (h hw)
  · have hpneq : (m : ℝ) ≠ P.coroot' b p := by
      intro he
      apply hw
      exact hunique b m he.symm
    obtain ⟨U,hU,hpU,hside⟩ := BGG.Weight.AffineHyperplane.exists_integerWall_neighborhood
      (fun c : ι => fun y : M => P.coroot' c y) hc p
    let V : Set M := U ∩ (reflection P a n) ⁻¹' U
    have hV : IsOpen V := hU.inter (hU.preimage (continuous_reflection P hc a n))
    have hpV : p ∈ V := by
      refine ⟨hpU,?_⟩
      change reflection P a n p ∈ U
      rw [(reflection_fixed_iff P a n p).mpr hpwall]
      exact hpU
    obtain ⟨u,huV,huC⟩ := mem_closure_iff.mp hpcl V hV hpV
    have hxu := huC.2 b m
    have hrxu := sameAffineChamber_reflection P a n huC.2 b m
    have hpu := (hside u huV.1 b m hpneq).2
    have hpru := (hside (reflection P a n u) huV.2 b m hpneq).2
    have he := hrxu.trans (hpru.trans (hpu.symm.trans hxu.symm))
    exact iff_of_true he hw

/-- A continuous path lying in one actual chamber on an open parameter interval
places the interval endpoint in that chamber's actual closure. -/
theorem path_endpoint_mem_chamber_closure (x : M) (γ : ℝ → M) (hγ : Continuous γ)
    (l r : ℝ) (hlr : l < r)
    (hpath : ∀ t ∈ Set.Ioo l r, γ t ∈ affineChamber P x) :
    γ r ∈ closure (affineChamber P x) := by
  have hr : r ∈ closure (Set.Ioo l r) := by
    rw [closure_Ioo hlr.ne]
    exact ⟨hlr.le,le_rfl⟩
  exact map_mem_closure hγ hr hpath

/-- An actual one-wall crossing has the actual reflected chamber on its other side. -/
theorem reflected_chamber_of_single_wall_crossing
    (hc : ∀ a : ι, Continuous (P.coroot' a)) {x y : M} (hx : AffineRegular P x)
    (a : ι) (n : ℤ) (hi : IncidentWall P x a n)
    (hcross : ∀ b : ι, ∀ m : ℤ,
      ((P.coroot' b y < (m : ℝ) ↔ P.coroot' b x < (m : ℝ)) ↔
        affineRootWall P b m ≠ affineRootWall P a n)) :
    affineChamber P (reflection P a n x) = affineChamber P y := by
  apply affineChamber_eq_of_same
  intro b m
  have hr := incidentWall_reflection_step P hc hx a n hi b m
  have hy := hcross b m
  tauto
end BGG.RootAffine


