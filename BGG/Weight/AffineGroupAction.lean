import BGG.Weight.AffineRootConjugation
import BGG.Weight.AffineChamberTopology

/-! The genuine affine reflection group acts on regular points, walls and chambers. -/
noncomputable section
namespace BGG.RootAffine
section Algebra
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- An actual integer root reflection is its own inverse as a permutation. -/
theorem reflection_inv_eq (a : ι) (n : ℤ) :
    (reflection P a n)⁻¹ = reflection P a n := by
  apply Equiv.ext
  intro x
  apply (reflection P a n).injective
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (reflection_involutive P a n x).symm

/-- Every element of the actual generated group preserves regularity in both directions. -/
theorem group_affineRegular_iff (g : Equiv.Perm M) (hg : g ∈ group P) (x : M) :
    AffineRegular P (g x) ↔ AffineRegular P x := by
  have h : ∀ x, AffineRegular P (g x) ↔ AffineRegular P x := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
        obtain ⟨⟨a,n⟩,rfl⟩ := hg
        exact affineRegular_reflection_iff P a n
    | one => intro x; rfl
    | mul g h hg hh ihg ihh =>
        intro x
        exact (ihg (h x)).trans (ihh x)
    | inv g hg ih =>
        intro x
        simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (ih (g⁻¹ x)).symm
  exact h x

/-- Conjugation preserves the integer root reflections in both directions.
The two directions are maintained together throughout closure induction. -/
theorem group_conjugate_reflection_both (g : Equiv.Perm M) (hg : g ∈ group P) :
    (∀ a n, ∃ b m, g * reflection P a n * g⁻¹ = reflection P b m) ∧
    (∀ a n, ∃ b m, g⁻¹ * reflection P a n * g = reflection P b m) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨⟨a,n⟩,rfl⟩ := hg
      rw [reflection_inv_eq]
      constructor <;> intro b m <;>
        exact ⟨P.reflectionPerm a b, m - n * P.pairingIn ℤ a b,
          reflection_conjugate P a b n m⟩
  | one =>
      constructor <;> intro a n <;> exact ⟨a,n,by simp⟩
  | mul g h hg hh ihg ihh =>
      constructor
      · intro a n
        obtain ⟨b,m,hb⟩ := ihh.1 a n
        obtain ⟨c,k,hc⟩ := ihg.1 b m
        refine ⟨c,k,?_⟩
        calc
          (g * h) * reflection P a n * (g * h)⁻¹ =
              g * (h * reflection P a n * h⁻¹) * g⁻¹ := by group
          _ = reflection P c k := by rw [hb,hc]
      · intro a n
        obtain ⟨b,m,hb⟩ := ihg.2 a n
        obtain ⟨c,k,hc⟩ := ihh.2 b m
        refine ⟨c,k,?_⟩
        calc
          (g * h)⁻¹ * reflection P a n * (g * h) =
              h⁻¹ * (g⁻¹ * reflection P a n * g) * h := by group
          _ = reflection P c k := by rw [hb,hc]
  | inv g hg ih => simpa only [inv_inv] using And.intro ih.2 ih.1

/-- A chosen conjugation identity gives the image of its actual fixed wall. -/
theorem image_wall_of_conjugate (g : Equiv.Perm M) (a b : ι) (n m : ℤ)
    (h : g * reflection P a n * g⁻¹ = reflection P b m) :
    g '' affineRootWall P a n = affineRootWall P b m := by
  ext y
  have heq (x : M) : reflection P b m (g x) = g (reflection P a n x) := by
    have hh := congrArg (fun e : Equiv.Perm M => e (g x)) h
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hh.symm
  constructor
  · rintro ⟨x,hx,rfl⟩
    change P.coroot' b (g x) = (m : K)
    rw [← reflection_fixed_iff, heq, (reflection_fixed_iff P a n x).mpr hx]
  · intro hy
    refine ⟨g⁻¹ y, ?_, g.apply_symm_apply y⟩
    apply (reflection_fixed_iff P a n (g⁻¹ y)).mp
    apply g.injective
    rw [← heq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact (reflection_fixed_iff P b m y).mpr hy

/-- Every group element maps each actual integer wall to another such wall,
with the same root label and integer level as its conjugate reflection. -/
theorem group_image_wall (g : Equiv.Perm M) (hg : g ∈ group P) (a : ι) (n : ℤ) :
    ∃ b m, g * reflection P a n * g⁻¹ = reflection P b m ∧
      g '' affineRootWall P a n = affineRootWall P b m := by
  obtain ⟨b,m,h⟩ := (group_conjugate_reflection_both P g hg).1 a n
  exact ⟨b,m,h,image_wall_of_conjugate P g a b n m h⟩
end Algebra

section Real
variable {ι M N : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- The group preserves the full wall-side equivalence relation in both directions. -/
theorem group_sameAffineChamber_iff (g : Equiv.Perm M) (hg : g ∈ group P) (x y : M) :
    SameAffineChamber P (g x) (g y) ↔ SameAffineChamber P x y := by
  have h : ∀ x y, SameAffineChamber P (g x) (g y) ↔ SameAffineChamber P x y := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
        obtain ⟨⟨a,n⟩,rfl⟩ := hg
        intro x y
        constructor
        · intro h
          simpa only [reflection_involutive P a n x, reflection_involutive P a n y]
            using sameAffineChamber_reflection P a n h
        · exact sameAffineChamber_reflection P a n
    | one => intro x y; rfl
    | mul g h hg hh ihg ihh =>
        intro x y
        exact (ihg (h x) (h y)).trans (ihh x y)
    | inv g hg ih =>
        intro x y
        simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (ih (g⁻¹ x) (g⁻¹ y)).symm
  exact h x y

/-- Actual chambers are carried to the actual chambers of the image base points. -/
theorem group_image_chamber (g : Equiv.Perm M) (hg : g ∈ group P) (x : M) :
    g '' affineChamber P x = affineChamber P (g x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(group_affineRegular_iff P g hg z).mpr hz.1,
      (group_sameAffineChamber_iff P g hg x z).mpr hz.2⟩
  · intro hy
    refine ⟨g⁻¹ y, ?_, g.apply_symm_apply y⟩
    constructor
    · apply (group_affineRegular_iff P g hg (g⁻¹ y)).mp
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hy.1
    · apply (group_sameAffineChamber_iff P g hg x (g⁻¹ y)).mp
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hy.2

/-- Both a group element and its inverse are continuous under the actual ambient topology. -/
theorem group_continuous_both [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℝ M] (hc : ∀ a : ι, Continuous (P.coroot' a))
    (g : Equiv.Perm M) (hg : g ∈ group P) :
    Continuous g ∧ Continuous (g⁻¹ : Equiv.Perm M) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨⟨a,n⟩,rfl⟩ := hg
      rw [reflection_inv_eq]
      have hr : Continuous (reflection P a n) := by
        change Continuous (fun x : M => x - P.coroot' a x • P.root a + n • P.root a)
        exact (continuous_id.sub ((hc a).smul continuous_const)).add continuous_const
      exact ⟨hr,hr⟩
  | one => exact ⟨continuous_id,continuous_id⟩
  | mul g h hg hh ihg ihh =>
      constructor
      · exact ihg.1.comp ihh.1
      · rw [mul_inv_rev]; exact ihh.2.comp ihg.2
  | inv g hg ih => simpa only [inv_inv] using And.intro ih.2 ih.1
end Real
end BGG.RootAffine



