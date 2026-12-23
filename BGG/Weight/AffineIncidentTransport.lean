import BGG.Weight.AffineGroupAction
import BGG.Weight.AffineChamberWallStep

/-! Actual incident walls are invariant within a chamber and transported by group conjugation. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*} [Finite ι]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- Incident walls depend only on the actual chamber subset. -/
theorem incidentWall_congr {x y : M} (h : SameAffineChamber P x y) (a : ι) (n : ℤ) :
    IncidentWall P x a n ↔ IncidentWall P y a n := by
  unfold IncidentWall
  rw [affineChamber_eq_of_same P h]

/-- Equality of actual affine root reflections implies equality of their actual fixed walls. -/
theorem wall_eq_of_reflection_eq (a b : ι) (n m : ℤ)
    (h : reflection P a n = reflection P b m) :
    affineRootWall P a n = affineRootWall P b m := by
  ext x
  change P.coroot' a x = (n : ℝ) ↔ P.coroot' b x = (m : ℝ)
  rw [← reflection_fixed_iff, ← reflection_fixed_iff, h]

/-- A group element carries an actual smooth incident wall to its conjugate wall. -/
theorem incidentWall_conjugate (hc : ∀ a : ι, Continuous (P.coroot' a))
    (g : Equiv.Perm M) (hg : g ∈ group P) {x : M} (a b : ι) (n m : ℤ)
    (hconj : g * reflection P a n * g⁻¹ = reflection P b m)
    (hi : IncidentWall P x a n) : IncidentWall P (g x) b m := by
  obtain ⟨p,hp,hpw,hunique⟩ := hi
  have himage := image_wall_of_conjugate P g a b n m hconj
  refine ⟨g p,?_,?_,?_⟩
  · have hcl : g p ∈ closure (g '' affineChamber P x) :=
      map_mem_closure (group_continuous_both P hc g hg).1 hp (fun z hz => ⟨z,hz,rfl⟩)
    simpa only [group_image_chamber P g hg x] using hcl
  · rw [← himage]
    exact ⟨p,hpw,rfl⟩
  · intro c k hgp
    obtain ⟨d,l,hdconj,hdimage⟩ :=
      group_image_wall P g⁻¹ ((group P).inv_mem hg) c k
    have hpd : p ∈ affineRootWall P d l := by
      rw [← hdimage]
      exact ⟨g p,hgp,g.symm_apply_apply p⟩
    have hdwall := hunique d l hpd
    calc
      affineRootWall P c k = g '' ((g⁻¹ : Equiv.Perm M) '' affineRootWall P c k) :=
        (g.image_symm_image (affineRootWall P c k)).symm
      _ = g '' affineRootWall P a n := by rw [hdimage,hdwall]
      _ = affineRootWall P b m := himage

/-- Each incident wall has an actual integer-wall image incident to the image chamber. -/
theorem group_image_incidentWall (hc : ∀ a : ι, Continuous (P.coroot' a))
    (g : Equiv.Perm M) (hg : g ∈ group P) {x : M} (a : ι) (n : ℤ)
    (hi : IncidentWall P x a n) :
    ∃ b m, g * reflection P a n * g⁻¹ = reflection P b m ∧
      IncidentWall P (g x) b m := by
  obtain ⟨b,m,hconj⟩ := (group_conjugate_reflection_both P g hg).1 a n
  exact ⟨b,m,hconj,incidentWall_conjugate P hc g hg a b n m hconj hi⟩

/-- Incidentness is transported in both directions by a specified actual conjugation. -/
theorem incidentWall_conjugate_iff (hc : ∀ a : ι, Continuous (P.coroot' a))
    (g : Equiv.Perm M) (hg : g ∈ group P) (x : M) (a b : ι) (n m : ℤ)
    (hconj : g * reflection P a n * g⁻¹ = reflection P b m) :
    IncidentWall P (g x) b m ↔ IncidentWall P x a n := by
  constructor
  · intro hi
    have hrev : g⁻¹ * reflection P b m * (g⁻¹)⁻¹ = reflection P a n := by
      rw [← hconj]
      group
    have hh := incidentWall_conjugate P hc g⁻¹ ((group P).inv_mem hg)
      b a m n hrev hi
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hh
  · exact incidentWall_conjugate P hc g hg a b n m hconj
end BGG.RootAffine

