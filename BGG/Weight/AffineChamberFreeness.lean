import BGG.Weight.AffineBaseWallGroup
import BGG.Weight.AffineChamberQuotient
import BGG.Weight.ReflectionGallery

/-! Freeness of the actual affine group on actual regular chambers, proved by real wall steps and deletion. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*} [Fintype ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- The actual quotient chamber sides satisfy the one-wall-step condition for actual base walls. -/
theorem baseWallGenerators_side_step (x : RegularPoint P) (g s : group P)
    (hs : s ∈ baseWallGenerators P x.val) (t : group P) :
    (reflectionSide P t.val ((g*s) • chamberOf P x) =
      reflectionSide P t.val (g • chamberOf P x) ↔ t ≠ g*s*g⁻¹) := by
  classical
  obtain ⟨a,n,hi,hsval⟩ := hs
  have hc (b : ι) : Continuous (P.coroot' b) := (P.coroot' b).continuous_of_finiteDimensional
  obtain ⟨b,m,hconj,hincident⟩ := group_image_incidentWall P hc g.val g.property a n hi
  have hcval : (g*s*g⁻¹).val = reflection P b m := by
    change g.val * s.val * g.val⁻¹ = _
    rw [hsval]
    exact hconj
  by_cases ht : ∃ c k, t.val = reflection P c k
  · obtain ⟨c,k,htval,hside⟩ := reflectionSide_of_repr P t.val ht
    rw [hside,smul_chamberOf,smul_chamberOf,wallSide_eq_iff]
    have hrpoint : reflection P b m (g.val x.val) = g.val (s.val x.val) := by
      have h := congrArg (fun r : Equiv.Perm M => r (g.val x.val)) hconj
      simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,← hsval] using h.symm
    have hwalliff : affineRootWall P c k = affineRootWall P b m ↔ t = g*s*g⁻¹ := by
      constructor
      · intro hw
        apply Subtype.ext
        exact htval.trans ((affineRootReflection_eq_of_wall_eq P c b k m hw).trans hcval.symm)
      · intro he
        apply wall_eq_of_reflection_eq P c b k m
        exact htval.symm.trans ((congrArg Subtype.val he).trans hcval)
    change ((P.coroot' c (g.val (s.val x.val)) < (k:ℝ) ↔
      P.coroot' c (g.val x.val) < (k:ℝ)) ↔ t ≠ g*s*g⁻¹)
    rw [← hrpoint]
    exact (incidentWall_reflection_step P hc
      ((group_affineRegular_iff P g.val g.property x.val).mpr x.property)
      b m hincident c k).trans (not_congr hwalliff)
  · rw [reflectionSide_of_not_repr P t.val ht]
    apply iff_of_true rfl
    intro he
    apply ht
    exact ⟨b,m,(congrArg Subtype.val he).trans hcval⟩

/-- The actual affine group acts freely on each actual regular chamber. -/
theorem chamber_action_stabilizer_eq_one (x : RegularPoint P) (g : group P)
    (hfix : g • chamberOf P x = chamberOf P x) : g = 1 := by
  apply BGG.ReflectionGallery.chamber_stabilizer_trivial_of_step
    (baseWallGenerators P x.val) (chamberOf P x) (fun t : group P => reflectionSide P t.val)
    (fun s hs => baseWallGenerators_involutive P x.val s hs)
    (fun u s hs t => baseWallGenerators_side_step P x u s hs t) g
  · rw [baseWallGenerators_closure_eq_top P x.val x.property]
    trivial
  · exact hfix

/-- An actual affine group element preserving a regular point's full chamber pattern is the identity. -/
theorem group_eq_one_of_same_chamber (g : Equiv.Perm M) (hg : g ∈ group P)
    (x : M) (hx : AffineRegular P x) (hside : SameAffineChamber P (g x) x) : g = 1 := by
  let xr : RegularPoint P := ⟨x,hx⟩
  let gr : group P := ⟨g,hg⟩
  have hfix : gr • chamberOf P xr = chamberOf P xr := by
    rw [smul_chamberOf]
    exact (chamberOf_eq_iff P _ _).mpr hside
  exact congrArg Subtype.val (chamber_action_stabilizer_eq_one P xr gr hfix)

end BGG.RootAffine
