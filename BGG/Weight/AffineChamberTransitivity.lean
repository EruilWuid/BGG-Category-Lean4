import BGG.Weight.AffineChamberGallery
import BGG.Weight.AffineGlobalGenericEndpoint

/-! Global chamber transitivity and reflection generation from local incident-wall closure. -/
noncomputable section
namespace BGG.RootAffine
open Set BGG.Weight.AffineHyperplane
variable {ι M N : Type*} [Fintype ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- Local closure under incident reflections at already-reached chambers gives global transitivity. -/
theorem chamber_transitive_of_incident_closed (J : Subgroup (Equiv.Perm M))
    (x : M) (hx : AffineRegular P x)
    (hJ : ∀ z : M, AffineRegular P z → ∀ a : ι, ∀ n : ℤ, IncidentWall P z a n →
      (∃ g ∈ J, g '' affineChamber P x = affineChamber P z) → reflection P a n ∈ J)
    (y₀ : M) (hy₀ : AffineRegular P y₀) :
    ∃ g ∈ J, g '' affineChamber P x = affineChamber P y₀ := by
  obtain ⟨y,hy,hgen⟩ := exists_generic_chamber_endpoint P x y₀ hx hy₀
  have hc (a : ι) : Continuous (P.coroot' a) := (P.coroot' a).continuous_of_finiteDimensional
  have hgeneric : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ι, ∀ n : ℤ, ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y t ∈ affineRootWall P a n →
      AffineMap.lineMap x y t ∈ affineRootWall P b m →
      affineRootWall P b m = affineRootWall P a n := by
    intro t ht a n b m ha hb
    exact (hgen a n b m t ⟨ht.1.le,ht.2.le⟩ ha hb).symm
  obtain ⟨g,hg,he⟩ := generic_segment_chamber_orbit_bootstrap P hc J x y hx hy.1 hgeneric
    (fun _ _ z a n hreg hi horbit _ => hJ z hreg a n hi horbit)
  refine ⟨g,hg,he.trans ?_⟩
  exact (affineChamber_eq_of_same P hy.2).symm

/-- After the noncircular transitivity argument, every actual affine reflection belongs to
any subgroup closed under the incident reflections of its reached chambers. -/
theorem reflection_mem_of_incident_closed (J : Subgroup (Equiv.Perm M))
    (x : M) (hx : AffineRegular P x)
    (hJ : ∀ z : M, AffineRegular P z → ∀ a : ι, ∀ n : ℤ, IncidentWall P z a n →
      (∃ g ∈ J, g '' affineChamber P x = affineChamber P z) → reflection P a n ∈ J)
    (a : ι) (n : ℤ) : reflection P a n ∈ J := by
  obtain ⟨y,hy,hgen⟩ := exists_generic_chamber_endpoint P x (reflection P a n x) hx
    (affineRegular_reflection P a n hx)
  let A := P.coroot' a x
  let D := P.coroot' a y
  have hnot : ¬ (A < (n:ℝ) ↔ D < (n:ℝ)) := by
    intro he
    have hzside := hy.2 a n
    have hrside := reflection_wall_side_iff P a n x
    have hbad : A < (n:ℝ) ↔ (n:ℝ) < A := he.trans (hzside.symm.trans hrside)
    have hn : A ≠ (n:ℝ) := hx a n
    rcases lt_or_gt_of_ne hn with h | h
    · exact (not_lt_of_gt h) (hbad.mp h)
    · exact (not_lt_of_gt h) (hbad.mpr h)
  have hex : ∃ t ∈ Icc (0:ℝ) 1, lineValue A D t = (n:ℝ) := by
    by_contra! hnone
    apply hnot
    simpa [lineValue] using (lineValue_side_const A D (n:ℝ) 0 1 (by norm_num) hnone).1
  obtain ⟨t,ht,he⟩ := hex
  have ht0 : t ≠ 0 := by
    intro ht0
    apply hx a n
    change P.coroot' a x = (n:ℝ)
    simpa only [ht0,lineValue,sub_zero,one_mul,zero_mul,add_zero,A] using he
  have ht1 : t ≠ 1 := by
    intro ht1
    apply hy.1 a n
    change P.coroot' a y = (n:ℝ)
    simpa only [ht1,lineValue,sub_self,zero_mul,one_mul,zero_add,D] using he
  have hti : t ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
  have hwall : AffineMap.lineMap x y t ∈ affineRootWall P a n := by
    change P.coroot' a (AffineMap.lineMap x y t) = (n:ℝ)
    rw [coroot_lineMap]
    exact he
  have hgeneric : ∀ u ∈ Ioo (0:ℝ) 1, ∀ b : ι, ∀ m : ℤ, ∀ c : ι, ∀ q : ℤ,
      AffineMap.lineMap x y u ∈ affineRootWall P b m →
      AffineMap.lineMap x y u ∈ affineRootWall P c q →
      affineRootWall P c q = affineRootWall P b m := by
    intro u hu b m c q hb hc
    exact (hgen b m c q u ⟨hu.1.le,hu.2.le⟩ hb hc).symm
  obtain ⟨z,hz,hincident⟩ := incident_chamber_of_generic_segment_event P x y hx hgeneric t hti a n hwall
  exact hJ z hz a n hincident (chamber_transitive_of_incident_closed P J x hx hJ z hz)

/-- The genuine affine group is contained in any subgroup satisfying the proved incident-wall
bootstrap condition at one actual regular base point. -/
theorem group_le_of_incident_closed (J : Subgroup (Equiv.Perm M))
    (x : M) (hx : AffineRegular P x)
    (hJ : ∀ z : M, AffineRegular P z → ∀ a : ι, ∀ n : ℤ, IncidentWall P z a n →
      (∃ g ∈ J, g '' affineChamber P x = affineChamber P z) → reflection P a n ∈ J) :
    group P ≤ J := by
  apply (Subgroup.closure_le (K := J)).mpr
  rintro _ ⟨⟨a,n⟩,rfl⟩
  exact reflection_mem_of_incident_closed P J x hx hJ a n

end BGG.RootAffine

