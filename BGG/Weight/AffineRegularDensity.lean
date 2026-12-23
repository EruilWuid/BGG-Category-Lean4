import BGG.Weight.AffineChamberTopology
import BGG.Weight.AffineHyperplaneGeneric

/-! Density of actual regular points in an explicitly normed finite-dimensional real root space. -/
noncomputable section
namespace BGG.RootAffine
open Set
variable {ι M N : Type*} [Finite ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)

/-- The wall through a given center, in one actual coroot direction. -/
def centralWallFunctional (ξ : M) (a : ι) : M →ᵃ[ℝ] ℝ :=
  (P.coroot' a).toAffineMap - AffineMap.const ℝ M (P.coroot' a ξ)

@[simp] theorem centralWallFunctional_apply (ξ x : M) (a : ι) :
    centralWallFunctional P ξ a x = P.coroot' a x-P.coroot' a ξ := rfl

/-- Moving from the center by its root gives value two, so no central wall functional is zero. -/
theorem centralWallFunctional_ne_zero (ξ : M) (a : ι) : centralWallFunctional P ξ a ≠ 0 := by
  intro he
  have h := congrArg (fun f : M →ᵃ[ℝ] ℝ => f (ξ+P.root a)) he
  change P.coroot' a (ξ+P.root a)-P.coroot' a ξ = 0 at h
  rw [map_add,RootPairing.root_coroot'_eq_pairing,RootPairing.pairing_same] at h
  linarith

/-- Every nonempty open set in the actual real root space contains an affine regular point. -/
theorem exists_affineRegular_mem_open (V : Set M) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ y ∈ V, AffineRegular P y := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ξ,hξ⟩ := hVne
  have hc (a : ι) : Continuous (P.coroot' a) := (P.coroot' a).continuous_of_finiteDimensional
  obtain ⟨U,hU,hξU,hside⟩ := BGG.Weight.AffineHyperplane.exists_integerWall_neighborhood
    (fun a : ι => fun x : M => P.coroot' a x) hc ξ
  obtain ⟨y,hy,hyf⟩ := BGG.Weight.AffineHyperplane.exists_avoid_finset
    Finset.univ (centralWallFunctional P ξ)
    (fun a _ => centralWallFunctional_ne_zero P ξ a)
    (fun a _ => (centralWallFunctional P ξ a).continuous_of_finiteDimensional)
    (U∩V) (hU.inter hV) ⟨ξ,hξU,hξ⟩
  refine ⟨y,hy.2,?_⟩
  intro a n he
  change P.coroot' a y = (n:ℝ) at he
  by_cases hn : (n:ℝ)=P.coroot' a ξ
  · apply hyf a (Finset.mem_univ a)
    change P.coroot' a y-P.coroot' a ξ = 0
    rw [he,hn,sub_self]
  · rcases lt_or_gt_of_ne (Ne.symm hn) with hlt|hgt
    · have hyl := (hside y hy.1 a n hn).2.mpr hlt
      exact (ne_of_lt hyl) he
    · have hyg := (hside y hy.1 a n hn).1.mpr hgt
      exact (ne_of_gt hyg) he

/-- The actual affine regular locus is dense. -/
theorem dense_affineRegular : Dense {x : M | AffineRegular P x} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨y,hy,hreg⟩ := exists_affineRegular_mem_open P V hV hVne
  exact ⟨y,hy,hreg⟩

/-- In a normed finite-dimensional real realization, the actual regular locus is open and dense. -/
theorem isOpen_dense_affineRegular [P.IsCrystallographic] :
    IsOpen {x : M | AffineRegular P x} ∧ Dense {x : M | AffineRegular P x} :=
  ⟨isOpen_affineRegular P (fun a => (P.coroot' a).continuous_of_finiteDimensional),
    dense_affineRegular P⟩

end BGG.RootAffine
