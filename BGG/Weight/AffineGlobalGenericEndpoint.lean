import BGG.Weight.AffineChamberTopology
import BGG.Weight.AffineHyperplaneGeneric
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic

/-! A generic segment endpoint in any prescribed actual affine root chamber. -/
noncomputable section
namespace BGG.RootAffine
open Set

/-- Every integer crossing is within explicit finite bounds uniform in a small endpoint box. -/
theorem integer_crossing_bounds (x y₀ y t : ℝ) (n : ℤ)
    (hy : y₀-1 < y ∧ y < y₀+1) (ht : t ∈ Icc (0:ℝ) 1)
    (hn : (1-t)*x+t*y = (n : ℝ)) :
    n ∈ Finset.Icc ⌊min x (y₀-1)⌋ ⌈max x (y₀+1)⌉ := by
  let L := min x (y₀-1)
  let H := max x (y₀+1)
  have hlx : L ≤ x := min_le_left _ _
  have hly : L ≤ y := (min_le_right _ _).trans hy.1.le
  have hhx : x ≤ H := le_max_left _ _
  have hhy : y ≤ H := hy.2.le.trans (le_max_right _ _)
  have hl : L ≤ (1-t)*x+t*y := by
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hlx)
    have h₂ := mul_nonneg ht.1 (sub_nonneg.mpr hly)
    nlinarith
  have hh : (1-t)*x+t*y ≤ H := by
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hhx)
    have h₂ := mul_nonneg ht.1 (sub_nonneg.mpr hhy)
    nlinarith
  rw [hn] at hl hh
  have hfloor : (⌊L⌋ : ℝ) ≤ (n : ℝ) := (Int.floor_le L).trans hl
  have hceil : (n : ℝ) ≤ (⌈H⌉ : ℝ) := hh.trans (Int.le_ceil H)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hfloor,by exact_mod_cast hceil⟩

variable {ι M N : Type*} [Finite ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- The actual affine functional defining an integer root wall. -/
def integerWallFunctional (a : ι) (n : ℤ) : M →ᵃ[ℝ] ℝ :=
  (P.coroot' a).toAffineMap - AffineMap.const ℝ M (n : ℝ)

@[simp] theorem integerWallFunctional_apply (a : ι) (n : ℤ) (x : M) :
    integerWallFunctional P a n x = P.coroot' a x - (n : ℝ) := rfl

/-- In any prescribed actual chamber one can choose an endpoint so a segment from a
regular point never crosses two distinct geometric integer walls simultaneously. -/
theorem exists_generic_chamber_endpoint_mem_open (x y₀ : M)
    (hx : AffineRegular P x) (hy₀ : AffineRegular P y₀)
    (V : Set M) (hV : IsOpen V) (hy₀V : y₀ ∈ V) :
    ∃ y ∈ affineChamber P y₀, y ∈ V ∧
      ∀ (a : ι) (n : ℤ) (b : ι) (m : ℤ) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
        P.coroot' a (AffineMap.lineMap x y t) = (n : ℝ) →
        P.coroot' b (AffineMap.lineMap x y t) = (m : ℝ) →
        affineRootWall P a n = affineRootWall P b m := by
  classical
  letI := Fintype.ofFinite ι
  have hc (a : ι) : Continuous (P.coroot' a) :=
    (P.coroot' a).continuous_of_finiteDimensional
  let U : Set M := (affineChamber P y₀ ∩ V) ∩
    ⋂ a : ι, (P.coroot' a) ⁻¹' Ioo (P.coroot' a y₀-1) (P.coroot' a y₀+1)
  have hU : IsOpen U := ((isOpen_affineChamber P hc y₀).inter hV).inter
    (isOpen_iInter_of_finite (fun a => isOpen_Ioo.preimage (hc a)))
  have hyU : y₀ ∈ U := by
    refine ⟨⟨mem_affineChamber_self P hy₀,hy₀V⟩,mem_iInter.mpr ?_⟩
    intro a
    exact ⟨by linarith,by linarith⟩
  let lo (a : ι) : ℤ := ⌊min (P.coroot' a x) (P.coroot' a y₀-1)⌋
  let hi (a : ι) : ℤ := ⌈max (P.coroot' a x) (P.coroot' a y₀+1)⌉
  let J := Σ a : ι, ↥(Finset.Icc (lo a) (hi a))
  let F (j : J) : M →ᵃ[ℝ] ℝ := integerWallFunctional P j.1 j.2.val
  have hFc (j : J) : Continuous (F j) := (hc j.1).sub continuous_const
  have hFx (j : J) : F j x ≠ 0 := by
    change P.coroot' j.1 x - (j.2.val : ℝ) ≠ 0
    exact sub_ne_zero.mpr (hx j.1 j.2.val)
  obtain ⟨y,hy,_,hgen⟩ := BGG.Weight.AffineHyperplane.exists_generic_endpoint
    F hFc x hFx U hU ⟨y₀,hyU⟩
  refine ⟨y,hy.1.1,hy.1.2,?_⟩
  intro a n b m t ht ha hb
  have heq (c : ι) (k : ℤ)
      (h : P.coroot' c (AffineMap.lineMap x y t) = (k : ℝ)) :
      (1-t)*P.coroot' c x + t*P.coroot' c y = (k : ℝ) := by
    simpa only [AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul] using h
  have hna : n ∈ Finset.Icc (lo a) (hi a) :=
    integer_crossing_bounds _ _ _ _ n (mem_iInter.mp hy.2 a) ht (heq a n ha)
  have hmb : m ∈ Finset.Icc (lo b) (hi b) :=
    integer_crossing_bounds _ _ _ _ m (mem_iInter.mp hy.2 b) ht (heq b m hb)
  let ja : J := ⟨a,⟨n,hna⟩⟩
  let jb : J := ⟨b,⟨m,hmb⟩⟩
  by_contra hne
  have hne' : {z | F ja z = 0} ≠ {z | F jb z = 0} := by
    simpa only [F,ja,jb,integerWallFunctional_apply,sub_eq_zero,affineRootWall] using hne
  apply hgen ja jb hne' t
  constructor
  · change P.coroot' a (AffineMap.lineMap x y t) - (n : ℝ) = 0
    exact sub_eq_zero.mpr ha
  · change P.coroot' b (AffineMap.lineMap x y t) - (m : ℝ) = 0
    exact sub_eq_zero.mpr hb

/-- The global chamber endpoint statement is the special case of the whole ambient open set. -/
theorem exists_generic_chamber_endpoint (x y₀ : M)
    (hx : AffineRegular P x) (hy₀ : AffineRegular P y₀) :
    ∃ y ∈ affineChamber P y₀,
      ∀ (a : ι) (n : ℤ) (b : ι) (m : ℤ) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
        P.coroot' a (AffineMap.lineMap x y t) = (n : ℝ) →
        P.coroot' b (AffineMap.lineMap x y t) = (m : ℝ) →
        affineRootWall P a n = affineRootWall P b m := by
  obtain ⟨y,hy,_,hgen⟩ := exists_generic_chamber_endpoint_mem_open P x y₀ hx hy₀
    Set.univ isOpen_univ (Set.mem_univ y₀)
  exact ⟨y,hy,hgen⟩

end BGG.RootAffine
