import BGG.Weight.RationalAffineRootWords
import BGG.Weight.RationalParameterRealization
import BGG.Weight.RationalRootRestriction
import BGG.Weight.RationalRootExtensionProperties
import BGG.Weight.AffinePointStabilizer

/-! Fixed affine root words over any characteristic-zero field are products of actual point walls. -/
noncomputable section
namespace BGG.Weight.RationalAffine
variable {I A V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]

/-- An injective normalized parameter realization detects actual fixed affine words exactly. -/
theorem scalarWord_fixed_iff_parameter (K : Type*) [Field K] [CharZero K]
    (f : V →ₗ[ℚ] K) (hf : Function.Injective f) (v₀ : V) (h₀ : f v₀ = 1)
    (r c : A → I → ℚ) (w : List (A × ℤ)) (x : I → V) :
    scalarWord K r c w (mapVector f x) = mapVector f x ↔ parameterWord v₀ r c w x = x := by
  rw [← parameterWord_intertwine K f v₀ h₀]
  exact (mapVector_injective f hf).eq_iff

/-- Two faithful normalized realizations preserve exactly the same fixed-word equations. -/
theorem scalarWord_fixed_iff_realizations (K : Type*) [Field K] [CharZero K]
    (fK : V →ₗ[ℚ] K) (hfK : Function.Injective fK)
    (fR : V →ₗ[ℚ] ℝ) (hfR : Function.Injective fR)
    (v₀ : V) (hK : fK v₀ = 1) (hR : fR v₀ = 1)
    (r c : A → I → ℚ) (w : List (A × ℤ)) (x : I → V) :
    scalarWord K r c w (mapVector fK x) = mapVector fK x ↔
      scalarWord ℝ r c w (mapVector fR x) = mapVector fR x := by
  rw [scalarWord_fixed_iff_parameter K fK hfK v₀ hK,
    scalarWord_fixed_iff_parameter ℝ fR hfR v₀ hR]
end BGG.Weight.RationalAffine

namespace BGG.RootAffine
variable {ι M N : Type*} [Fintype ι]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- Membership in the actual point-wall subgroup gives a word all of whose walls pass through the point. -/
theorem exists_fixed_reflectionWord_of_mem_pointWallGroup (ξ : M) (g : Equiv.Perm M)
    (hg : g ∈ pointWallGroup P ξ) :
    ∃ w : List (ι × ℤ), (∀ p ∈ w, P.coroot' p.1 ξ = (p.2 : ℝ)) ∧
      reflectionWord P w = g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨a,n,ha,rfl⟩ := hg
      refine ⟨[(a,n)],?_,by simp⟩
      intro p hp
      have hp' : p = (a,n) := List.mem_singleton.mp hp
      simpa only [hp'] using ha
  | one => exact ⟨[],by simp,rfl⟩
  | mul g h hg hh ihg ihh =>
      obtain ⟨w,hw,hwg⟩ := ihg
      obtain ⟨u,hu,huh⟩ := ihh
      refine ⟨w ++ u,?_,?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hw p hp
        · exact hu p hp
      · rw [reflectionWord_append,hwg,huh]
  | inv g hg ih =>
      obtain ⟨w,hw,hwg⟩ := ih
      refine ⟨w.reverse,?_,?_⟩
      · intro p hp
        exact hw p (List.mem_reverse.mp hp)
      · rw [reflectionWord_reverse,hwg]
end BGG.RootAffine

namespace BGG.Weight.RationalRootBasis
open Module
open BGG.RootAffine BGG.Weight.RationalAffine
variable {ι I K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [Module ℚ M] [IsScalarTower ℚ K M]
  [AddCommGroup N] [Module K N] [Module ℚ N] [IsScalarTower ℚ K N]
  [Fintype I] [DecidableEq I]
  (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic]
  (b : Basis I ℚ (P.rootSpan ℚ))
attribute [local instance] rationalPairingValued
local notation "PQ" => P.restrictScalars ℚ
local notation "PR" => RationalRootExtension.extend b PQ

/-- Genuine original basis coordinates detect the fixed-point equation for each actual word. -/
theorem original_word_fixed_iff_scalar (ξ : M) (w : List (ι × ℤ)) :
    reflectionWord P w ξ = ξ ↔
      scalarWord K (rootCoefficients P b) (corootCoefficients P b) w
        (fun i => (originalBasis P b).repr ξ i) = (fun i => (originalBasis P b).repr ξ i) := by
  rw [← original_word_coordinates P b w ξ]
  constructor
  · intro h
    rw [h]
  · intro h
    apply (originalBasis P b).repr.injective
    ext i
    exact congrFun h i

/-- The same finite rational parameter vector faithfully compares actual fixed words in both fields. -/
theorem original_word_fixed_iff_real {V : Type*} [AddCommGroup V] [Module ℚ V]
    (fK : V →ₗ[ℚ] K) (hfK : Function.Injective fK)
    (fR : V →ₗ[ℚ] ℝ) (hfR : Function.Injective fR)
    (v₀ : V) (hK : fK v₀ = 1) (hR : fR v₀ = 1)
    (x : I → V) (ξ : M)
    (hcoord : mapVector fK x = fun i => (originalBasis P b).repr ξ i)
    (w : List (ι × ℤ)) :
    reflectionWord P w ξ = ξ ↔
      reflectionWord PR w (mapVector fR x) = mapVector fR x := by
  rw [original_word_fixed_iff_scalar P b,← hcoord,extended_word_apply]
  exact scalarWord_fixed_iff_realizations K fK hfK fR hfR v₀ hK hR
    (rootCoefficients P b) (corootCoefficients P b) w x

/-- In the same faithful parameter realizations, exactly the same integer root walls contain the point. -/
theorem original_wall_iff_real {V : Type*} [AddCommGroup V] [Module ℚ V]
    (fK : V →ₗ[ℚ] K) (hfK : Function.Injective fK)
    (fR : V →ₗ[ℚ] ℝ) (hfR : Function.Injective fR)
    (v₀ : V) (hK : fK v₀ = 1) (hR : fR v₀ = 1)
    (x : I → V) (ξ : M)
    (hcoord : mapVector fK x = fun i => (originalBasis P b).repr ξ i)
    (a : ι) (n : ℤ) :
    P.coroot' a ξ = (n : K) ↔ (PR).coroot' a (mapVector fR x) = (n : ℝ) := by
  rw [← reflection_fixed_iff P a n ξ,← reflection_fixed_iff PR a n (mapVector fR x)]
  simpa only [reflectionWord_cons,reflectionWord_nil,mul_one] using
    original_word_fixed_iff_real P b fK hfK fR hfR v₀ hK hR x ξ hcoord [(a,n)]

include b
/-- Every actual affine group element fixing a point over any characteristic-zero field
is a word of actual integer root reflections whose walls all pass through that point. -/
theorem exists_fixed_reflectionWord_of_fixed [Finite ι] [P.IsReduced]
    (ξ : M) (g : Equiv.Perm M) (hg : g ∈ group P) (hfix : g ξ = ξ) :
    ∃ w : List (ι × ℤ), (∀ p ∈ w, P.coroot' p.1 ξ = (p.2 : K)) ∧
      reflectionWord P w = g := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let coords : I → K := fun i => (originalBasis P b).repr ξ i
  let U : Submodule ℚ K := Submodule.span ℚ (insert (1 : K) (Set.range coords))
  letI : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ
    ((Set.finite_range coords).insert 1)
  let v₀ : U := ⟨1,Submodule.subset_span (Set.mem_insert 1 (Set.range coords))⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have he := congrArg (fun v : U => (v : K)) h
    exact one_ne_zero he
  let x : I → U := fun i => ⟨coords i,Submodule.subset_span
    (Set.mem_insert_of_mem 1 (Set.mem_range_self i))⟩
  let fK : U →ₗ[ℚ] K := U.subtype
  have hfK : Function.Injective fK := Subtype.val_injective
  have hK : fK v₀ = 1 := rfl
  have hcoord : mapVector fK x = fun i => (originalBasis P b).repr ξ i := rfl
  obtain ⟨fR,hfR,hR⟩ := BGG.Weight.exists_normalized_real_linearMap U v₀ hv₀
  obtain ⟨w,hw⟩ := exists_reflectionWord_of_mem P g hg
  have hwfix : reflectionWord P w ξ = ξ := by rw [hw]; exact hfix
  have hwR : reflectionWord PR w (mapVector fR x) = mapVector fR x :=
    (original_word_fixed_iff_real P b fK hfK fR hfR v₀ hK hR x ξ hcoord w).mp hwfix
  have hgR : reflectionWord PR w ∈ pointWallGroup PR (mapVector fR x) :=
    (mem_pointWallGroup_iff PR (mapVector fR x) (reflectionWord PR w)).mpr
      ⟨reflectionWord_mem_group PR w,hwR⟩
  obtain ⟨u,hu,huw⟩ := exists_fixed_reflectionWord_of_mem_pointWallGroup PR
    (mapVector fR x) (reflectionWord PR w) hgR
  refine ⟨u,?_,?_⟩
  · intro p hp
    exact (original_wall_iff_real P b fK hfK fR hfR v₀ hK hR x ξ hcoord p.1 p.2).mpr
      (hu p hp)
  · exact (reflectionWord_eq_of_extended_eq P b u w huw).trans hw
end BGG.Weight.RationalRootBasis


