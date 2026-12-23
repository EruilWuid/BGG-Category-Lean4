import BGG.Examples.Sl2.RootVerma
import BGG.Verma.JordanNonsplit

/-! The explicit nonsplit self-extension in the exercise of §3.1. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight

open BorelJordan
local notation "b" => generatorBasis H Δ
variable (μ : ℂ)
local notation "J" => Middle H Δ (w μ) (w 1)
local notation "p" => BorelJordan.quotient H Δ (w μ) (w 1)
local notation "i" => BorelJordan.embed H Δ (w μ) (w 1)
local notation "N" => Plane H Δ (w μ) (w 1)
local notation "v" => pair H Δ (w μ) (w 1)

theorem jordan_plane :
    finrank ℂ (N) = 2 ∧
    (∀ s t : ℂ, UniversalEnvelopingAlgebra.ι ℂ (Lie.Triangular.cartanToBorel (b) hInDiagonal) •
      v s t = v (μ*s+t) (μ*t)) ∧
    (∀ s t : ℂ, UniversalEnvelopingAlgebra.ι ℂ (Lie.Triangular.positiveToBorel (b)
      ⟨e,by change e ∈ nPos H Δ; rw [nPos_eq]; exact eInPositive.property⟩) • v s t = 0) := by
  refine ⟨plane_dim _ _ _ _, ?_, fun s t => positive_pair _ _ _ _ _ s t⟩
  intro s t
  rw [cartan_pair,diagonalWeight_h,diagonalWeight_h,one_mul]

def jordanInclusion : Verma.Delta μ →ₗ[U] J :=
  (i).comp (vermaComparison μ).symm.toLinearMap

def jordanProjection : J →ₗ[U] Verma.Delta μ :=
  (vermaComparison μ).toLinearMap.comp (p)

theorem jordan_exact :
    Function.Injective (jordanInclusion μ) ∧ Function.Surjective (jordanProjection μ) ∧
    Function.Exact (jordanInclusion μ) (jordanProjection μ) := by
  obtain ⟨hi,hp,he⟩ := induced_exact H Δ (w μ) (w 1)
  let a := vermaComparison μ
  refine ⟨hi.comp a.symm.injective,a.surjective.comp hp,?_⟩
  intro x
  change a (p x) = 0 ↔ ∃ y, i (a.symm y) = x
  rw [a.map_eq_zero_iff,he x]
  exact ⟨fun ⟨y,hy⟩ => ⟨a y,by rw [LinearEquiv.symm_apply_apply,hy]⟩,
    fun ⟨y,hy⟩ => ⟨a.symm y,hy⟩⟩

private theorem direction_ne : w 1 ≠ 0 := by
  intro hz
  have he := DFunLike.congr_fun hz hInDiagonal
  simp at he

theorem jordan_nonsplit :
    ¬ ∃ s : Verma.Delta μ →ₗ[U] J, (jordanProjection μ).comp s = LinearMap.id := by
  rintro ⟨s,hs⟩
  apply nonsplit H Δ (w μ) (w 1) direction_ne
  refine ⟨s.comp (vermaComparison μ).toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  apply (vermaComparison μ).injective
  exact LinearMap.congr_fun hs (vermaComparison μ x)

theorem jordan_not_in_O :
    ¬ IsInCategoryO ℂ Algebra H positiveSubalgebra (J) := by
  have hn := middle_not_in_O H Δ (w μ) (w 1) direction_ne
  exact (congrArg (fun A => ¬ IsInCategoryO ℂ Algebra H A (J)) nPos_eq).mp hn

end BGG.Sl2
