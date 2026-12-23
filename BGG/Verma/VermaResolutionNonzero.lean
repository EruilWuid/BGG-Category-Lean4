import BGG.Verma.Indecomposable
import BGG.Verma.Hom
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic

/-! Exactness forces a differential to be nonzero on each distinct Verma summand. -/
noncomputable section
namespace BGG.VermaResolution
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- A Verma map from a distinct highest weight has image in the unique maximal submodule. -/
theorem range_le_maximal_of_ne {μ ν : H →ₗ[K] K} (hne : μ ≠ ν)
    (f : Verma.Space H Δ μ →ₗ[U] Verma.Space H Δ ν) :
    f.range ≤ Verma.maximalSubmodule H Δ ν := by
  apply Verma.proper_le_maximalSubmodule H Δ ν
  intro h
  have hf := LinearMap.range_eq_top.mp h
  have hn : f ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hf (Verma.generator H Δ ν)
    exact Verma.generator_ne_zero H Δ ν (by simpa only [he, LinearMap.zero_apply] using hx.symm)
  exact hne (Verma.highestWeight_eq_of_equiv H Δ
    (LinearEquiv.ofBijective f ⟨Verma.hom_injective H Δ f hn, hf⟩))

variable {I J M : Type*} [DecidableEq I] [DecidableEq J]

/-- The image of a sum of maps from distinct weights stays in the maximal submodule. -/
theorem range_sum_le_maximal {ν : H →ₗ[K] K} (a : I → H →ₗ[K] K)
    (ha : ∀ i, a i ≠ ν) (f : (⨁ i, Verma.Space H Δ (a i)) →ₗ[U] Verma.Space H Δ ν) :
    f.range ≤ Verma.maximalSubmodule H Δ ν := by
  rintro _ ⟨x, rfl⟩
  refine DirectSum.induction_on x (motive := fun z => f z ∈ Verma.maximalSubmodule H Δ ν) ?_ ?_ ?_
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro i z
    exact range_le_maximal_of_ne H Δ (ha i)
      (f.comp (DirectSum.lof U I (fun j => Verma.Space H Δ (a j)) i)) ⟨z, rfl⟩
  · intro z w hz hw
    rw [map_add]; exact Submodule.add_mem _ hz hw

/-- The outgoing differential is nonzero on any target summand whose weight is
different from every incoming summand's highest weight. -/
theorem next_ne_zero_on_factor [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
    (a : I → H →ₗ[K] K) (b : J → H →ₗ[K] K) (j : J) (hab : ∀ i, a i ≠ b j)
    (f : (⨁ i, Verma.Space H Δ (a i)) →ₗ[U] ⨁ j, Verma.Space H Δ (b j))
    (g : (⨁ j, Verma.Space H Δ (b j)) →ₗ[U] M) (he : Function.Exact f g) :
    g.comp (DirectSum.lof U J (fun k => Verma.Space H Δ (b k)) j) ≠ 0 := by
  intro hz
  let v := Verma.generator H Δ (b j)
  let t := DirectSum.lof U J (fun k => Verma.Space H Δ (b k)) j v
  have ht : g t = 0 := LinearMap.congr_fun hz v
  obtain ⟨x, hx⟩ := (he t).mp ht
  let p := DirectSum.component U J (fun k => Verma.Space H Δ (b k)) j
  have hmax : p (f x) ∈ Verma.maximalSubmodule H Δ (b j) :=
    range_sum_le_maximal H Δ a hab (p.comp f) ⟨x, rfl⟩
  rw [hx] at hmax
  have hv : p t = v := by simp [p, t]
  rw [hv] at hmax
  exact Verma.simpleGenerator_ne_zero H Δ (b j)
    ((Submodule.Quotient.mk_eq_zero _).mpr hmax)

end BGG.VermaResolution
