import BGG.Center.CartanCoordinates
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual filtered image of Harish--Chandra on highest homogeneous components. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Harish--Chandra followed by the actual Cartan polynomial coordinates. -/
def centralPolynomialHom : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K]
    MvPolynomial Δ.support K := (cartanPolynomial H Δ).comp (harishChandraHom H Δ)

@[simp] theorem centralPolynomialHom_apply (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    centralPolynomialHom H Δ z = centralPolynomial H Δ z := rfl

/-- Degree-d highest components of actual central elements whose HC image has degree at most d. -/
def harishChandraTopImage (d : ℕ) : Submodule K (MvPolynomial Δ.support K) where
  carrier := {p | ∃ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
    (centralPolynomialHom H Δ z).totalDegree ≤ d ∧
      homogeneousComponent d (centralPolynomialHom H Δ z) = p}
  zero_mem' := ⟨0, by simp only [map_zero, totalDegree_zero, Nat.zero_le], by simp only [map_zero]⟩
  add_mem' := by
    rintro p q ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z+w,?_,by rw [map_add, map_add]⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le hz hw)
  smul_mem' := by
    rintro r p ⟨z,hz,rfl⟩
    refine ⟨r•z,?_,by rw [map_smul, map_smul]⟩
    rw [map_smul]
    exact (totalDegree_smul_le r _).trans hz

/-- Membership explicitly includes a real central lift and a bound on its HC polynomial. -/
theorem mem_harishChandraTopImage (d : ℕ) (p : MvPolynomial Δ.support K) :
    p ∈ harishChandraTopImage H Δ d ↔
    ∃ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
      (centralPolynomial H Δ z).totalDegree ≤ d ∧
        homogeneousComponent d (centralPolynomial H Δ z) = p := Iff.rfl

theorem harishChandraTopImage_homogeneous (d : ℕ) {p : MvPolynomial Δ.support K}
    (hp : p ∈ harishChandraTopImage H Δ d) : p.IsHomogeneous d := by
  obtain ⟨z,hz,rfl⟩ := hp
  exact homogeneousComponent_isHomogeneous d _

end BGG.Center

