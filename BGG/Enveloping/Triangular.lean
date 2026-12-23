import BGG.Enveloping.PBW.Blocks
import BGG.Lie.RootTriangular

/-! PBW multiplication factorizations for an actual split semisimple root datum. -/
noncomputable section
namespace BGG.Enveloping
open Module TensorProduct LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The PBW triangular factorization constructed from the chosen positive roots. -/
def triangularPBWEquiv :
    (UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K H) ⊗[K]
      UniversalEnvelopingAlgebra K (nPos H Δ) ≃ₗ[K] UniversalEnvelopingAlgebra K L :=
  tripleDirectSumPBWEquiv (Module.finBasis K (nNeg H Δ)) (Module.finBasis K H)
    (Module.finBasis K (nPos H Δ)) (triangularEquiv H Δ)

@[simp] theorem triangularPBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra K (nNeg H Δ))
    (h : UniversalEnvelopingAlgebra K H) (y : UniversalEnvelopingAlgebra K (nPos H Δ)) :
    triangularPBWEquiv H Δ ((x ⊗ₜ[K] h) ⊗ₜ[K] y) =
      envelopingMap (nNeg H Δ).incl x * envelopingMap H.incl h *
        envelopingMap (nPos H Δ).incl y :=
  tripleDirectSumPBWEquiv_tmul _ _ _ (nNeg H Δ).incl H.incl (nPos H Δ).incl
    (triangularEquiv H Δ) (by intros; rfl) x h y

/-- Negative-root PBW factorization for induction from the upper Borel. -/
def negativeBorelPBWEquiv :
    UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K (bPos H Δ) ≃ₗ[K]
      UniversalEnvelopingAlgebra K L :=
  directSumPBWEquiv (Module.finBasis K (nNeg H Δ)) (Module.finBasis K (bPos H Δ))
    (negativeBorelEquiv H Δ)

@[simp] theorem negativeBorelPBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra K (nNeg H Δ))
    (y : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    negativeBorelPBWEquiv H Δ (x ⊗ₜ[K] y) =
      envelopingMap (nNeg H Δ).incl x * envelopingMap (bPos H Δ).incl y :=
  directSumPBWEquiv_tmul _ _ (negativeBorelEquiv H Δ)
    (nNeg H Δ).incl (bPos H Δ).incl
    (by intro x y; exact negativeBorelEquiv_apply H Δ (x,y)) x y

/-- The induction factorization respects the full right upper-Borel action. -/
theorem negativeBorelPBWEquiv_right_mul
    (t : UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K (bPos H Δ))
    (z : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    negativeBorelPBWEquiv H Δ (tensorRightMul z t) =
      negativeBorelPBWEquiv H Δ t * envelopingMap (bPos H Δ).incl z :=
  directSumPBWEquiv_right_mul _ _ (negativeBorelEquiv H Δ)
    (nNeg H Δ).incl (bPos H Δ).incl
    (by intro x y; exact negativeBorelEquiv_apply H Δ (x,y)) t z

/-- The inverse factorization transports right Borel multiplication to the second factor. -/
theorem negativeBorelPBWEquiv_symm_right_mul
    (x : UniversalEnvelopingAlgebra K L) (z : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    (negativeBorelPBWEquiv H Δ).symm (x * envelopingMap (bPos H Δ).incl z) =
      tensorRightMul z ((negativeBorelPBWEquiv H Δ).symm x) := by
  apply (negativeBorelPBWEquiv H Δ).injective
  rw [LinearEquiv.apply_symm_apply, negativeBorelPBWEquiv_right_mul,
    LinearEquiv.apply_symm_apply]

/-- The ordered negative-root monomials are a basis, ready for Verma induction. -/
def negativeMonomialBasis : Basis (OrderedWord (Module.finrank K (nNeg H Δ))) K
    (UniversalEnvelopingAlgebra K (nNeg H Δ)) :=
  orderedMonomialBasis (Module.finBasis K (nNeg H Δ))

end BGG.Enveloping

