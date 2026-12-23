import BGG.Verma.WeakBGGTerms

/-! PBW comparison of the relative and negative-subalgebra chain groups. -/
noncomputable section
namespace BGG.Verma.WeakBGGTermPBW
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower

/-- The negative complement gives a linear equivalence on every exterior power. -/
def exteriorEquiv (n : ℕ) :
    (⋀[K]^n (nNeg H Δ)) ≃ₗ[K] WeakBGGTerms.Fiber H Δ n :=
  LinearEquiv.ofBijective
    (exteriorPower.map n (Lie.BorelQuotient.negativeEquiv H Δ).toLinearMap)
    ⟨exteriorPower.map_injective_field (Lie.BorelQuotient.negativeEquiv H Δ).injective,
      exteriorPower.map_surjective (Lie.BorelQuotient.negativeEquiv H Δ).surjective⟩

/-- PBW identifies each relative term with the free term for the negative subalgebra. -/
def termEquiv (n : ℕ) :
    (UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] (⋀[K]^n (nNeg H Δ))) ≃ₗ[K]
      WeakBGGTerms.Term H Δ n :=
  (TensorProduct.congr (LinearEquiv.refl K _) (exteriorEquiv H Δ n)).trans
    (Induction.borelPBWEquiv (V := WeakBGGTerms.Fiber H Δ n) H Δ).symm

/-- The comparison sends each negative-root factor to its quotient class. -/
theorem termEquiv_tmul_wedge (n : ℕ) (a : UniversalEnvelopingAlgebra K (nNeg H Δ))
    (v : Fin n → nNeg H Δ) :
    termEquiv H Δ n (a ⊗ₜ[K] exteriorPower.ιMulti K n v) =
      Induction.tensor (PBW.envelopingMap (bPos H Δ).incl)
        (PBW.envelopingMap (nNeg H Δ).incl a)
        (exteriorPower.ιMulti K n (fun i =>
          Lie.BorelQuotient.quotientMap H Δ (v i : L))) := by
  unfold termEquiv
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change Induction.fromPBW _ _ (a ⊗ₜ[K]
    exteriorPower.map n (Lie.BorelQuotient.negativeEquiv H Δ).toLinearMap
      (exteriorPower.ιMulti K n v)) = _
  rw [Induction.fromPBW_tmul, exteriorPower.map_apply_ιMulti]
  rfl

end BGG.Verma.WeakBGGTermPBW
