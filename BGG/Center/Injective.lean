import BGG.Center.RootRestriction
import BGG.Center.RootFilteredProjection
import BGG.Center.SymbolReindex

/-! Injectivity of the actual Harish--Chandra homomorphism by highest PBW symbols. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial BGG.PBW LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A central element with zero Harish--Chandra projection is zero.
The highest symbol is an adjoint invariant, detected by its Cartan restriction. -/
theorem eq_zero_of_harishChandraProjection_eq_zero
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : harishChandraProjection H Δ z.val = 0) : z = 0 := by
  classical
  apply Subtype.ext
  change z.val = 0
  by_contra hn
  let e := (Fintype.equivFin (Δ.support ⊕ H.root)).symm
  let b := (fullRootBasis H (cartanBasis H Δ)).reindex e.symm
  have hb : b.reindex e = fullRootBasis H (cartanBasis H Δ) := by
    ext i
    simp [b]
  obtain ⟨d, hd, hne⟩ := exists_nonzero_polynomialSymbol b hn
  cases d with
  | zero =>
    exact hn (eq_zero_of_harishChandra_eq_zero_of_mem_wordFiltration_zero H Δ b hd hz)
  | succ d =>
    have hp : (MvPolynomial.renameEquiv K e) (polynomialSymbol b (d+1) z.val) = 0 := by
      apply rootCartanRestriction_eq_zero H Δ
      · exact cartanRestriction_pbw_symbol_eq_zero_of_harishChandra_eq_zero H Δ e d hd hz
      · intro x
        have hi := polynomialSymbol_central_invariant_reindex b e z hd x
        rw [hb] at hi
        exact hi
    exact hne ((MvPolynomial.renameEquiv K e).injective (by simpa only [map_zero] using hp))

/-- Harish--Chandra is injective on the center, with no extra invariant-theory assumptions. -/
theorem harishChandraHom_injective : Function.Injective (harishChandraHom H Δ) := by
  intro z w h
  apply sub_eq_zero.mp
  apply eq_zero_of_harishChandraProjection_eq_zero H Δ
  change harishChandraHom H Δ (z-w) = 0
  rw [map_sub, h, sub_self]

/-- The map to the proved dot-invariant polynomial target is injective. -/
theorem harishChandraInvariantHom_injective :
    Function.Injective (harishChandraInvariantHom H Δ) := by
  intro z w h
  apply harishChandraHom_injective H Δ
  apply (cartanPolynomialEquiv H Δ).injective
  exact congrArg Subtype.val h

end BGG.Center
