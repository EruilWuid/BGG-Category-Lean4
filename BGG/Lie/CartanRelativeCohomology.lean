import BGG.Lie.CartanRelativeDifferential

/-! The actual relative Cartan Chevalley--Eilenberg cohomology quotient. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) {M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

/-- The closed relative cochains are the kernel of the actual relative differential. -/
def relativeCocycles (n : ℕ) : Submodule K (RelativeCochains (M := M) H n) :=
  (relativeDifferential H Δ n).ker

/-- The incoming map lands in the closed relative cochains by the square-zero identity. -/
def relativeIntoCycles (n : ℕ) :
    RelativeCochains (M := M) H n →ₗ[K] relativeCocycles (M := M) H Δ (n+1) :=
  (relativeDifferential H Δ n).codRestrict _ (relativeDifferential_squared H Δ n)

/-- There are no boundaries in degree zero, and in positive degree they are the incoming range. -/
def relativeBoundaries : (n : ℕ) → Submodule K (relativeCocycles (M := M) H Δ n)
  | 0 => ⊥
  | n+1 => (relativeIntoCycles H Δ n).range

/-- Relative Lie algebra cohomology is the actual Cartan-equivariant CE cochain quotient. -/
abbrev RelativeCohomology (n : ℕ) :=
  relativeCocycles (M := M) H Δ n ⧸ relativeBoundaries (M := M) H Δ n

end BGG.Lie.CartanQuotient

