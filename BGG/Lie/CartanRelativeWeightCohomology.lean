import BGG.Lie.CartanRelativeNaturality
import BGG.Lie.CartanRelativeCohomology
import BGG.CategoryO.RelativeWeightPart

/-! Relative cohomology sees exactly the weight part of arbitrary coefficients. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V[" M "]" => RelativeWeightPart.obj H M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

include Δ in
/-- The image of a Cartan-equivariant relative cochain is in the ordinary weight part. -/
theorem cochain_mem_weightPart (M : ModuleCat.{u} U) (n : ℕ) (g : RelativeCochains (M := M) H n)
    (x : ⋀[K]^n (Space H)) : g x ∈ RelativeWeightPart.submodule H M := by
  let P := ordinaryWeightPart (V := M) H
  have h : ⊤ ≤ P.comap g.toLinearMap := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (exterior_weightSemisimple H Δ n)]
    apply iSup_le
    intro χ w hw
    exact Submodule.mem_iSup_of_mem χ (map_weightSpace_le g χ (LieSubmodule.mem_map_of_mem hw))
  exact h Submodule.mem_top

/-- Postcomposition with the weight-part inclusion is bijective on relative cochains. -/
def weightPartCochainEquiv (M : ModuleCat.{u} U) (n : ℕ) :
    RelativeCochains (M := (V[M]).obj) H n ≃ₗ[K] RelativeCochains (M := M) H n := by
  let f := relativeMap H (RelativeWeightPart.inclusion H M) n
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    apply LieModuleHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun c : RelativeCochains (M := M) H n => c x) h
  · intro g
    let q : RelativeCochains (M := (V[M]).obj) H n :=
      { toLinearMap := g.toLinearMap.codRestrict ((RelativeWeightPart.submodule H M).restrictScalars K)
          (cochain_mem_weightPart H Δ M n g)
        map_lie' := fun {h x} => Subtype.ext (g.map_lie h x) }
    exact ⟨q,LieModuleHom.ext (fun _ => rfl)⟩

theorem weightPartCochainEquiv_differential (M : ModuleCat.{u} U) (n : ℕ)
    (g : RelativeCochains (M := (V[M]).obj) H n) :
    weightPartCochainEquiv H Δ M (n+1) (relativeDifferential H Δ n g) =
      relativeDifferential H Δ n (weightPartCochainEquiv H Δ M n g) :=
  (relativeDifferential_natural H Δ (RelativeWeightPart.inclusion H M) n g).symm

/-- The cochain comparison for weight parts restricts to closed cochains. -/
def weightPartCyclesEquiv (M : ModuleCat.{u} U) (n : ℕ) :
    relativeCocycles (M := (V[M]).obj) H Δ n ≃ₗ[K] relativeCocycles (M := M) H Δ n := by
  let e := weightPartCochainEquiv H Δ M n
  let e' := weightPartCochainEquiv H Δ M (n+1)
  apply e.ofSubmodules
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    change relativeDifferential H Δ n (e g) = 0
    rw [← weightPartCochainEquiv_differential H Δ M n g,LinearMap.mem_ker.mp hg,map_zero]
  · intro hx
    obtain ⟨g,rfl⟩ := e.surjective x
    refine ⟨g,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply e'.injective
    rw [map_zero]
    exact (weightPartCochainEquiv_differential H Δ M n g).trans hx

theorem weightPartCyclesEquiv_intoCycles (M : ModuleCat.{u} U) (n : ℕ)
    (g : RelativeCochains (M := (V[M]).obj) H n) :
    weightPartCyclesEquiv H Δ M (n+1) (relativeIntoCycles H Δ n g) =
      relativeIntoCycles H Δ n (weightPartCochainEquiv H Δ M n g) := by
  apply Subtype.ext
  change ((weightPartCochainEquiv H Δ M (n+1)).ofSubmodules _ _ _ _).val = _
  rw [LinearEquiv.ofSubmodules_apply]
  exact weightPartCochainEquiv_differential H Δ M n g

/-- Lie cohomology relative to the Cartan is unchanged by passing to the weight part of coefficients. -/
def weightPartCohomologyEquiv (M : ModuleCat.{u} U) (n : ℕ) :
    RelativeCohomology (M := (V[M]).obj) H Δ n ≃ₗ[K] RelativeCohomology (M := M) H Δ n := by
  apply Submodule.Quotient.equiv _ _ (weightPartCyclesEquiv H Δ M n)
  cases n with
  | zero => exact Submodule.map_bot _
  | succ n =>
    change (relativeIntoCycles (M := (V[M]).obj) H Δ n).range.map
      (weightPartCyclesEquiv H Δ M (n+1)).toLinearMap = (relativeIntoCycles (M := M) H Δ n).range
    ext x
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨weightPartCochainEquiv H Δ M n g,(weightPartCyclesEquiv_intoCycles H Δ M n g).symm⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨g,rfl⟩ := (weightPartCochainEquiv H Δ M n).surjective c
      exact ⟨_,⟨g,rfl⟩,weightPartCyclesEquiv_intoCycles H Δ M n g⟩

end BGG.Lie.CartanQuotient
