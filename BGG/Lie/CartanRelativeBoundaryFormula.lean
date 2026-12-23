import BGG.Lie.CartanRelativeAugmentation

/-! The actual relative projective boundary on exterior and enveloping generators. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation CEFreeCochains CEFreeCohomology
open scoped ModuleCat.Algebra TensorProduct BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L)
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "C[" n "]" => projectiveTerm H Δ n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- The universal relative cochain, obtained by evaluating the identity of the representing term. -/
def universalCochain (n : ℕ) : RelativeCochains (M := (C[n]).obj) H n :=
  termHomEquiv H Δ n (C[n]) (𝟙 (C[n]))

theorem universalCochain_on_basis (n : ℕ) (i : Fin (Module.finrank K Q[n])) :
    universalCochain H Δ n (exteriorBasis H Δ n i) = termGenerator H Δ n i := by
  rw [universalCochain,termHomEquiv_apply]
  rfl

/-- The projective boundary evaluated on the universal cochain is the relative differential. -/
theorem boundary_universalCochain (n : ℕ) (v : Q[n+1]) :
    (projectiveBoundary H Δ n).hom.hom (universalCochain H Δ (n+1) v) =
      relativeDifferential H Δ n (universalCochain H Δ n) v := by
  let d := projectiveBoundary H Δ n
  have h := termHomEquiv_natural H Δ (n+1) (𝟙 (C[n+1])) d
  rw [Category.id_comp] at h
  have he := congrArg (fun f : RelativeCochains (M := (C[n]).obj) H (n+1) => f v) h
  change termHomEquiv H Δ (n+1) (C[n]) d v =
    relativeMap H d.hom (n+1) (universalCochain H Δ (n+1)) v at he
  rw [relativeMap_apply] at he
  have hd := termHomEquiv_boundary H Δ n (C[n]) (𝟙 (C[n]))
  rw [Category.comp_id] at hd
  exact he.symm.trans (congrArg (fun f : RelativeCochains (M := (C[n]).obj) H (n+1) => f v) hd)

/-- Projection of the exterior tail recovers the original tuple with that coordinate omitted. -/
theorem exteriorProjection_section_tail (n : ℕ) (v : Fin (n+1) → Space H) (i : Fin (n+1)) :
    exteriorProjection H n (exteriorPower.ιMulti K n (i.removeNth (rootSection H Δ ∘ v))) =
      exteriorPower.ιMulti K n (i.removeNth v) := by
  change exteriorPower.map n (quotientMap H).toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  simp only [Function.comp_apply,Fin.removeNth_apply,LieModuleHom.coe_toLinearMap,rootSection_rightInverse]

/-- On an exterior wedge the relative boundary is the sum of the actual root
actions on the omitted-coordinate wedges plus the projected bracket term. -/
theorem projectiveBoundary_universal_wedge (n : ℕ) (v : Fin (n+1) → Space H) :
    (projectiveBoundary H Δ n).hom.hom (universalCochain H Δ (n+1) (exteriorPower.ιMulti K (n+1) v)) =
      (∑ i : Fin (n+1), (-1:ℤ)^(i:ℕ) • (ι (rootSection H Δ (v i)) •
        universalCochain H Δ n (exteriorPower.ιMulti K n (i.removeNth v)))) +
      universalCochain H Δ n (exteriorProjection H n
        (freeComplexBracket n (exteriorPower.ιMulti K (n+1) (rootSection H Δ ∘ v)))) := by
  rw [boundary_universalCochain]
  change differentialMap H Δ n (universalCochain H Δ n) (exteriorPower.ιMulti K (n+1) v) = _
  rw [differentialMap_apply,exteriorPower.map_apply_ιMulti]
  let f := pullback H n (universalCochain H Δ n)
  let w := exteriorPower.ιMulti K (n+1) (rootSection H Δ ∘ v)
  change extend f (freeComplexD n ((1:U) ⊗ₜ[K] w)) = _
  rw [freeComplexD_tmul,one_smul,map_add,extend_tmul,one_smul]
  change extend f (freeActionWedge n (exteriorPower.ιMulti K (n+1) (rootSection H Δ ∘ v))) +
    universalCochain H Δ n (exteriorProjection H n (freeComplexBracket n w)) = _
  rw [freeActionWedge_ιMulti,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,extend_tmul]
  change (-1:ℤ)^(i:ℕ) • (ι (rootSection H Δ (v i)) •
    universalCochain H Δ n (exteriorProjection H n
      (exteriorPower.ιMulti K n (i.removeNth (rootSection H Δ ∘ v))))) = _
  rw [exteriorProjection_section_tail]

end BGG.Lie.CartanQuotient

