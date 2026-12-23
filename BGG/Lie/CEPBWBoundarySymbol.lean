import BGG.Lie.CEPBWSymbol
import BGG.Lie.CEPBWFiltration
import BGG.Lie.CEFreeChain

/-! The symbol of the full free boundary is the polynomial Koszul boundary. -/
noncomputable section
namespace BGG.CEPBWSymbol
open Module PBW PolynomialKoszul CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)] {n : ℕ}
local notation "U" => UniversalEnvelopingAlgebra K L

/-- A coefficient of degree at most d has no symbol in degree d+1. -/
theorem symbol_tmul_succ_zero (b : Basis (Fin n) K L) (d q : ℕ) (u : U)
    (hu : u ∈ wordFiltration b d) (w : ⋀[K]^q L) :
    symbolTensor b (d+1) q (u ⊗ₜ[K] w) = 0 := by
  have hp := (mem_wordFiltration_iff_totalDegree b d u).mp hu
  simp only [symbolTensor, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.id_apply, MvPolynomial.homogeneousComponent_eq_zero (d+1) (polynomialCoordinates b u) (Nat.lt_succ_of_le hp),
    TensorProduct.zero_tmul]

/-- The bracket term contributes zero to the next coefficient degree. -/
theorem symbol_freeBoundaryU_wedge (b : Basis (Fin n) K L) (d q : ℕ) (u : U)
    (hu : u ∈ wordFiltration b d) (v : Fin (q+1) → L) :
    symbolTensor b (d+1) q (freeBoundaryU q (u ⊗ₜ[K] exteriorPower.ιMulti K (q+1) v)) =
      differential b q (symbolTensor b d (q+1) (u ⊗ₜ[K] exteriorPower.ιMulti K (q+1) v)) := by
  simp only [freeBoundaryU, LinearMap.add_apply, map_add, TensorProduct.AlgebraTensorModule.map_tmul,
    LinearMap.id_apply, symbol_tmul_succ_zero b d q u hu, add_zero]
  exact symbol_freeActionBoundary b d q u hu v

/-- Equality of the leading full boundary and polynomial Koszul boundary on every
chain of coefficient filtration degree at most d. -/
theorem symbol_freeBoundaryU (b : Basis (Fin n) K L) (d q : ℕ)
    (t : U ⊗[K] (⋀[K]^(q+1) L)) (ht : t ∈ CEPBWFiltration.level b (q+1) d) :
    symbolTensor b (d+1) q (freeBoundaryU q t) =
      differential b q (symbolTensor b d (q+1) t) := by
  let f := (symbolTensor b (d+1) q).comp ((freeBoundaryU (K := K) (L := L) q).restrictScalars K)
  let g := (differential b q).restrictScalars K |>.comp (symbolTensor b d (q+1))
  have hlevel : CEPBWFiltration.level b (q+1) d ≤ (f - g).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    let insert := TensorProduct.mk K U (⋀[K]^(q+1) L) u
    have h : f.comp insert = g.comp insert := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      exact symbol_freeBoundaryU_wedge b d q u hu
    exact sub_eq_zero.mpr (DFunLike.congr_fun h w)
  exact sub_eq_zero.mp (hlevel ht)

end BGG.CEPBWSymbol
