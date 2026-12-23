import BGG.Lie.CEPBWSymbolKernel
import BGG.Lie.PolynomialKoszulHomogeneous

/-! Exactness of the native free Chevalley--Eilenberg differential in positive degrees. -/
noncomputable section
namespace BGG.CEFreeExactness
open Module PBW CEPBWSymbol CEPBWFiltration PolynomialKoszul CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)] {n : ℕ}
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The leading symbol takes values in the designated homogeneous coefficient component. -/
theorem component_symbol (b : Basis (Fin n) K L) (d q : ℕ) (z : U ⊗[K] (⋀[K]^q L)) :
    coefficientComponent K L n q d (symbolTensor b d q z) = symbolTensor b d q z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    simp only [coefficientComponent,symbolTensor,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
  | add a c ha hc => simp only [map_add,ha,hc]

/-- Lift a homogeneous polynomial coefficient back to its ordered PBW representative. -/
def liftComponent (b : Basis (Fin n) K L) (d q : ℕ) :
    (MvPolynomial (Fin n) K ⊗[K] (⋀[K]^q L)) →ₗ[K] U ⊗[K] (⋀[K]^q L) :=
  TensorProduct.map ((polynomialCoordinates b).symm.toLinearMap.comp
    (MvPolynomial.homogeneousComponent d)) LinearMap.id

theorem liftComponent_mem (b : Basis (Fin n) K L) (d q : ℕ)
    (v : MvPolynomial (Fin n) K ⊗[K] (⋀[K]^q L)) : liftComponent b d q v ∈ level b q d := by
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul p w =>
    apply tmul_mem
    apply (mem_wordFiltration_iff_totalDegree b d _).2
    change (polynomialCoordinates b ((polynomialCoordinates b).symm
      (MvPolynomial.homogeneousComponent d p))).totalDegree ≤ d
    rw [LinearEquiv.apply_symm_apply]
    exact (MvPolynomial.homogeneousComponent_isHomogeneous d p).totalDegree_le
  | add a c ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc

theorem symbol_liftComponent (b : Basis (Fin n) K L) (d q : ℕ)
    (v : MvPolynomial (Fin n) K ⊗[K] (⋀[K]^q L)) :
    symbolTensor b d q (liftComponent b d q v) = coefficientComponent K L n q d v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul p w =>
    simp only [liftComponent,symbolTensor,coefficientComponent,TensorProduct.map_tmul,
      LinearMap.id_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
  | add a c ha hc => simp only [map_add,ha,hc]

/-- The full free boundary raises the coefficient filtration by at most one. -/
theorem freeBoundaryU_mem (b : Basis (Fin n) K L) (d q : ℕ) {z : U ⊗[K] (⋀[K]^(q+1) L)}
    (hz : z ∈ level b (q+1) d) : freeBoundaryU q z ∈ level b q (d+1) := by
  let B := TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := U) (M := U))
    (freeComplexBracket (K := K) (L := L) q)
  have hB : level b (q+1) d ≤ (level b q d).comap (B.restrictScalars K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    change B (u ⊗ₜ[K] w) ∈ level b q d
    rw [show B (u ⊗ₜ[K] w) = u ⊗ₜ[K] freeComplexBracket q w from rfl]
    exact tmul_mem b q d hu _
  exact Submodule.add_mem _ (action_filtered b q d hz) (level_mono b q (Nat.le_succ d) (hB hz))

/-- Coefficient-level induction lifts every positive cycle to a free primitive. -/
theorem boundary_of_cycle_in_level (b : Basis (Fin n) K L) (d q : ℕ)
    (z : U ⊗[K] (⋀[K]^(q+1) L)) (hlevel : z ∈ level b (q+1) d) (hz : freeBoundaryU q z = 0) :
    ∃ y, freeBoundaryU (q+1) y = z := by
  induction d generalizing z with
  | zero =>
    have hs : differential b q (symbolTensor b 0 (q+1) z) = 0 := by
      rw [← symbol_freeBoundaryU b 0 q z hlevel,hz,map_zero]
    have hzero := constant_cycle_zero b _ hs (component_symbol b 0 (q+1) z)
    exact ⟨0, (map_zero _).trans (eq_zero_of_mem_level_zero_of_symbol_zero b _ hlevel hzero).symm⟩
  | succ d ih =>
    have hs : differential b q (symbolTensor b (d+1) (q+1) z) = 0 := by
      rw [← symbol_freeBoundaryU b (d+1) q z hlevel,hz,map_zero]
    obtain ⟨v,hv,hdv⟩ := homogeneous_primitive b d _ hs (component_symbol b (d+1) (q+1) z)
    let y := liftComponent b d (q+2) v
    have hy : y ∈ level b (q+2) d := liftComponent_mem b d _ v
    let r := z - freeBoundaryU (q+1) y
    have hr : r ∈ level b (q+1) (d+1) := Submodule.sub_mem _ hlevel (freeBoundaryU_mem b d _ hy)
    have hrs : symbolTensor b (d+1) (q+1) r = 0 := by
      change symbolTensor b (d+1) (q+1) (z - freeBoundaryU (q+1) y) = 0
      rw [map_sub,symbol_freeBoundaryU b d (q+1) y hy,
        show symbolTensor b d (q+2) y = v from (symbol_liftComponent b d _ v).trans hv,
        hdv,sub_self]
    have hrr : freeBoundaryU q r = 0 := by
      change freeBoundaryU q (z - freeBoundaryU (q+1) y) = 0
      have hy0 : freeBoundaryU q (freeBoundaryU (q+1) y) = 0 :=
        LinearMap.congr_fun (freeBoundaryU_squared (K := K) (L := L) q) y
      rw [map_sub,hz,hy0,sub_zero]
    obtain ⟨w,hw⟩ := ih r (level_lower_of_symbol_zero b d (q+1) hr hrs) hrr
    refine ⟨w+y, ?_⟩
    rw [map_add,hw]
    exact sub_add_cancel _ _

/-- Exactness at each positive degree of the actual free U-linear Chevalley--Eilenberg chain. -/
theorem freeBoundaryU_exact (b : Basis (Fin n) K L) (q : ℕ) :
    Function.Exact (freeBoundaryU (K := K) (L := L) (q+1)) (freeBoundaryU q) := by
  intro z
  constructor
  · intro hz
    obtain ⟨d,hd⟩ := level_exhaustive b (q+1) z
    exact boundary_of_cycle_in_level b d q z hd hz
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun (freeBoundaryU_squared (K := K) (L := L) q) y
end BGG.CEFreeExactness
