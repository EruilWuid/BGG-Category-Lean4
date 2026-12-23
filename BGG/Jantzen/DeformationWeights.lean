import BGG.Jantzen.Deformation
import BGG.Verma.Character

/-! Actual Cartan eigenspaces of the deformation are finite free over the coefficients. -/
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L A : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))

/-- The actual Cartan action, linear over the commuting coefficient ring. -/
def cartanAction (h : H) : Space H Δ μ t →ₗ[A] Space H Δ μ t where
  toFun x := UniversalEnvelopingAlgebra.ι K (h : L) • x
  map_add' := smul_add _
  map_smul' r x := smul_comm _ r x

/-- The simultaneous eigenspace for the coefficient-valued character mu+t rho+nu. -/
def weightSpace (ν : H →ₗ[K] K) : Submodule A (Space H Δ μ t) where
  carrier := {x | ∀ h : H, cartanAction H Δ μ t h x =
    (weight H Δ μ t h + algebraMap K A (ν h)) • x}
  zero_mem' := by intro h; simp
  add_mem' hx hy := by intro h; rw [map_add, hx h, hy h, smul_add]
  smul_mem' r x hx := by intro h; rw [map_smul, hx h, smul_comm]

/-- PBW coordinates diagonalize the actual Cartan action over A. -/
theorem repr_cartan (h : H) (x : Space H Δ μ t) (w : W) :
    (monomialBasis H Δ μ t).repr (cartanAction H Δ μ t h x) w =
      (weight H Δ μ t h + algebraMap K A (negativeWordWeight H Δ w.val h)) *
        (monomialBasis H Δ μ t).repr x w := by
  classical
  let b := monomialBasis H Δ μ t
  have he : (b.coord w).comp (cartanAction H Δ μ t h) =
      (weight H Δ μ t h + algebraMap K A (negativeWordWeight H Δ w.val h)) • b.coord w := by
    apply b.ext
    intro j
    have hj := monomialBasis_weight H Δ μ t j h
    change cartanAction H Δ μ t h (b j) =
      (weight H Δ μ t h + algebraMap K A (negativeWordWeight H Δ j.val h)) • b j at hj
    by_cases hjw : j = w
    · subst j; simp [hj]
    · simp [hj, Ne.symm hjw]
  exact LinearMap.congr_fun he x

/-- An actual eigenvector has PBW support only in the specified root-weight fiber. -/
theorem weightSpace_eq_span (ν : H →ₗ[K] K) :
    weightSpace H Δ μ t ν =
      Submodule.span A ((monomialBasis H Δ μ t) '' {w : W | negativeWordWeight H Δ w.val = ν}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [(monomialBasis H Δ μ t).mem_span_image]
    intro w hw
    have hn : (monomialBasis H Δ μ t).repr x w ≠ 0 := Finsupp.mem_support_iff.mp hw
    apply LinearMap.ext
    intro h
    have he := repr_cartan H Δ μ t h x w
    rw [hx h, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    have hz : (negativeWordWeight H Δ w.val h - ν h) •
        (monomialBasis H Δ μ t).repr x w = 0 := by
      rw [← algebraMap_smul A, map_sub]
      linear_combination -he
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • monomialBasis H Δ μ t w = _
    rw [monomialBasis_weight, hw]

/-- The finite index set of the root-weight fiber. -/
abbrev WeightWords (ν : H →ₗ[K] K) := {w : W // negativeWordWeight H Δ w.val = ν}

instance weightWordsFinite (ν : H →ₗ[K] K) : Finite (WeightWords H Δ ν) :=
  Verma.negativePartition_finite H Δ ν

/-- Restricting the genuine PBW basis gives a basis of the actual eigenspace. -/
def weightBasis (ν : H →ₗ[K] K) : Basis (WeightWords H Δ ν) A (weightSpace H Δ μ t ν) :=
  (Basis.span ((monomialBasis H Δ μ t).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by
      rw [weightSpace_eq_span]
      congr 1
      ext x
      exact ⟨fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩, fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩⟩))

instance weightSpace_free (ν : H →ₗ[K] K) : Module.Free A (weightSpace H Δ μ t ν) :=
  Module.Free.of_basis (weightBasis H Δ μ t ν)

instance weightSpace_finite (ν : H →ₗ[K] K) : Module.Finite A (weightSpace H Δ μ t ν) :=
  Module.Finite.of_basis (weightBasis H Δ μ t ν)

end BGG.Jantzen.Deformation

