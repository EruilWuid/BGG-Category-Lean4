import BGG.CategoryO.RelativeWeightModules
import BGG.Lie.BorelFlag
import BGG.Lie.CEFreeSignedComparison

/-! The Cartan subalgebra and bracket coordinates inside the actual upper Borel. -/

noncomputable section

namespace BGG.RelativeBorel

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "b" => generatorBasis H Δ
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The Cartan subalgebra regarded inside the actual upper Borel. -/
def cartan : LieSubalgebra K (bPos H Δ) := H.comap (bPos H Δ).incl

/-- The two realizations of the Cartan are canonically Lie-isomorphic. -/
def cartanEquiv : H ≃ₗ⁅K⁆ cartan H Δ where
  toFun h := ⟨BorelFlag.cartanInclusion H Δ h,h.property⟩
  invFun h := ⟨h.val.val,h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

instance cartanAbelian : IsLieAbelian (cartan H Δ) := by
  letI := (b).isLieAbelian_cartan
  refine ⟨fun h k => ?_⟩
  apply (cartanEquiv H Δ).symm.injective
  change (cartanEquiv H Δ).symm ⁅h,k⁆ = (cartanEquiv H Δ).symm 0
  rw [(cartanEquiv H Δ).symm.map_lie,map_zero]
  exact trivial_lie_zero H H _ _

/-- The actual upper Borel decomposes linearly into its Cartan and positive nilradical. -/
abbrev decomposition : (H × nPos H Δ) ≃ₗ[K] bPos H Δ :=
  Lie.Triangular.borelEquiv (b)

theorem decomposition_apply (h : H) (x : nPos H Δ) :
    decomposition H Δ (h,x) = BorelFlag.cartanInclusion H Δ h + BorelFlag.positiveInclusion H Δ x := rfl

/-- The adjoint Cartan action on the positive nilradical. -/
def nilradicalOperator (h : H) : Module.End K (nPos H Δ) :=
  LieModule.toEnd K H (b).borelUpper h

theorem nilradicalOperator_coe (h : H) (x : nPos H Δ) :
    (nilradicalOperator H Δ h x : L) = ⁅(h : L),(x : L)⁆ := rfl

/-- Bracket with the Cartan remains in the nilradical and is its adjoint Cartan action. -/
theorem cartan_positive_lie (h : H) (x : nPos H Δ) :
    ⁅BorelFlag.cartanInclusion H Δ h,BorelFlag.positiveInclusion H Δ x⁆ =
      BorelFlag.positiveInclusion H Δ (nilradicalOperator H Δ h x) :=
  Subtype.ext (nilradicalOperator_coe H Δ h x).symm

/-- The signed transpose reverses the sign of the Cartan operator on the nilradical. -/
theorem signed_operator (h : H) (x : nPos H Δ) :
    (θ) (nilradicalOperator H Δ h x) =
      -CENegativeCartan.nilradicalOperator H Δ h ((θ) x) := by
  apply Subtype.ext
  change (Chevalley.rootAntiInvolution H Δ).negLieEquiv ⁅(h : L),(x : L)⁆ =
    -⁅(h : L),(Chevalley.rootAntiInvolution H Δ).negLieEquiv (x : L)⁆
  rw [LieEquiv.map_lie,Chevalley.negTranspose_cartan,neg_lie]

end BGG.RelativeBorel