import BGG.Lie.ChevalleyTranspose

/-! The negative of the Chevalley transpose exchanges the nilradicals as Lie algebras. -/

noncomputable section

namespace BGG.LieAntiInvolution

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The negative of a Lie anti-involution is an involutive Lie automorphism. -/
def negLieEquiv (t : LieAntiInvolution K L) : L ≃ₗ⁅K⁆ L where
  toLinearMap := -t.toLinearMap
  map_lie' {x y} := by
    change -t.toLinearMap ⁅x,y⁆ = ⁅-t.toLinearMap x,-t.toLinearMap y⁆
    rw [t.map_lie, neg_lie, lie_neg, neg_neg, lie_skew]
  invFun x := -t.toLinearMap x
  left_inv x := by
    change -t.toLinearMap (-t.toLinearMap x) = x
    rw [map_neg, neg_neg, t.involutive]
  right_inv x := by
    change -t.toLinearMap (-t.toLinearMap x) = x
    rw [map_neg, neg_neg, t.involutive]

@[simp] theorem negLieEquiv_apply (t : LieAntiInvolution K L) (x : L) :
    t.negLieEquiv x = -t.toLinearMap x := rfl

end BGG.LieAntiInvolution

namespace BGG.Chevalley

open LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (Δ : (rootSystem H).Base)

local notation "θ" => LieAntiInvolution.negLieEquiv (rootAntiInvolution H Δ)

/-- Restrict the sign-corrected transpose from the positive to the negative nilradical. -/
def nilradicalEquiv : nPos H Δ ≃ₗ⁅K⁆ nNeg H Δ where
  toFun x := ⟨θ x.val, (nNeg H Δ).neg_mem (rootAntiInvolution_mem_nNeg H Δ x.property)⟩
  invFun x := ⟨θ x.val, (nPos H Δ).neg_mem (rootAntiInvolution_mem_nPos H Δ x.property)⟩
  map_add' x y := Subtype.ext ((θ).map_add x.val y.val)
  map_smul' r x := Subtype.ext ((θ).map_smul r x.val)
  map_lie' {x y} := Subtype.ext ((θ).map_lie x.val y.val)
  left_inv x := Subtype.ext ((θ).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((θ).apply_symm_apply x.val)

@[simp] theorem nilradicalEquiv_apply (x : nPos H Δ) :
    (nilradicalEquiv H Δ x).val = -(rootAntiInvolution H Δ).toLinearMap x.val := rfl

@[simp] theorem nilradicalEquiv_symm_apply (x : nNeg H Δ) :
    ((nilradicalEquiv H Δ).symm x).val = -(rootAntiInvolution H Δ).toLinearMap x.val := rfl

/-- The same automorphism negates the Cartan subalgebra. -/
theorem negTranspose_cartan (h : H) : θ (h : L) = -(h : L) := by
  rw [LieAntiInvolution.negLieEquiv_apply, rootAntiInvolution_cartan]

end BGG.Chevalley
