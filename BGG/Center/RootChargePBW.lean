import BGG.Center.RootProjectionBounds

/-! Realizing the Shapovalov pairing by a word whose signed root counts
are the multiplicity differences of the two input monomials. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.RootProduct
open BGG.PBW BGG.Enveloping
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "π" => harishChandraProjection H Δ
local notation "F" => wordFiltration (cartanBasis H Δ)
local notation "I" => Fin (finrank K (nNeg H Δ))
local notation "β" => negativeRootWeight H Δ
local notation "b" => negativeRootBasis H Δ
local notation "τ" => Chevalley.rootAntiInvolution H Δ

theorem weight_injective : Function.Injective (β) := by
  intro i j he
  apply (rootBasisIndexEquiv H Δ).symm.injective
  exact Subtype.ext ((rootSystem H).root.injective he)

theorem no_opposite (i j : I) : -(β i) ≠ β j := by
  intro he
  have hz : ([i,j].map (β)).sum = 0 := by
    rw [List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,
      List.sum_nil,add_zero,← he,add_neg_cancel]
  exact List.cons_ne_nil _ _ ((negativeRootWeight_list_sum_eq_zero_iff H Δ _).mp hz)

def signedCount (i : I) (χ : Wt) : ℤ :=
  (if χ = β i then 1 else 0) - (if -χ = β i then 1 else 0)

theorem signedCount_neg (i : I) (χ : Wt) : signedCount Δ i (-χ) = -signedCount Δ i χ := by
  simp only [signedCount,neg_neg,neg_sub]

theorem signedCount_basis (i j : I) :
    signedCount Δ i (β j) = if j = i then 1 else 0 := by
  rw [signedCount,ite_eq_right (no_opposite Δ j i),sub_zero,(weight_injective Δ).eq_iff]
  by_cases he : j = i <;> simp [he]

def lower (i : I) : Letter H :=
  ⟨b i,β i,negativeRootWeight_ne_zero H Δ i,fun h => lie_negativeRootBasis H Δ h i⟩

theorem product_lower (u : List (I)) : product (u.map (lower Δ)) = negativeWord H Δ u := by
  unfold negativeWord
  induction u with
  | nil => rw [List.map_nil,product_nil,word_nil,map_one]
  | cons i u ih =>
    rw [List.map_cons,product_cons,ih,word_cons,map_mul,envelopingMap_iota]
    rfl

theorem charge_lower (i : I) (u : List (I)) :
    charge (signedCount Δ i) (u.map (lower Δ)) = (u.count i : ℤ) := by
  induction u with
  | nil => simp
  | cons j u ih =>
    rw [List.map_cons,charge_cons,ih]
    change signedCount Δ i (β j) + _ = _
    rw [signedCount_basis]
    by_cases h : j = i
    · subst j; simp [add_comm]
    · simp [h]

variable [IsAlgClosed K]

def upper (i : I) : Letter H where
  val := (τ).toLinearMap (b i)
  wt := -(β i)
  ne := neg_ne_zero.mpr (negativeRootWeight_ne_zero H Δ i)
  eig h := by
    have he := congrArg (τ).toLinearMap (lie_negativeRootBasis H Δ h i)
    rw [(τ).map_lie,Chevalley.rootAntiInvolution_cartan,map_smul] at he
    rw [LinearMap.neg_apply,neg_smul,← he,lie_skew]

theorem product_upper (u : List (I)) : product (u.reverse.map (upper Δ)) =
    MulOpposite.unop ((τ).envelopingHom (negativeWord H Δ u)) := by
  unfold negativeWord
  induction u with
  | nil =>
    rw [List.reverse_nil,List.map_nil,product_nil,word_nil,map_one,map_one,MulOpposite.unop_one]
  | cons i u ih =>
    rw [List.reverse_cons,List.map_append,product_append,ih,List.map_cons,List.map_nil,
      product_cons,product_nil,mul_one,word_cons,map_mul,map_mul,MulOpposite.unop_mul,
      envelopingMap_iota,LieSubalgebra.coe_incl,(τ).envelopingHom_ι,MulOpposite.unop_op]
    rfl

theorem charge_upper (i : I) (u : List (I)) :
    charge (signedCount Δ i) (u.reverse.map (upper Δ)) = -(u.count i : ℤ) := by
  induction u with
  | nil => simp
  | cons j u ih =>
    rw [List.reverse_cons,List.map_append,charge_append,ih,List.map_cons,List.map_nil,
      charge_cons,charge_nil,add_zero]
    change _ + signedCount Δ i (-(β j)) = _
    rw [signedCount_neg,signedCount_basis]
    by_cases h : j = i
    · subst j; simp [add_comm]
    · simp [h]

def pairingWord (u v : List (I)) : List (Letter H) := u.reverse.map (upper Δ) ++ v.map (lower Δ)

theorem pairingWord_length (u v : List (I)) : (pairingWord Δ u v).length = u.length+v.length := by
  simp only [pairingWord,List.length_append,List.length_map,List.length_reverse]

theorem pairingWord_charge (i : I) (u v : List (I)) :
    charge (signedCount Δ i) (pairingWord Δ u v) = -(u.count i : ℤ) + (v.count i : ℤ) := by
  rw [pairingWord,charge_append,charge_upper,charge_lower]

theorem pairingWord_projection (u v : List (I)) :
    π (product (pairingWord Δ u v)) =
      Shapovalov.universalPairing H Δ (negativeWord H Δ u) (negativeWord H Δ v) := by
  rw [pairingWord,product_append,product_upper,product_lower,Shapovalov.universalPairing_apply]

end BGG.Center.RootProduct
