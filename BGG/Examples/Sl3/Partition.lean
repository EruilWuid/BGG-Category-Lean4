import BGG.Examples.Sl3.JantzenWalls
import BGG.Verma.RootPartitionIndex

/-! Actual A2 PBW partitions, through the genuine negative-root basis and exponent fibers. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local instance] BGG.Verma.lieRingModule BGG.Verma.lieModule

/-- The negative PBW letters corresponding to the three displayed actual positive roots. -/
def negativeLetterIndex : Fin 3 ≃ Fin (Module.finrank ℂ (nNeg cartan standardBase)) :=
  positiveRootEquiv.trans (BGG.Verma.negativeBasisPositiveEquiv cartan standardBase).symm

/-- Actual negative-root exponent vectors are equivalent to their three natural exponents. -/
def rootExponentEquiv :
    (Fin (Module.finrank ℂ (nNeg cartan standardBase)) →₀ ℕ) ≃ (Fin 3 → ℕ) where
  toFun a r := a (negativeLetterIndex r)
  invFun b := Finsupp.equivFunOnFinite.symm (fun i => b (negativeLetterIndex.symm i))
  left_inv a := by ext i; simp
  right_inv b := by ext r; simp

/-- Natural simple-root coordinates for a negative weight. -/
def negativeSimpleWeight (p q : ℕ) : cartan →ₗ[ℂ] ℂ :=
  -((p : ℂ) • rootWeight 0 1 + (q : ℂ) • rootWeight 1 2)

/-- The actual weight of a PBW exponent vector is the sum of its three root contributions. -/
theorem negativeExponentWeight_coordinates
    (a : Fin (Module.finrank ℂ (nNeg cartan standardBase)) →₀ ℕ) :
    BGG.Verma.negativeExponentWeight cartan standardBase a =
      negativeSimpleWeight (rootExponentEquiv a 0 + rootExponentEquiv a 2)
        (rootExponentEquiv a 1 + rootExponentEquiv a 2) := by
  have hw (r : Fin 3) : negativeRootWeight cartan standardBase (negativeLetterIndex r) =
      -(rootSystem cartan).root (positiveRootIndex r).val := by
    rw [BGG.Verma.negativeRootWeight_positive_index]
    congr 2
    simp only [negativeLetterIndex,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  rw [BGG.Verma.negativeExponentWeight,Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (by simp)]
  rw [← negativeLetterIndex.sum_comp (fun i => a i • negativeRootWeight cartan standardBase i)]
  simp_rw [hw]
  simp only [Fin.sum_univ_succ]
  change a (negativeLetterIndex 0) • (-rootWeight 0 1) +
    (a (negativeLetterIndex 1) • (-rootWeight 1 2) +
      (a (negativeLetterIndex 2) • (-rootWeight 0 2) + 0)) = _
  rw [highestRoot_eq]
  simp [negativeSimpleWeight,rootExponentEquiv,Nat.cast_add,add_smul,smul_add,Nat.cast_smul_eq_nsmul]
  abel

/-- The two natural coefficients of an actual negative root-lattice weight are unique. -/
theorem negativeSimpleWeight_eq_iff (p q p' q' : ℕ) :
    negativeSimpleWeight p q = negativeSimpleWeight p' q' ↔ p=p' ∧ q=q' := by
  constructor
  · intro he
    have h1 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (matrixCoroot 0 1)) he
    have h2 := congrArg (fun f : cartan →ₗ[ℂ] ℂ => f (matrixCoroot 1 2)) he
    norm_num [negativeSimpleWeight,rootWeight_matrixCoroot] at h1 h2
    have hp : (p:ℂ) = (p':ℂ) := by linear_combination -(2/3:ℂ)*h1 - (1/3:ℂ)*h2
    have hq : (q:ℂ) = (q':ℂ) := by linear_combination -(1/3:ℂ)*h1 - (2/3:ℂ)*h2
    exact ⟨Nat.cast_injective hp,Nat.cast_injective hq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The real PBW weight condition is exactly the two elementary equations on three exponents. -/
theorem weightExponent_equations
    (a : Fin (Module.finrank ℂ (nNeg cartan standardBase)) →₀ ℕ) (p q : ℕ) :
    BGG.Verma.negativeExponentWeight cartan standardBase a = negativeSimpleWeight p q ↔
      rootExponentEquiv a 0 + rootExponentEquiv a 2 = p ∧
        rootExponentEquiv a 1 + rootExponentEquiv a 2 = q := by
  rw [negativeExponentWeight_coordinates,negativeSimpleWeight_eq_iff]

/-- Actual PBW weight exponents correspond to triples satisfying the two root-coordinate equations. -/
def weightExponentEquivTriples (p q : ℕ) :
    BGG.Verma.WeightExponents cartan standardBase (negativeSimpleWeight p q) ≃
      {a : Fin 3 → ℕ // a 0+a 2=p ∧ a 1+a 2=q} :=
  Equiv.subtypeEquiv rootExponentEquiv (fun a => weightExponent_equations a p q)

/-- Choosing the highest-root exponent parametrizes every triple in the actual fiber. -/
def partitionTripleEquiv (p q : ℕ) :
    {a : Fin 3 → ℕ // a 0+a 2=p ∧ a 1+a 2=q} ≃ Fin (min p q+1) where
  toFun a := ⟨a.val 2,by have := a.property; omega⟩
  invFun r := ⟨![p-r.val,q-r.val,r.val],by
    have hr := r.isLt
    norm_num
    constructor <;> omega⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    have ha := a.property
    fin_cases i <;> norm_num at ha ⊢ <;> omega
  right_inv r := by apply Fin.ext; rfl

/-- The actual A2 PBW partition number is the minimum of the simple-root coefficients plus one. -/
theorem negativePartition_A2 (p q : ℕ) :
    BGG.Verma.negativePartition cartan standardBase (negativeSimpleWeight p q) = min p q+1 := by
  rw [BGG.Verma.negativePartition_eq_card_exponents]
  exact (Fintype.card_congr ((weightExponentEquivTriples p q).trans (partitionTripleEquiv p q))).trans
    (Fintype.card_fin _)

/-- The corresponding actual Verma weight-space dimension. -/
theorem verma_weightCharacter_A2 (μ : cartan →ₗ[ℂ] ℂ) (p q : ℕ) :
    BGG.weightCharacter (M:=BGG.Verma.Space cartan standardBase μ)
      (μ + negativeSimpleWeight p q) = min p q+1 := by
  rw [BGG.Verma.character_formula]
  rw [add_sub_cancel_left,negativePartition_A2]

end BGG.Examples.Sl3

