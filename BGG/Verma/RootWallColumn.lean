import BGG.Verma.RootWallPivot

/-! Polynomial columns of right multiplication by the normalized singular family.
Their top filtered entries are exactly the coordinate columns at the sorted pivots. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open BGG.PBW LieAlgebra
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local instance] lieRingModule lieModule
local notation "N" => finrank K (nNeg H Δ)
local notation "I" => Fin (N)
local notation "W" => OrderedWord (N)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "b" => negativeRootBasis H Δ
local notation "B" => orderedMonomialBasis (b)
local notation "F" => wordFiltration (b)
local notation "Y" => Center.negativeSimple H Δ
local notation "j₋" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "jᵦ" => envelopingMap (LieSubalgebra.incl (bNeg H Δ))

variable (ν α : H →ₗ[K] K)

def wallColumn (p : RaisingWords H Δ (-α) → P)
    (u : WeightWords H Δ (ν+α)) (i : WeightWords H Δ ν) : P :=
  familyCoordinatePolynomial H Δ (-α) p
    ((negativeCoefficient H Δ i.val).comp (LinearMap.mulLeft K (B u.val)))

theorem wallColumn_eval (p : RaisingWords H Δ (-α) → P)
    (u : WeightWords H Δ (ν+α)) (i : WeightWords H Δ ν) (μ : Wt) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ μ) (wallColumn H Δ ν α p u i) =
      negativeCoefficient H Δ i.val (B u.val * negativeFamily H Δ (-α) p μ) := by
  rw [wallColumn,familyCoordinatePolynomial_eval]
  rfl

theorem wallColumn_top (w : List (I)) (hw : negativeWordWeight H Δ w = -α)
    (hl : 0 < w.length) (p : RaisingWords H Δ (-α) → P)
    (hp : ∀ μ : Wt, negativeFamily H Δ (-α) p μ - word (b) w ∈ F (w.length-1))
    (u : WeightWords H Δ (ν+α)) (i : WeightWords H Δ ν)
    (hi : (wallPivot H Δ ν α w hw u).val.val.length ≤ i.val.val.length) :
    wallColumn H Δ ν α p u i = if i=wallPivot H Δ ν α w hw u then 1 else 0 := by
  apply MvPolynomial.funext
  intro x
  let μ := weightOfCoordinates H Δ x
  have he : Center.weightCoordinates H Δ μ = x := weightCoordinates_weightOfCoordinates H Δ x
  have hlen := wallPivot_length H Δ ν α w hw u
  have ht := negativeCoefficient_filtration_zero H Δ _ (wallPivot_mod_lower H Δ ν α w hw u _
    (hp μ) hl) i.val (by omega)
  rw [map_sub,sub_eq_zero] at ht
  rw [← he,← MvPolynomial.aeval_eq_eval,wallColumn_eval,ht]
  rw [negativeCoefficient,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases hij : i = wallPivot H Δ ν α w hw u
  · subst i; simp
  · have hne : (wallPivot H Δ ν α w hw u).val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    rw [ite_eq_right hne,ite_eq_right hij,map_zero]

end BGG.Verma
