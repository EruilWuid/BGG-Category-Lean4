import BGG.Lie.ChevalleyNilradicalEquiv

/-! The Chevalley transpose as an actual anti-equivalence of nilradical enveloping algebras. -/

noncomputable section

namespace BGG.Chevalley

open LieAlgebra.IsKilling BGG.Lie.RootTriangular MulOpposite
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "θ" => nilradicalEquiv H Δ

set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

/-- Negation is a Lie anti-involution on the negative nilradical. -/
private def negSign : LieAntiInvolution K (nNeg H Δ) where
  toLinearMap := -LinearMap.id
  map_lie x y := by
    change -⁅x,y⁆ = ⁅-y,-x⁆
    simp [neg_lie,lie_neg,lie_skew]
  involutive x := neg_neg x

/-- The signed transpose gives an algebra equivalence before reversing multiplication. -/
def signedEnvelopingEquiv : U₊ ≃ₐ[K] U₋ :=
  AlgEquiv.ofAlgHom (PBW.envelopingMap (θ).toLieHom)
    (PBW.envelopingMap (θ).symm.toLieHom)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change PBW.envelopingMap (θ).toLieHom (PBW.envelopingMap (θ).symm.toLieHom
        (UniversalEnvelopingAlgebra.ι K x)) = UniversalEnvelopingAlgebra.ι K x
      rw [PBW.envelopingMap_iota,PBW.envelopingMap_iota]
      exact congrArg (UniversalEnvelopingAlgebra.ι K) ((θ).apply_symm_apply x))
    (by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change PBW.envelopingMap (θ).symm.toLieHom (PBW.envelopingMap (θ).toLieHom
        (UniversalEnvelopingAlgebra.ι K x)) = UniversalEnvelopingAlgebra.ι K x
      rw [PBW.envelopingMap_iota,PBW.envelopingMap_iota]
      exact congrArg (UniversalEnvelopingAlgebra.ι K) ((θ).symm_apply_apply x))

/-- The algebra equivalence to the opposite negative enveloping algebra. -/
def transposeEnveloping : U₊ ≃ₐ[K] U₋ᵐᵒᵖ :=
  (signedEnvelopingEquiv H Δ).trans (negSign H Δ).envelopingEquiv

/-- The underlying linear equivalence uses the ordinary underlying negative algebra. -/
def transposePositive : U₊ ≃ₗ[K] U₋ :=
  (transposeEnveloping H Δ).toLinearEquiv.trans (MulOpposite.opLinearEquiv K).symm

theorem transposePositive_mul (a b : U₊) :
    transposePositive H Δ (a*b) = transposePositive H Δ b * transposePositive H Δ a := by
  change unop (transposeEnveloping H Δ (a*b)) =
    unop (transposeEnveloping H Δ b) * unop (transposeEnveloping H Δ a)
  rw [map_mul,unop_mul]

theorem transposePositive_algebraMap (r : K) :
    transposePositive H Δ (algebraMap K U₊ r) = algebraMap K U₋ r := by
  change unop (transposeEnveloping H Δ (algebraMap K U₊ r)) = _
  rw [AlgEquiv.commutes]
  rfl

/-- On a positive Lie generator this equivalence is exactly the unsigned transpose. -/
theorem transposePositive_iota (x : nPos H Δ) :
    transposePositive H Δ (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K
        ⟨(rootAntiInvolution H Δ).toLinearMap x.val,rootAntiInvolution_mem_nNeg H Δ x.property⟩ := by
  change unop ((negSign H Δ).envelopingEquiv
    (PBW.envelopingMap (θ).toLieHom (UniversalEnvelopingAlgebra.ι K x))) = _
  rw [PBW.envelopingMap_iota,LieAntiInvolution.envelopingEquiv_ι,unop_op]
  apply congrArg (UniversalEnvelopingAlgebra.ι K)
  apply Subtype.ext
  change -(θ x).val = _
  rw [nilradicalEquiv_apply,neg_neg]

/-- The anti-equivalence is compatible with the existing ambient Chevalley transpose. -/
theorem transposePositive_ambient (a : U₊) :
    PBW.envelopingMap (nNeg H Δ).incl (transposePositive H Δ a) =
      unop ((rootAntiInvolution H Δ).envelopingHom (PBW.envelopingMap (nPos H Δ).incl a)) := by
  induction a using BGG.enveloping_induction with
  | hscalar r =>
    rw [transposePositive_algebraMap]
    simp
  | hlie x =>
    rw [transposePositive_iota]
    simp only [PBW.envelopingMap_iota,LieSubalgebra.coe_incl,
      LieAntiInvolution.envelopingHom_ι,unop_op]
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,unop_add,ha,hb]
  | hmul a b ha hb => rw [transposePositive_mul,map_mul,map_mul,map_mul,unop_mul,ha,hb]

end BGG.Chevalley