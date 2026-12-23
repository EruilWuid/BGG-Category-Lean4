import BGG.Verma.ShapovalovElementIdeal
import BGG.Center.VermaCharacter

/-! The Cartan adjoint action in the PBW remainder modulo U(g)n.
Each ordered negative word has its own weight, and the upper Borel
commutator disappears on passing to Cartan coefficients. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.CartanCentralizer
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

open BGG.PBW BGG.Verma
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "N" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "B" => envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "I" => envelopingMap (LieSubalgebra.incl H)
local notation "b" => orderedMonomialBasis (negativeRootBasis H Δ)
local notation "π" => harishChandraProjection H Δ
local notation "c" => vermaCoefficientPolynomial H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K


open scoped Classical
theorem on_monomial (w v : W) (y : UB) :
    c w (N (b v) * B y) = if v = w then borelCharacterPolynomial H Δ y else 0 := by
  rw [vermaCoefficientPolynomial_factor]
  simp only [negativeCoefficient,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  split_ifs <;> simp_all

theorem monomial_cartan (w v : W) (h : H) (y : UB) :
    c w ⁅ι (h:L),N (b v) * B y⁆ =
      negativeWordWeight H Δ w.val h • c w (N (b v) * B y) := by
  let t := envelopingMap (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)) (ι h)
  have he : B t = ι (h:L) := by
    dsimp only [t]
    rw [envelopingMap_iota,envelopingMap_iota]
    rfl
  have hw : ⁅ι (h:L),N (b v)⁆ = negativeWordWeight H Δ v.val h • N (b v) := by
    rw [orderedMonomialBasis_apply]
    exact lie_negativeWord H Δ h v.val
  have hsplit : ⁅ι (h:L),N (b v)*B y⁆ =
      ⁅ι (h:L),N (b v)⁆ * B y + N (b v) * B (t*y-y*t) := by
    simp only [Ring.lie_def,map_sub,map_mul,he,sub_mul,mul_sub,mul_assoc]
    abel
  have hz : borelCharacterPolynomial H Δ (t*y-y*t) = 0 := by
    rw [map_sub,map_mul,map_mul,mul_comm,sub_self]
  rw [hsplit,hw,smul_mul_assoc,map_add,map_smul,on_monomial,on_monomial,hz]
  split_ifs with hv
  · subst v;rw [add_zero]
  · simp

theorem coefficient_ad (w : W) (h : H) (x : U) :
    c w ⁅ι (h:L),x⁆ = negativeWordWeight H Δ w.val h • c w x := by
  obtain ⟨u,rfl⟩ := (Enveloping.negativeBorelPBWEquiv H Δ).surjective x
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add,lie_add,map_add,h₁,h₂,map_add,smul_add]
  | tmul x y =>
    rw [Enveloping.negativeBorelPBWEquiv_tmul]
    have hx : x ∈ Submodule.span K (Set.range (b)) := by rw [(b).span_eq];trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,rfl⟩ := hx
      exact monomial_cartan H Δ w v h y
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add,add_mul,lie_add,map_add,h₁,h₂,map_add,smul_add]
    | smul r _ _ hr =>
      rw [map_smul,smul_mul_assoc,lie_smul,map_smul,hr,map_smul,smul_comm]

theorem coefficient_vanishes {z : U} (hz : ∀ h : H, ⁅ι (h:L),z⁆ = 0) (w : W)
    (hw : w ≠ emptyWord H Δ) : c w z = 0 := by
  by_contra hn
  have he : negativeWordWeight H Δ w.val = 0 := by
    ext h
    have h0 := coefficient_ad H Δ w h z
    rw [hz h,map_zero] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right hn
  apply hw
  apply (monomialWeight_eq_highest_iff H Δ 0 w).mp
  rw [monomialWeight,he,add_zero]

end BGG.Center.CartanCentralizer
