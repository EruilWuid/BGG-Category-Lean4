import BGG.Verma.ShapovalovElementIdeal

/-! Faithfulness of lower-Borel specialization and its actual root-wall principal ideal. -/
noncomputable section
namespace BGG.Verma
open Module TensorProduct LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "G" => generatorBasis H Δ

/-- The genuine lower Borel decomposes linearly as negative nilpotent plus Cartan. -/
def negativeCartanLowerBorelEquiv : (nNeg H Δ × H) ≃ₗ[K] bNeg H Δ :=
  (LinearEquiv.prodComm K (nNeg H Δ) H).trans (BGG.Lie.Triangular.borelEquiv (G).symm)

/-- The decomposition is actual addition of the two inclusions. -/
theorem negativeCartanLowerBorelEquiv_apply (x : nNeg H Δ) (h : H) :
    negativeCartanLowerBorelEquiv H Δ (x,h) = negativeToLowerBorel H Δ x + cartanToLowerBorel H Δ h := by
  apply Subtype.ext
  change (h : L)+(x : L) = (x : L)+(h : L)
  exact add_comm _ _

/-- Actual negative-times-Cartan PBW factorization of the lower Borel. -/
def negativeCartanLowerBorelPBWEquiv : UN ⊗[K] UH ≃ₗ[K] UB :=
  directSumPBWEquiv (negativeRootBasis H Δ) (Module.finBasis K H) (negativeCartanLowerBorelEquiv H Δ)

/-- The factorization sends a simple tensor to its true noncommutative product. -/
theorem negativeCartanLowerBorelPBWEquiv_tmul (x : UN) (h : UH) :
    negativeCartanLowerBorelPBWEquiv H Δ (x ⊗ₜ[K] h) =
      envelopingMap (negativeToLowerBorel H Δ) x * envelopingMap (cartanToLowerBorel H Δ) h :=
  directSumPBWEquiv_tmul _ _ _ _ _ (negativeCartanLowerBorelEquiv_apply H Δ) x h

/-- The universal lower-Borel representative fixes every actual lower-Borel element. -/
theorem universalLowerBorelLift_inclusion (theta : UB) :
    universalLowerBorelLift H Δ (envelopingMap (bNeg H Δ).incl theta) = theta := by
  obtain ⟨t,rfl⟩ := (negativeCartanLowerBorelPBWEquiv H Δ).surjective theta
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x h =>
    rw [negativeCartanLowerBorelPBWEquiv_tmul,map_mul,enveloping_negativeToLowerBorel,
      enveloping_cartanToLowerBorel,← Center.envelopingBorel_cartan H Δ h,
      universalLowerBorelLift_factor,Center.borelCartanEnveloping_cartan]
  | add s t hs ht => simp only [map_add,hs,ht]

/-- The true lower-Borel inclusion is injective on enveloping algebras. -/
theorem lowerBorelEnveloping_injective : Function.Injective (envelopingMap (bNeg H Δ).incl) := by
  intro a b he
  have hh := congrArg (universalLowerBorelLift H Δ) he
  simpa only [universalLowerBorelLift_inclusion] using hh

/-- A lower-Borel element vanishing on every highest-weight generator of a fixed root wall
has the actual affine coroot generator as a right factor. -/
theorem lowerBorel_rootWall_factor_of_vanish (theta : UB) (γ : H.root) (r : ℕ)
    (htheta : ∀ lam : H →ₗ[K] K,
      (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      envelopingMap (bNeg H Δ).incl theta • generator H Δ lam = 0) :
    ∃ eta : UB, theta = eta *
      (UniversalEnvelopingAlgebra.ι K (cartanToLowerBorel H Δ ((rootSystem H).coroot γ)) +
        algebraMap K UB (Center.rho H Δ ((rootSystem H).coroot γ)-(r : K))) := by
  let a : U := envelopingMap (bNeg H Δ).incl theta
  have hd (w : OrderedWord (finrank K (nNeg H Δ))) :
      Center.rootWallPolynomial H Δ γ r ∣ vermaCoefficientPolynomial H Δ w a := by
    apply rootWallPolynomial_dvd_of_vanish H Δ _ γ r
    intro lam hw
    have hcoord : Center.weightCoordinates H Δ lam = (fun i => lam ((G).h' i)) := by
      funext i
      exact congrArg lam (Center.cartanBasis_apply H Δ i)
    rw [hcoord,vermaCoefficientPolynomial_specialize,htheta lam hw,map_zero,map_zero]
  obtain ⟨eta,heta⟩ := polynomialFamilyLowerBorel_right_factor H Δ
    (universalVermaCoefficients H Δ a).support (orderedMonomialBasis (negativeRootBasis H Δ))
    (fun w => vermaCoefficientPolynomial H Δ w a) (Center.rootWallPolynomial H Δ γ r)
    (fun w _ => hd w)
  refine ⟨eta,?_⟩
  rw [← lowerBorel_rootWall_generator H Δ γ r,← heta,← universalLowerBorelLift_sum]
  exact (universalLowerBorelLift_inclusion H Δ theta).symm

end BGG.Verma
