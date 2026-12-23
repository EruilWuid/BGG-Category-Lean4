import BGG.Center.CartanShift
import BGG.Center.ChangePositiveSystem
import BGG.Center.Surjective

/-! The twisted Harish--Chandra isomorphism with ordinary Weyl invariants
and its independence of the base (§§1.9--1.10). -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight BGG.RootWords
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ Γ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Wt" => H →ₗ[K] K
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MvPolynomial

/-- Ordinary Weyl invariance of an element of U(h), tested as a polynomial function. -/
def ordinaryCartanInvariants : Subalgebra K UH where
  carrier := {p | ∀ (w : W) (μ : Wt),
    cartanEvaluation H Δ (w • μ) p = cartanEvaluation H Δ μ p}
  algebraMap_mem' r w μ := by rw [AlgHom.commutes,AlgHom.commutes]
  mul_mem' {a b} ha hb w μ := by rw [map_mul,map_mul,ha w μ,hb w μ]
  add_mem' {a b} ha hb w μ := by rw [map_add,map_add,ha w μ,hb w μ]

/-- The target subalgebra also does not depend on a choice of base. -/
theorem ordinaryCartanInvariants_change_base :
    ordinaryCartanInvariants H Δ = ordinaryCartanInvariants H Γ := by
  apply SetLike.ext
  intro a
  change (∀ (w : W) (μ : Wt), cartanEvaluation H Δ (w • μ) a = cartanEvaluation H Δ μ a) ↔
    ∀ (w : W) (μ : Wt), cartanEvaluation H Γ (w • μ) a = cartanEvaluation H Γ μ a
  simp only [cartanEvaluation_change_base H Δ Γ]

/-- Translate the triangular projection by minus rho, in a fixed Cartan algebra. -/
def twistedHarishChandraHom : Z →ₐ[K] UH :=
  (cartanShift H Δ (-(rho H Δ))).comp (harishChandraHom H Δ)

/-- Evaluation of the twisted map at an arbitrary weight. -/
theorem twisted_eval (μ : Wt) (z : Z) :
    cartanEvaluation H Δ μ (twistedHarishChandraHom H Δ z) =
      centralCharacter H Δ (μ - rho H Δ) z := by
  rw [twistedHarishChandraHom,AlgHom.comp_apply,eval_cartanShift,← sub_eq_add_neg]
  rfl

/-- The usual Harish--Chandra central character formula. -/
theorem centralCharacter_twisted_eval (lam : Wt) (z : Z) :
    cartanEvaluation H Δ (lam + rho H Δ) (twistedHarishChandraHom H Δ z) =
      centralCharacter H Δ lam z := by
  rw [twisted_eval,add_sub_cancel_right]

/-- The twisted image is invariant for the ordinary Weyl action. -/
theorem twisted_mem (z : Z) : twistedHarishChandraHom H Δ z ∈ ordinaryCartanInvariants H Δ := by
  intro w μ
  rw [twisted_eval,twisted_eval]
  have he : w • μ - rho H Δ = dotAction H Δ w.val (μ - rho H Δ) := by
    rw [dotAction,sub_add_cancel]
    rfl
  rw [he,centralCharacter_weyl_dotAction]

/-- Every ordinary invariant has a central preimage. -/
theorem twisted_surjective (a : UH) (ha : a ∈ ordinaryCartanInvariants H Δ) :
    ∃ z : Z, twistedHarishChandraHom H Δ z = a := by
  let p := cartanShift H Δ (rho H Δ) a
  have hp : cartanPolynomial H Δ p ∈ dotInvariantPolynomials H Δ := by
    apply mem_dotInvariantPolynomials_of_point_invariant
    intro w μ
    have ev (ν : Wt) :
        aeval (weightCoordinates H Δ ν) (cartanPolynomial H Δ p) =
          cartanEvaluation H Δ (ν + rho H Δ) a := by
      have he : weightCoordinates H Δ ν = fun i => ν ((generatorBasis H Δ).h' i) := by
        funext i
        exact congrArg ν (cartanBasis_apply H Δ i)
      rw [he,eval_cartanPolynomial]
      exact eval_cartanShift H Δ ν (rho H Δ) a
    rw [ev,ev,dotAction,sub_add_cancel]
    exact ha w (μ + rho H Δ)
  obtain ⟨z,hz⟩ := harishChandraInvariantHom_surjective H Δ ⟨_,hp⟩
  have hproj : harishChandraHom H Δ z = p :=
    (cartanPolynomialEquiv H Δ).injective (congrArg Subtype.val hz)
  refine ⟨z,?_⟩
  rw [twistedHarishChandraHom,AlgHom.comp_apply,hproj]
  exact cartanShift_cancel H Δ (rho H Δ) a

/-- The twisted Harish--Chandra isomorphism onto the ordinary invariants. -/
def twistedHarishChandraEquiv : Z ≃ₐ[K] ordinaryCartanInvariants H Δ := by
  let f := (twistedHarishChandraHom H Δ).codRestrict (ordinaryCartanInvariants H Δ) (twisted_mem H Δ)
  refine AlgEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y hxy
    apply harishChandraHom_injective H Δ
    apply (cartanShiftEquiv H Δ (-(rho H Δ))).injective
    exact congrArg Subtype.val hxy
  · intro a
    obtain ⟨z,hz⟩ := twisted_surjective H Δ a.val a.property
    exact ⟨z,Subtype.ext hz⟩

/-- Changing the positive system leaves the actual algebra homomorphism to
the fixed Cartan enveloping algebra unchanged. -/
theorem twistedHarishChandraHom_change_base [IsAlgClosed K] :
    twistedHarishChandraHom H Δ = twistedHarishChandraHom H Γ := by
  apply AlgHom.ext
  intro z
  apply cartan_ext_shifted_dominant H Δ
  intro lam hl
  rw [centralCharacter_twisted_eval,cartanEvaluation_change_base H Δ Γ,twisted_eval]
  exact DFunLike.congr_fun (shifted_character_change_base H Δ Γ lam hl) z

/-- Central characters for arbitrary weights transform by the difference of
the two rho shifts. -/
theorem centralCharacter_change_base_all [IsAlgClosed K] (lam : Wt) :
    centralCharacter H Δ lam = centralCharacter H Γ (lam + rho H Δ - rho H Γ) := by
  apply AlgHom.ext
  intro z
  rw [← centralCharacter_twisted_eval H Δ,twistedHarishChandraHom_change_base H Δ Γ,
    cartanEvaluation_change_base H Δ Γ,twisted_eval]

end BGG.Center
