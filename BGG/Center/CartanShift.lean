import BGG.Center.InvariantSeparation
import BGG.Verma.Dominant

/-! Translation on the Cartan enveloping algebra and the shifted dominant test set. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ Γ : (rootSystem H).Base)

local notation "Wt" => H →ₗ[K] K

local notation "UH" => UniversalEnvelopingAlgebra K H

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Cartan evaluation itself is independent of the auxiliary base. -/
theorem cartanEvaluation_change_base (μ : Wt) :
    cartanEvaluation H Δ μ = cartanEvaluation H Γ μ := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext h
  change cartanEvaluation H Δ μ (UniversalEnvelopingAlgebra.ι K h) =
    cartanEvaluation H Γ μ (UniversalEnvelopingAlgebra.ι K h)
  rw [cartanEvaluation_iota,cartanEvaluation_iota]

/-- Translation by a weight on the polynomial algebra of the Cartan. -/
def cartanShift (Γ₀ : (rootSystem H).Base) (η : Wt) : UH →ₐ[K] UH := by
  let f : H →ₗ[K] UH :=
    (UniversalEnvelopingAlgebra.ι K).toLinearMap + (Algebra.linearMap K UH).comp η
  let g : H →ₗ⁅K⁆ UH := {
    toLinearMap := f
    map_lie' := by
      intro x y
      let := (generatorBasis H Γ₀).isLieAbelian_cartan
      change f ⁅x,y⁆ = ⁅f x,f y⁆
      rw [trivial_lie_zero H H,map_zero,Ring.lie_def,cartanEnveloping_mul_comm H Γ₀,sub_self] }
  exact UniversalEnvelopingAlgebra.lift K g

theorem cartanShift_iota (η : Wt) (h : H) :
    cartanShift H Δ η (UniversalEnvelopingAlgebra.ι K h) =
      UniversalEnvelopingAlgebra.ι K h + algebraMap K UH (η h) := by
  unfold cartanShift
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Evaluation after translation is evaluation at the translated weight. -/
theorem eval_cartanShift (μ η : Wt) (a : UH) :
    cartanEvaluation H Δ μ (cartanShift H Δ η a) = cartanEvaluation H Δ (μ + η) a := by
  have he : (cartanEvaluation H Δ μ).comp (cartanShift H Δ η) = cartanEvaluation H Δ (μ + η) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext h
    change cartanEvaluation H Δ μ (cartanShift H Δ η (UniversalEnvelopingAlgebra.ι K h)) =
      cartanEvaluation H Δ (μ + η) (UniversalEnvelopingAlgebra.ι K h)
    rw [cartanShift_iota,map_add,cartanEvaluation_iota,cartanEvaluation_iota,
      AlgHom.commutes,Algebra.algebraMap_self_apply,LinearMap.add_apply]
  exact DFunLike.congr_fun he a

/-- A Cartan polynomial is determined by its values at all dominant integral
weights shifted by rho. -/
theorem cartan_ext_shifted_dominant {a b : UH}
    (he : ∀ lam : Wt, DominantIntegral H Δ lam →
      cartanEvaluation H Δ (lam + rho H Δ) a = cartanEvaluation H Δ (lam + rho H Δ) b) :
    a = b := by
  apply (cartanPolynomialEquiv H Δ).injective
  change cartanPolynomial H Δ a = cartanPolynomial H Δ b
  let g (n : ℕ) : K := (n : K) + 1
  have hg : Function.Injective g := fun _ _ h => Nat.cast_injective (R := K) (add_right_cancel h)
  apply MvPolynomial.funext_set (fun _ => Set.range g)
    (fun _ => Set.infinite_range_of_injective hg)
  intro x hx
  let μ : Wt := (cartanBasis H Δ).constr K x
  have hμ (i : Δ.support) : μ ((generatorBasis H Δ).h' i) = x i := by
    rw [← cartanBasis_apply]
    exact Basis.constr_basis _ _ _ _
  have hd : DominantIntegral H Δ (μ - rho H Δ) := by
    intro i
    obtain ⟨n,hn⟩ := hx i (Set.mem_univ i)
    refine ⟨n,?_⟩
    rw [LinearMap.sub_apply,hμ,rho_coroot,← hn]
    exact add_sub_cancel_right _ _
  have h := he _ hd
  rw [sub_add_cancel,← eval_cartanPolynomial,← eval_cartanPolynomial] at h
  simp only [hμ] at h
  exact h

/-- Opposite translations are inverse algebra maps. -/
theorem cartanShift_cancel (η : Wt) (a : UH) :
    cartanShift H Δ (-η) (cartanShift H Δ η a) = a := by
  apply cartan_ext_shifted_dominant H Δ
  intro lam _
  rw [eval_cartanShift,eval_cartanShift,← sub_eq_add_neg,sub_add_cancel]

/-- Translation with its inverse given by the opposite weight. -/
def cartanShiftEquiv (η : Wt) : UH ≃ₐ[K] UH :=
  AlgEquiv.ofAlgHom (cartanShift H Δ η) (cartanShift H Δ (-η))
    (by
      apply AlgHom.ext
      intro a
      exact (show cartanShift H Δ η (cartanShift H Δ (-η) a) = a from
        by simpa only [neg_neg] using cartanShift_cancel H Δ (-η) a))
    (by apply AlgHom.ext; intro a; exact cartanShift_cancel H Δ η a)

end BGG.Center
