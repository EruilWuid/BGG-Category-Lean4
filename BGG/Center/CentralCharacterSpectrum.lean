import BGG.Center.ChevalleyDegrees
import BGG.CategoryO.FiniteLengthTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp

/-! Humphreys §1.10(c). An arbitrary algebra character of the center is
realized by a Verma module, whether or not a module realizing it was given. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeylReflectionPolynomial WeylReflectionPolynomial.Chevalley
open scoped Classical
universe u

/-- Extend a character of a subalgebra with a module-finite polynomial extension to evaluation
at an actual point of the polynomial space. -/
theorem evaluation_over_finite {k ι : Type*} [Field k] [IsAlgClosed k] [Finite ι]
    (R : Subalgebra k (MvPolynomial ι k)) [Module.Finite R (MvPolynomial ι k)]
    (f : R →ₐ[k] k) :
    ∃ x : ι → k, ∀ p : R, aeval x p.val = f p := by
  let I := RingHom.ker f
  have hsurj : Function.Surjective f :=
    fun a => ⟨algebraMap k R a, (f.commutes a).trans rfl⟩
  let : I.IsMaximal := RingHom.ker_isMaximal_of_surjective f hsurj
  obtain ⟨J,hJ,hunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial ι k) I (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (show
        Function.Injective (algebraMap R (MvPolynomial ι k)) from Subtype.val_injective)]
      exact bot_le)
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hJ
  refine ⟨x,?_⟩
  intro p
  have hm : p - algebraMap k R (f p) ∈ I := by
    change f (p - algebraMap k R (f p)) = 0
    rw [map_sub, f.commutes]
    exact sub_self _
  rw [← hunder] at hm
  change (p.val - algebraMap k (MvPolynomial ι k) (f p)) ∈ J at hm
  rw [hx,mem_vanishingIdeal_singleton_iff,map_sub,AlgHom.commutes] at hm
  exact sub_eq_zero.mp hm

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "χ₀" => centralCharacter H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
attribute [local instance] finiteWeyl fintypeWeyl

/-- Every central character is evaluation at a shifted weight. -/
theorem centralCharacter_surjective : Function.Surjective (centralCharacter H Δ) := by
  intro χ
  let := Module.Finite.of_basis (homogeneousBasis H Δ)
  let e := centerEquiv H Δ
  let f := χ.comp e.symm.toAlgHom
  obtain ⟨x,hx⟩ := evaluation_over_finite (R) f
  let μ := (cartanBasis H Δ).constr K x
  have hμ : weightCoordinates H Δ μ = x := funext (fun j => Basis.constr_basis _ _ _ _)
  refine ⟨μ - rho H Δ,?_⟩
  apply AlgHom.ext
  intro z
  have hz := hx (e z)
  change aeval x (cartanPolynomial H Δ (twistedHarishChandraHom H Δ z)) = χ (e.symm (e z)) at hz
  rw [← hμ, coordinate_evaluation, AlgEquiv.symm_apply_apply] at hz
  rw [← centralCharacter_twisted_eval H Δ, sub_add_cancel]
  exact hz

/-- Every fiber of the central-character map is exactly one nonempty dot orbit. -/
theorem centralCharacter_fiber_orbit (χ : Z →ₐ[K] K) :
    ∃ μ : Wt, ∀ ν : Wt, χ₀ ν = χ ↔ ∃ w : W, dotAction H Δ w.val μ = ν := by
  obtain ⟨μ,rfl⟩ := centralCharacter_surjective H Δ χ
  exact ⟨μ,fun ν => centralCharacter_eq_iff_weylDotOrbit H Δ ν μ⟩

end BGG.Center
