import BGG.Weight.WeylDiscriminant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polynomial reflection congruences for all actual root edges of the Weyl graph. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Φ" => rootSystem H
local notation "ℓ" => cartanPolynomialGenerator H Δ
local notation "π" => weylWord H Δ
local notation "D" => action H Δ
local notation "s" => RootPairing.weylGroup.ofIdx (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The actual Weyl action as an algebra map on the polynomial reflection representation. -/
def weylAlgebraAction (w : W) : A →ₐ[K] A :=
  linearPolynomialMap (cartanBasis H Δ) (ordinaryCartanAction H Δ (toSimple H Δ w))

theorem weylAlgebraAction_apply (w : W) (p : A) : weylAlgebraAction H Δ w p = D w p := rfl

theorem weylAlgebraAction_mul (u v : W) (p : A) :
    weylAlgebraAction H Δ (u*v) p = weylAlgebraAction H Δ u (weylAlgebraAction H Δ v p) := by
  simp only [weylAlgebraAction_apply,map_mul,Module.End.mul_apply]

/-- On linear polynomials, the Weyl action is the genuine contragredient action on the Cartan. -/
theorem action_cartanGenerator (w : W) (h : H) : D w (ℓ h) = ℓ ((w⁻¹).val.coweightEquiv h) := by
  obtain ⟨a,_,rfl⟩ := exists_weylReduced H Δ w
  rw [action_generator_word]
  apply congrArg (ℓ)
  apply Module.eval_apply_injective K
  apply Δ.toWeightBasis.ext
  intro t
  rw [RootPairing.Base.toWeightBasis_apply]
  change (Φ).root t (cartanWord H Δ a h) = (Φ).root t (((π a)⁻¹).val.coweightEquiv h)
  rw [root_cartanWord]
  have he := ((π a)⁻¹).val.toLinearMap_weightEquiv ((Φ).root t) h
  change (((π a)⁻¹ : W) • (Φ).root t) h = (Φ).root t (((π a)⁻¹).val.coweightEquiv h) at he
  rw [RootPairing.weylGroup_apply_root] at he
  exact he

/-- Invariance under simple reflections is equivalent to invariance under the whole Weyl group. -/
theorem mem_ordinaryInvariants_iff_weyl (p : A) : p ∈ ordinaryInvariants H Δ ↔ ∀ w : W, D w p = p := by
  constructor
  · intro hp w
    obtain ⟨a,rfl⟩ := weylWord_surjective H Δ w
    induction a with
    | nil => rw [weylWord_nil,map_one]; rfl
    | cons i a ih =>
      rw [weylWord_cons,map_mul,Module.End.mul_apply,ih]
      exact (mem_ordinaryInvariants H Δ p).mp hp i
  · intro hp
    exact (mem_ordinaryInvariants H Δ p).mpr (fun i => hp (weylSimple H Δ i))

/-- The generator formula for reflection at any positive or negative root. -/
theorem action_rootReflection_generator (a : H.root) (h : H) :
    D (s a) (ℓ h) = ℓ h - (Φ).root a h • rootLine H Δ a := by
  rw [action_cartanGenerator,weylReflection_inv]
  change ℓ ((RootPairing.Equiv.reflection (Φ) a).coweightEquiv h) = _
  rw [RootPairing.Equiv.reflection_coweightEquiv,(Φ).coreflection_apply,map_sub,map_smul]
  rfl

/-- Every genuine root reflection is the identity modulo its coroot line. -/
theorem rootLine_dvd_sub_action (a : H.root) (p : A) : rootLine H Δ a ∣ p - D (s a) p := by
  let I : Ideal A := Ideal.span {rootLine H Δ a}
  let q := Ideal.Quotient.mkₐ K I
  have hz : q (rootLine H Δ a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h : q.comp (weylAlgebraAction H Δ (s a)) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : ℓ (cartanBasis H Δ i) = MvPolynomial.X i := Basis.constr_basis _ _ _ _
    rw [← hi,AlgHom.comp_apply,weylAlgebraAction_apply,action_rootReflection_generator,map_sub,map_smul,hz,
      smul_zero,sub_zero]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p - D (s a) p) = 0
  rw [map_sub,show q (D (s a) p) = q p from AlgHom.congr_fun h p,sub_self]

end BGG.Center.WeylReflectionPolynomial
