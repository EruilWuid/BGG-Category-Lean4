import Mathlib.GroupTheory.GroupAction.Quotient

/-! A coset parametrization of an orbit fiber. The stabilizer of x
inside the stabilizer of y is used as the denominator, so no normality
assumption is needed. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight
open MulAction
variable {X I : Type*} (G : Type*) [Group G] [MulAction G X]
  (x y : X)
set_option maxHeartbeats 1300000

abbrev FiberQuot :=
  (stabilizer G y) ⧸ (stabilizer (stabilizer G y) x)

def fiberWeight (w : G) (z : FiberQuot G x y) : X :=
  w • ((orbitEquivQuotientStabilizer (stabilizer G y) x).symm z).val

theorem fiberWeight_mk (w : G) (u : stabilizer G y) :
    fiberWeight G x y w (u : FiberQuot G x y) = (w*u.val) • x := by
  rw [fiberWeight,orbitEquivQuotientStabilizer_symm_apply,mul_smul]
  rfl

theorem fiberWeight_injective (w : G) : Function.Injective (fiberWeight G x y w) := by
  intro a b he
  exact (orbitEquivQuotientStabilizer (stabilizer G y) x).symm.injective
    (Subtype.ext (MulAction.injective w he))

theorem fiberWeight_range (w : G) (a : X) :
    (∃ z, fiberWeight G x y w z = a) ↔ ∃ v : G, v • y = w • y ∧ v • x = a := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨w*u.val,?_,(fiberWeight_mk G x y w u).symm⟩
    rw [mul_smul,mem_stabilizer_iff.mp u.property]
  · rintro ⟨v,hv,rfl⟩
    let u : stabilizer G y := ⟨w⁻¹*v,by rw [mem_stabilizer_iff,mul_smul,hv,inv_smul_smul]⟩
    refine ⟨u,?_⟩
    rw [fiberWeight_mk]
    simp only [u,mul_inv_cancel_left]

theorem fiberWeight_equiv (w : G) (a : I → X) (ha : Function.Injective a)
    (hf : ∀ t, (∃ i, a i = t) ↔ ∃ v : G, v • y = w • y ∧ v • x = t) :
    ∃ e : I ≃ FiberQuot G x y, ∀ i, a i = fiberWeight G x y w (e i) := by
  have he (i : I) : ∃ z, fiberWeight G x y w z = a i :=
    (fiberWeight_range G x y w _).mpr ((hf _).mp ⟨i,rfl⟩)
  choose f h using he
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply ha
      rw [← h i,← h j,hij]
    · intro z
      obtain ⟨i,hi⟩ := (hf _).mpr ((fiberWeight_range G x y w _).mp ⟨z,rfl⟩)
      exact ⟨i,fiberWeight_injective G x y w ((h i).trans hi)⟩
  exact ⟨Equiv.ofBijective f hbij,fun i => (h i).symm⟩

end BGG.Weight
