import BGG.Jantzen.CoefficientVerma
import BGG.Verma.Weights

/-! The highest-weight line in coefficient-valued Verma induction, including coefficients with zero divisors. -/

noncomputable section

namespace BGG.Jantzen.CoefficientVerma

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) [CommRing A] [Algebra K A] (ξ : H →ₗ[K] A)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U⁻" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "E" => Space H Δ ξ
local notation "b" => monomialBasis H Δ ξ
local notation "J" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "j₀" => Verma.emptyWord H Δ
local notation "g" => generator H Δ ξ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

theorem monomialBasis_empty : b j₀ = g := by
  rw [monomialBasis_apply]
  simp [Verma.emptyWord,negativeWord]

/-- Cartan acts diagonally on the actual coefficient of each PBW word. -/
theorem monomialCoordinate_cartan (w : J) (h : H) (x : E) :
    (b).repr (ι (h:L) • x) w = (ξ h + algebraMap K A (negativeWordWeight H Δ w.val h)) * (b).repr x w := by
  let p : E →ₗ[A] A := (Finsupp.lapply w).comp (b).repr.toLinearMap
  let T : E →ₗ[A] E :=
    { toFun := fun x => ι (h:L) • x
      map_add' := smul_add _
      map_smul' := fun a x => smul_comm (ι (h:L)) a x }
  let c := ξ h + algebraMap K A (negativeWordWeight H Δ w.val h)
  have he : p.comp T = c • p := by
    apply (b).ext
    intro v
    change p (ι (h:L) • b v) = c * p (b v)
    rw [monomialBasis_weight,map_smul]
    change (ξ h + algebraMap K A (negativeWordWeight H Δ v.val h)) * (b).repr (b v) w =
      c * (b).repr (b v) w
    rw [Basis.repr_self]
    by_cases hv : v=w
    · subst v
      rfl
    · simp [Finsupp.single_apply,hv]
  exact LinearMap.congr_fun he x

/-- A vector of the prescribed Cartan eigenvalue lies on the coefficient line spanned by the highest generator. -/
theorem highestWeight_eq_smul_generator (x : E) (hx : ∀ h : H, ι (h:L) • x = ξ h • x) :
    x = ((b).repr x j₀) • g := by
  have hzero (w : J) (hw : w ≠ j₀) : (b).repr x w = 0 := by
    let η := negativeWordWeight H Δ w.val
    have hη : η ≠ 0 := by
      intro hη0
      apply hw
      apply (Verma.monomialWeight_eq_highest_iff H Δ 0 w).mp
      simp [Verma.monomialWeight,show negativeWordWeight H Δ w.val = 0 from hη0]
    obtain ⟨h,hh⟩ : ∃ h : H, η h ≠ 0 := by
      by_contra! h
      apply hη
      exact LinearMap.ext fun a => by simpa only [LinearMap.zero_apply] using h a
    let c := (b).repr x w
    have he := congrArg (fun y : E => (b).repr y w) (hx h)
    rw [monomialCoordinate_cartan,map_smul,Finsupp.smul_apply,smul_eq_mul] at he
    change (ξ h + algebraMap K A (η h))*c = ξ h*c at he
    have hm : (algebraMap K A (η h))*c = 0 := by
      apply add_left_cancel (a := ξ h*c)
      simpa only [add_mul,add_zero] using he
    have hinv := congrArg (fun a : A => algebraMap K A ((η h)⁻¹)*a) hm
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hh,map_one,one_mul,mul_zero] at hinv
    exact hinv
  rw [← monomialBasis_empty H Δ ξ]
  apply (b).repr.injective
  ext w
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self]
  by_cases hw : w=j₀
  · subst w
    simp
  · rw [hzero w hw]
    simp [Finsupp.single_apply,Ne.symm hw]

end BGG.Jantzen.CoefficientVerma
