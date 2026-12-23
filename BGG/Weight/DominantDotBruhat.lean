import BGG.Weight.DotBruhat
import BGG.Verma.Dominant

/-! Dominant dot-orbit Bruhat direction via the negative shifted-weight involution. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Negate the rho-shifted weight, then shift back: T(mu) = -mu - 2 rho. -/
def oppositeDotWeight (μ : H →ₗ[K] K) : H →ₗ[K] K :=
  -(μ + Center.rho H Δ) - Center.rho H Δ

@[simp] theorem oppositeDotWeight_shift (μ : H →ₗ[K] K) :
    oppositeDotWeight H Δ μ + Center.rho H Δ = -(μ + Center.rho H Δ) := by
  simp only [oppositeDotWeight, sub_add_cancel]

@[simp] theorem oppositeDotWeight_involution (μ : H →ₗ[K] K) :
    oppositeDotWeight H Δ (oppositeDotWeight H Δ μ) = μ := by
  simp [oppositeDotWeight]

/-- The negative shifted-weight involution commutes with the actual dot action. -/
theorem oppositeDotWeight_dotAction (w : (rootSystem H).Aut) (μ : H →ₗ[K] K) :
    oppositeDotWeight H Δ (Center.dotAction H Δ w μ) =
      Center.dotAction H Δ w (oppositeDotWeight H Δ μ) := by
  simp [oppositeDotWeight, Center.dotAction]

/-- Every directed integral reflection step reverses under T, using the same root
and the same positive integer. -/
theorem oppositeDotWeight_strongLinkageStep {μ lam : H →ₗ[K] K}
    (h : Verma.StrongLinkageStep H Δ μ lam) :
    Verma.StrongLinkageStep H Δ (oppositeDotWeight H Δ lam) (oppositeDotWeight H Δ μ) := by
  obtain ⟨a, ha, n, hn, hval, hμ⟩ := h
  refine ⟨a, ha, n, hn, ?_, ?_⟩
  · have hroot : (rootSystem H).root a ((rootSystem H).coroot a) = (2 : K) :=
      (rootSystem H).root_coroot_two a
    rw [oppositeDotWeight_shift]
    simp only [LinearMap.neg_apply, hμ, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hroot]
    simp only [LinearMap.add_apply] at hval
    linear_combination -hval
  · rw [hμ]
    simp only [oppositeDotWeight]
    module

/-- Reversing each actual step reverses an entire directed strong-linkage chain. -/
theorem oppositeDotWeight_strongLinkage {μ lam : H →ₗ[K] K}
    (h : Verma.StrongLinkage H Δ μ lam) :
    Verma.StrongLinkage H Δ (oppositeDotWeight H Δ lam) (oppositeDotWeight H Δ μ) := by
  induction h with
  | refl => exact Verma.strongLinkage_refl H Δ _
  | tail h hs ih =>
    exact (Relation.ReflTransGen.single (oppositeDotWeight_strongLinkageStep H Δ hs)).trans ih

/-- Directed linkage reverses equivalently, since T is an involution. -/
theorem strongLinkage_iff_oppositeDotWeight (μ lam : H →ₗ[K] K) :
    Verma.StrongLinkage H Δ μ lam ↔
      Verma.StrongLinkage H Δ (oppositeDotWeight H Δ lam) (oppositeDotWeight H Δ μ) := by
  constructor
  · exact oppositeDotWeight_strongLinkage H Δ
  · intro h
    simpa only [oppositeDotWeight_involution] using oppositeDotWeight_strongLinkage H Δ h

/-- Ordinary dominant integrality becomes strict shifted antidominant integrality.
A simple-coroot value n becomes the shifted value -(n+1). -/
theorem oppositeDotWeight_regularAntidominantIntegral {lam : H →ₗ[K] K}
    (h : DominantIntegral H Δ lam) :
    RegularAntidominantIntegral H Δ (oppositeDotWeight H Δ lam) := by
  intro j
  obtain ⟨n, hn⟩ := h j
  refine ⟨n + 1, by omega, ?_⟩
  have hc : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
    (Subtype.ext (generatorBasis_h H Δ j)).symm
  rw [oppositeDotWeight_shift, LinearMap.neg_apply, hc, LinearMap.add_apply,
    Center.rho_coroot, hn, Nat.cast_add, Nat.cast_one]

/-- On the actual dot orbit of an ordinary dominant integral weight, directed
strong linkage is the reverse of actual Weyl Bruhat order. -/
theorem dominant_strongLinkage_iff_weylBruhatLE {lam : H →ₗ[K] K}
    (h : DominantIntegral H Δ lam) (u v : (rootSystem H).weylGroup) :
    Verma.StrongLinkage H Δ (Center.dotAction H Δ u.val lam)
      (Center.dotAction H Δ v.val lam) ↔ WeylBruhatLE H Δ v u := by
  rw [strongLinkage_iff_oppositeDotWeight H Δ,
    oppositeDotWeight_dotAction, oppositeDotWeight_dotAction]
  exact (weylBruhatLE_iff_strongLinkage H Δ
    (oppositeDotWeight_regularAntidominantIntegral H Δ h) v u).symm

/-- The dominant integral dot orbit is freely parametrized by the actual Weyl group. -/
theorem dominant_weylDot_injective {lam : H →ₗ[K] K} (h : DominantIntegral H Δ lam) :
    Function.Injective (fun w : (rootSystem H).weylGroup => Center.dotAction H Δ w.val lam) := by
  intro u v huv
  apply weylDot_injective H Δ (oppositeDotWeight_regularAntidominantIntegral H Δ h)
  have he := congrArg (oppositeDotWeight H Δ) huv
  simpa only [oppositeDotWeight_dotAction] using he
end BGG.Weight
