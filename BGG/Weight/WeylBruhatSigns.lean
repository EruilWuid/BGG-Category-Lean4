import BGG.Weight.WeylBruhatGauge
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A sign assignment from any nonvanishing anticommuting edge system.
Compare the system with its pointwise cube and take square roots at vertices. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.WeylBruhatGauge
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

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "t" => RootWords.longest (rootSystem H) Δ

theorem cube_anticommutes (a : W → W → K) (ha : Anticommutes H Δ a) :
    Anticommutes H Δ (fun x y => a x y ^ 3) := by
  intro x y z u hxy hxz hyu hzu hne
  have he := eq_neg_of_add_eq_zero_left (ha x y z u hxy hxz hyu hzu hne)
  rw [← mul_pow,← mul_pow,he]
  ring

theorem rescale_anticommutes (a : W → W → K) (ha : Anticommutes H Δ a)
    (g : W → K) (hg : ∀ x, g x ≠ 0) :
    Anticommutes H Δ (fun x y => a x y * g y / g x) := by
  intro x y z u hxy hxz hyu hzu hne
  have he := ha x y z u hxy hxz hyu hzu hne
  have hs (v : W) :
      a x v * g v / g x * (a v u * g u / g v) = a x v * a v u * (g u / g x) := by
    field_simp [hg v,hg x]
  rw [hs,hs,← add_mul,he,zero_mul]

theorem exists_sign_rescaling [IsAlgClosed K] (a : W → W → K)
    (hn : ∀ x y, Cover H Δ x y → a x y ≠ 0) (ha : Anticommutes H Δ a) :
    ∃ g : W → K, g t = 1 ∧ (∀ x, g x ≠ 0) ∧
      (∀ x y, Cover H Δ x y → a x y * g y / g x = 1 ∨ a x y * g y / g x = -1) ∧
      Anticommutes H Δ (fun x y => a x y * g y / g x) := by
  obtain ⟨b,⟨ht,hb,he⟩,_⟩ := existsUnique_gauge H Δ a (fun x y => a x y ^ 3)
    hn (fun x y h => pow_ne_zero _ (hn x y h)) ha (cube_anticommutes H Δ a ha)
  choose f hf using fun x => IsAlgClosed.exists_pow_nat_eq (b x) (n := 2) (by decide)
  have hnz (x : W) : f x ≠ 0 := by
    intro hz
    exact hb x (by rw [← hf,hz]; norm_num)
  let g := fun x => f x / f t
  have hg (x : W) : g x ≠ 0 := div_ne_zero (hnz x) (hnz _)
  have hsq (x : W) : g x ^ 2 = b x := by
    rw [show g x = f x / f t from rfl,div_pow,hf,hf,ht,div_one]
  refine ⟨g,div_self (hnz _),hg,?_,rescale_anticommutes H Δ a ha g hg⟩
  intro x y h
  have hstep : b x = a x y ^ 2 * b y := by
    apply mul_right_cancel₀ (hn x y h)
    rw [he x y h]
    ring
  apply sq_eq_one_iff.mp
  rw [div_pow,mul_pow,hsq,hsq,← hstep,div_self (hb x)]

end BGG.Weight.WeylBruhatGauge
