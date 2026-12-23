import BGG.Center.FilteredColumns
import BGG.Verma.UniformWallWord
import BGG.Verma.RootWallColumnPairing

/-! Humphreys §5.9(2). Construct the unipotent congruence from a single
lower-Borel element and exhibit the divisible columns. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open BGG.PBW LieAlgebra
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
attribute [local instance] lieRingModule lieModule
local notation "N" => finrank K (nNeg H Δ)
local notation "I" => Fin (N)
local notation "W" => OrderedWord (N)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "b" => negativeRootBasis H Δ
local notation "B" => orderedMonomialBasis (b)
local notation "F" => wordFiltration (b)
local notation "Y" => Center.negativeSimple H Δ
local notation "j₋" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "jᵦ" => envelopingMap (LieSubalgebra.incl (bNeg H Δ))

variable [IsAlgClosed K]

theorem uniform_wall_congruence (ν : Wt) (a : H.root) (ha : Δ.IsPos a)
    (r : ℕ) (hr : 0 < r) :
    let α := (r:K) • (rootSystem H).root a
    let M := (shapovalovMatrix H Δ ν).map (Center.cartanPolynomial H Δ)
    let q := Center.rootWallPolynomial H Δ a r
    ∃ (θ : UB) (s : WeightWords H Δ (ν+α) → WeightWords H Δ ν)
      (A : Matrix (WeightWords H Δ ν) (WeightWords H Δ ν) (P)),
      Function.Injective s ∧
      (∀ i j, j.val.val.length ≤ i.val.val.length → A i j = if i=j then 1 else 0) ∧
      (∀ t i (μ : Wt), MvPolynomial.aeval (Center.weightCoordinates H Δ μ) (A i (s t)) =
        negativeCoefficient H Δ i.val (pbwEquiv H Δ μ
          (j₋ (B t.val) • (jᵦ θ • generator H Δ μ)))) ∧
      A.det = 1 ∧ (A.transpose * M * A).det = M.det ∧
      (∀ t i, q ∣ (A.transpose * M * A) i (s t)) ∧
      q ^ negativePartition H Δ (ν+α) ∣ M.det := by
  let α := (r:K) • (rootSystem H).root a
  let M := (shapovalovMatrix H Δ ν).map (Center.cartanPolynomial H Δ)
  let q := Center.rootWallPolynomial H Δ a r
  obtain ⟨w,p,θ,hl,hw,hθ,hp,hf⟩ := uniform_wall_word H Δ a ha r hr
  let s := wallPivot H Δ ν α w hw
  let c := wallColumn H Δ ν α p
  let A := Center.replaceColumns s c
  let d := fun i : WeightWords H Δ ν => i.val.val.length
  have hs : Function.Injective s := wallPivot_injective H Δ ν α w hw
  have hc : ∀ t i, d (s t) ≤ d i → c t i = if i=s t then 1 else 0 :=
    wallColumn_top H Δ ν α w hw hl p hp
  have hα : α ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') ((rootSystem H).ne_zero a)
  have hq (t : WeightWords H Δ (ν+α)) (i : WeightWords H Δ ν) : q ∣ (M.mulVec (c t)) i := by
    apply wallColumn_pairing_dvd H Δ ν α hα a r p _ t i
    intro μ hμ
    obtain ⟨f,hf₀,hg⟩ := hf μ hμ
    exact ⟨f,hf₀,by rw [hg,hθ]⟩
  obtain ⟨hdet,hcong,hcols,hpow⟩ :=
    Center.congruence_by_filtered_columns M q s hs c d hc hq
  refine ⟨θ,s,A,hs,?_,?_,hdet,hcong,hcols,?_⟩
  · intro i j hij
    by_cases hj : j ∈ Set.range s
    · obtain ⟨t,rfl⟩ := hj
      exact (Center.replaceColumns_at s hs c t i).trans (hc t i hij)
    · exact Center.replaceColumns_outside s c j hj i
  · intro t i μ
    rw [show A i (s t) = c t i from Center.replaceColumns_at s hs c t i]
    rw [pbwEquiv_negative_smul,hθ]
    exact wallColumn_eval H Δ ν α p t i μ
  · change q ^ Nat.card (WeightWords H Δ (ν+α)) ∣ M.det
    rw [Nat.card_eq_fintype_card]
    exact hpow

theorem root_wall_power_via_uniform_element (ν : Wt) (a : H.root) (ha : Δ.IsPos a)
    (r : ℕ) (hr : 0 < r) :
    Center.rootWallPolynomial H Δ a r ^ negativePartition H Δ (ν+(r:K) • (rootSystem H).root a) ∣
      Center.cartanPolynomial H Δ (shapovalovDeterminant H Δ ν) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := uniform_wall_congruence H Δ ν a ha r hr
  rw [Center.shapovalovDeterminant_polynomial]
  exact hd

end BGG.Verma
