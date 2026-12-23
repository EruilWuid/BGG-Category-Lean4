import BGG.Weight.WeylGraphMatrix

/-! The characteristic isomorphism for the actual polynomial Weyl graph algebra. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight WeylDimensionAlternant
open scoped TensorProduct Matrix Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "G" => weylGraphAlgebra H Δ
local notation "Φ" => rootSystem H
local notation "F" => weylAlgebraAction H Δ
local notation "Mₒ" => graphMatrix H Δ
local notation "len" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "N" => weylLength H Δ w₀
local notation "e" => Fintype.card W/2
local notation "δ" => discriminant H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 270000

/-- Weyl polynomial substitution cannot increase total degree. -/
theorem weylAlgebraAction_totalDegree_le (w : W) (p : A) : (F w p).totalDegree ≤ p.totalDegree := by
  obtain ⟨a,rfl⟩ := weylWord_surjective H Δ w
  induction a with
  | nil => rw [weylWord_nil,weylAlgebraAction_one]
  | cons i a ih =>
    rw [weylWord_cons,weylAlgebraAction_mul]
    exact (reflect_totalDegree_le H Δ i _).trans ih

/-- Lengths paired by the longest element sum to its length. -/
theorem sum_weylLength : ∑ w : W, len w = e*N := by
  classical
  by_cases hN : N = 0
  · have h (w : W) : len w = 0 := Nat.eq_zero_of_le_zero (hN ▸ weylLength_le_longest H Δ w)
    simp [h,hN]
  have he : ∑ w : W, len w = ∑ w : W, (N-len w) := by
    calc
      _ = ∑ w : W, len (w*w₀) := (Fintype.sum_equiv (Equiv.mulRight w₀) _ _ (fun _ => rfl)).symm
      _ = _ := Finset.sum_congr rfl (fun w _ => weylLength_mul_longest H Δ w)
  have htwice : (∑ w : W, len w)+(∑ w : W, len w) = Fintype.card W*N := by
    conv_lhs => arg 2; rw [he]
    rw [← Finset.sum_add_distrib]
    have h (w : W) : len w+(N-len w)=N := by have := weylLength_le_longest H Δ w; omega
    simp [h,nsmul_eq_mul]
  letI : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let f : W → W := fun w => w*w₀
  have hf : Function.Involutive f := by
    intro w
    have hw : w₀*w₀ = 1 := by
      calc w₀*w₀ = w₀⁻¹*w₀ := congrArg (· * w₀) (RootWords.longest_inv (Φ) Δ).symm
           _ = _ := inv_mul_cancel _
    change (w*w₀)*w₀ = w
    rw [mul_assoc,hw,mul_one]
  have hn (w : W) : f w ≠ w := by
    intro hw
    have h : w₀ = 1 := mul_left_cancel (hw.trans (mul_one w).symm)
    apply hN
    rw [h,weylLength_one]
  have hcard₀ := ReflectionPairDeterminant.largerEndpoints_card_double f hf hn
  have hcard : Fintype.card W = 2*e := by omega
  rw [hcard,Nat.mul_assoc] at htwice
  omega

/-- The characteristic determinant has at most the degree imposed by all root edges. -/
theorem graphMatrix_det_totalDegree_le : (Mₒ).det.totalDegree ≤ e*N := by
  rw [Matrix.det_apply,← sum_weylLength H Δ]
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro v _
  exact (weylAlgebraAction_totalDegree_le H Δ (σ v) _).trans (schubertPolynomial_degree H Δ v)

/-- The edge divisor uses the entire available determinant degree. -/
theorem discriminant_pow_totalDegree : (δ^e).totalDegree = e*N := by
  let P := RootWords.positiveRoots (Φ) Δ
  have hd : (δ).IsHomogeneous P.card := by
    have h := MvPolynomial.IsHomogeneous.prod P (rootLine H Δ) (fun _ => 1)
      (fun i _ => basisLinearPolynomial_homogeneous (cartanBasis H Δ) ((Φ).coroot i))
    simpa [P,discriminant] using h
  have he := (hd.pow e).totalDegree (pow_ne_zero _ (discriminant_ne_zero H Δ))
  have hN : P.card = N := by rw [weylLength_eq_rootWords_length,RootWords.length_longest_eq_card]
  rw [hN,mul_comm] at he
  exact he

/-- The nonzero characteristic determinant is the edge divisor times a unit. -/
theorem graphMatrix_det_eq_discriminant_pow_unit : ∃ u : Aˣ, (Mₒ).det = δ^e*(u:A) := by
  obtain ⟨q,hq⟩ := discriminant_pow_dvd_det H Δ (Mₒ) (graphMatrix_column_mem H Δ)
  have hq0 : q ≠ 0 := by
    intro hz
    apply graphMatrix_det_ne_zero H Δ
    rw [hq,hz,mul_zero]
  have he := congrArg MvPolynomial.totalDegree hq
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (discriminant_ne_zero H Δ)) hq0,
    discriminant_pow_totalDegree H Δ] at he
  have hn := graphMatrix_det_totalDegree_le H Δ
  let r := q.coeff 0
  have hqr : q = MvPolynomial.C r := (totalDegree_eq_zero_iff_eq_C (p := q)).mp (by omega)
  have hr : r ≠ 0 := by
    intro hz
    exact hq0 (by simpa [hz] using hqr)
  have hu : IsUnit q := by
    rw [hqr]
    exact (isUnit_iff_ne_zero.mpr hr).map (MvPolynomial.C : K →+* A)
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,by rwa [hu]⟩

/-- Cramer's rule over the polynomial ring supplies a preimage for each actual congruence tuple. -/
theorem graphCharacteristic_surjective : Function.Surjective (graphCharacteristic H Δ) := by
  classical
  intro f
  obtain ⟨u,hu⟩ := graphMatrix_det_eq_discriminant_pow_unit H Δ
  have hd : (Mₒ).det ∣ δ^e := ⟨(↑u⁻¹:A),by rw [hu,mul_assoc]; simp⟩
  have he (v : W) : (Mₒ).det ∣ (Mₒ).cramer f.val v := by
    rw [Matrix.cramer_apply]
    apply hd.trans
    apply discriminant_pow_dvd_det H Δ
    intro j
    by_cases hj : j=v
    · subst j
      simpa [Matrix.updateCol_apply] using f.property
    · simpa [Matrix.updateCol_apply,hj,eq_comm] using graphMatrix_column_mem H Δ j
  choose c hc using he
  have hc' : (Mₒ).cramer f.val = (Mₒ).det • c := funext hc
  have h := Matrix.mulVec_cramer (Mₒ) f.val
  rw [hc',Matrix.mulVec_smul] at h
  refine ⟨graphCoordinateTensor H Δ c,Subtype.ext (funext (fun w => ?_))⟩
  rw [graphCharacteristic_coordinateTensor]
  exact mul_left_cancel₀ (graphMatrix_det_ne_zero H Δ) (congrFun h w)

/-- The polynomial tensor over the ordinary invariants is the actual Weyl graph congruence algebra. -/
def graphCharacteristicEquiv : A ⊗[R] A ≃ₐ[A] G :=
  AlgEquiv.ofBijective (graphCharacteristic H Δ)
    ⟨graphCharacteristic_injective H Δ,graphCharacteristic_surjective H Δ⟩

end BGG.Center.WeylReflectionPolynomial
