import BGG.Weight.WeylDividedDifferenceWords
import BGG.Weight.DominantDotBruhat

/-! Weyl orbit evaluations of the actual simple divided differences. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "Φ" => rootSystem H
local notation "ℓ" => cartanPolynomialGenerator H Δ
local notation "s" => weylSimple H Δ
local notation "π" => weylWord H Δ
local notation "D" => dividedDifferenceWord H Δ
local notation "len" => weylLength H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

/-- The orbit of rho written with an inverse label so polynomial pullback acts on the right. -/
def orbitWeight (w : W) : H →ₗ[K] K := w⁻¹ • rho H Δ

/-- The rho orbit is freely parametrized by the actual Weyl group. -/
theorem orbitWeight_injective : Function.Injective (orbitWeight H Δ) := by
  intro a b h
  have hdom : DominantIntegral H Δ (0 : H →ₗ[K] K) := fun _ => ⟨0,by simp⟩
  have hdot : dotAction H Δ (a⁻¹).val 0 = dotAction H Δ (b⁻¹).val 0 := by
    simp only [dotAction,zero_add]
    exact congrArg (fun η : H →ₗ[K] K => η - rho H Δ) h
  exact inv_injective (dominant_weylDot_injective H Δ hdom hdot)

/-- Evaluate a polynomial in the simple-coroot coordinates of one Weyl orbit point. -/
def orbitEvaluation (w : W) : A →ₐ[K] K :=
  MvPolynomial.aeval (weightCoordinates H Δ (orbitWeight H Δ w))

/-- Right multiplication by a simple reflection gives the corresponding reflection of the weight. -/
theorem orbitWeight_mul_simple (w : W) (i : Δ.support) :
    orbitWeight H Δ (w*s i) = (Φ).reflection i (orbitWeight H Δ w) := by
  rw [orbitWeight,mul_inv_rev,weylSimple_inv,mul_smul]
  rfl

/-- Polynomial simple reflections permute rho orbit evaluations by right multiplication. -/
theorem orbitEvaluation_reflect (w : W) (i : Δ.support) (p : A) :
    orbitEvaluation H Δ w (reflect H Δ i p) = orbitEvaluation H Δ (w*s i) p := by
  have h : (orbitEvaluation H Δ w).comp (reflect H Δ i) = orbitEvaluation H Δ (w*s i) := by
    apply MvPolynomial.algHom_ext
    intro j
    let v := cartanBasis H Δ j
    have hv : ℓ v = MvPolynomial.X j := Basis.constr_basis _ _ _ _
    rw [← hv,AlgHom.comp_apply,reflect_generator,map_sub,map_smul]
    have he (w : W) (x : H) : orbitEvaluation H Δ w (ℓ x) = orbitWeight H Δ w x :=
      eval_cartanPolynomialGenerator H Δ _ x
    change orbitEvaluation H Δ w (ℓ v) - (Φ).root i v • orbitEvaluation H Δ w (ℓ ((Φ).coroot i)) = _
    rw [he,he,he,orbitWeight_mul_simple,(Φ).reflection_apply]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,RootPairing.coroot',
      LinearMap.flip_apply,rootSystem_toLinearMap_apply]
    ring
  exact AlgHom.congr_fun h p

/-- Every simple denominator stays nonzero at every point of the actual rho orbit. -/
theorem orbitEvaluation_line_ne_zero (w : W) (i : Δ.support) : orbitEvaluation H Δ w (line H Δ i) ≠ 0 := by
  intro hz
  let μ := orbitWeight H Δ w
  have hμ : μ ((Φ).coroot i) = 0 := by
    change MvPolynomial.aeval (weightCoordinates H Δ μ) (ℓ ((Φ).coroot i)) = 0 at hz
    rwa [eval_cartanPolynomialGenerator] at hz
  have he : orbitWeight H Δ (w*s i) = orbitWeight H Δ w := by
    rw [orbitWeight_mul_simple,(Φ).reflection_apply]
    change μ - μ ((Φ).coroot i) • (Φ).root i = μ
    rw [hμ,zero_smul,sub_zero]
  have hs : s i = 1 := by
    have h := orbitWeight_injective H Δ he
    exact mul_left_cancel (h.trans (mul_one w).symm)
  have h := congrArg (weylLength H Δ) hs
  rw [weylLength_simple,weylLength_one] at h
  omega

/-- Polynomials interpolate the indicator of each Weyl orbit point. -/
theorem exists_orbit_indicator (w : W) : ∃ p : A,
    orbitEvaluation H Δ w p = 1 ∧ ∀ v : W, v ≠ w → orbitEvaluation H Δ v p = 0 := by
  classical
  letI := Center.rootAutomorphism_finite (Φ)
  letI := Fintype.ofFinite W
  let I := {v : W // v ≠ w}
  let c (v : W) := weightCoordinates H Δ (orbitWeight H Δ v)
  have hc : Function.Injective c := (weightCoordinates_injective H Δ).comp (orbitWeight_injective H Δ)
  have hne (v : I) : ∃ j, c w j ≠ c v.val j := by
    by_contra! he
    exact v.property (hc (funext he)).symm
  choose j hj using hne
  let f (v : I) : A := C ((c w (j v) - c v.val (j v))⁻¹) * (MvPolynomial.X (j v) - C (c v.val (j v)))
  have hfw (v : I) : orbitEvaluation H Δ w (f v) = 1 := by
    change MvPolynomial.aeval (c w) (f v) = _
    simp [f,sub_ne_zero.mpr (hj v)]
  have hfv (v : I) : orbitEvaluation H Δ v.val (f v) = 0 := by
    change MvPolynomial.aeval (c v.val) (f v) = 0
    simp [f]
  refine ⟨∏ v : I, f v,by simp only [map_prod,hfw,Finset.prod_const_one],?_⟩
  intro v hv
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨v,hv⟩ : I)) (hfv ⟨v,hv⟩)

/-- Vanishing on the length-bounded orbit segment forces vanishing after a word of that length. -/
theorem orbitEvaluation_word_eq_zero (a : List Δ.support) (w : W) (p : A)
    (hp : ∀ v : W, len v ≤ a.length → orbitEvaluation H Δ (w*v) p = 0) :
    orbitEvaluation H Δ w (D a p) = 0 := by
  induction a generalizing w with
  | nil => simpa only [dividedDifferenceWord_nil,mul_one] using hp 1 (by simp)
  | cons i a ih =>
    have h₁ := ih w (fun v hv => hp v (by simp only [List.length_cons]; omega))
    have h₂ := ih (w*s i) (fun v hv => by
      rw [mul_assoc]
      apply hp
      have hh := weylLength_mul_le H Δ (s i) v
      rw [weylLength_simple] at hh
      simp only [List.length_cons]
      omega)
    have h := congrArg (orbitEvaluation H Δ w)
      (line_mul_dividedDifference H Δ i (D a p))
    rw [map_mul,map_sub,orbitEvaluation_reflect,h₁,h₂,sub_self] at h
    rw [dividedDifferenceWord_cons]
    exact (mul_eq_zero.mp h).resolve_left (orbitEvaluation_line_ne_zero H Δ w i)

/-- For a reduced word the full orbit term cannot cancel with shorter terms. -/
theorem orbitEvaluation_reduced_word_ne_zero (a : List Δ.support) (ha : WeylReduced H Δ a) (w : W) (p : A)
    (hp : ∀ v : W, len v < a.length → orbitEvaluation H Δ (w*v) p = 0)
    (hw : orbitEvaluation H Δ (w*π a) p ≠ 0) : orbitEvaluation H Δ w (D a p) ≠ 0 := by
  induction a generalizing w with
  | nil => simpa only [weylWord_nil,mul_one,dividedDifferenceWord_nil] using hw
  | cons i a ih =>
    have h₀ := orbitEvaluation_word_eq_zero H Δ a w p
      (fun v hv => hp v (by simp only [List.length_cons]; omega))
    have h₁ := ih (weylReduced_tail H Δ ha) (w*s i) (fun v hv => by
      rw [mul_assoc]
      apply hp
      have hh := weylLength_mul_le H Δ (s i) v
      rw [weylLength_simple] at hh
      simp only [List.length_cons]
      omega) (by rwa [mul_assoc,← weylWord_cons])
    have h := congrArg (orbitEvaluation H Δ w)
      (line_mul_dividedDifference H Δ i (D a p))
    rw [map_mul,map_sub,orbitEvaluation_reflect,h₀,zero_sub] at h
    intro hz
    rw [dividedDifferenceWord_cons] at hz
    rw [hz,mul_zero,eq_comm,neg_eq_zero] at h
    exact h₁ h

/-- A reduced word gives a nonzero divided-difference operator on actual polynomials. -/
theorem dividedDifferenceWord_ne_zero_of_reduced (a : List Δ.support) (ha : WeylReduced H Δ a) :
    D a ≠ 0 := by
  obtain ⟨p,hp,hz⟩ := exists_orbit_indicator H Δ (π a)
  have h := orbitEvaluation_reduced_word_ne_zero H Δ a ha 1 p (fun v hv => by
    rw [one_mul]
    apply hz
    intro he
    rw [he,show len (π a) = a.length from ha] at hv
    omega) (by rw [one_mul,hp]; exact one_ne_zero)
  intro he
  rw [he,LinearMap.zero_apply,map_zero] at h
  exact h rfl

end BGG.Center.WeylReflectionPolynomial
