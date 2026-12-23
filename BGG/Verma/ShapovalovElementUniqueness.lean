import BGG.Verma.ShapovalovElement
import BGG.Verma.ShapovalovElementLowerBorel
import BGG.Verma.HomDimension

/-! Uniqueness of actual normalized Shapovalov elements modulo the root-wall ideal. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW BGG.Center
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K

/-- The actual root-wall generator kills a Verma generator on its wall. -/
theorem rootWallGenerator_kills (γ : H.root) (r : ℕ) (lam : H →ₗ[K] K)
    (hw : (lam+rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    rootWallGenerator H Δ γ r • generator H Δ lam = 0 := by
  rw [rootWallGenerator,add_smul,HighestWeightQuotient.cartan_generator,algebraMap_smul,← add_smul]
  have he : lam ((rootSystem H).coroot γ)+(rho H Δ ((rootSystem H).coroot γ)-(r : K)) = 0 := by
    rw [LinearMap.add_apply] at hw
    linear_combination hw
  rw [he,zero_smul]

/-- Every member of the book's actual left ideal kills every wall Verma generator. -/
theorem rootWallIdeal_kills (γ : H.root) (r : ℕ) (lam : H →ₗ[K] K)
    (hw : (lam+rho H Δ) ((rootSystem H).coroot γ) = (r : K))
    {a : U} (ha : a ∈ rootWallIdeal H Δ γ r) : a • generator H Δ lam = 0 := by
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
  clear ha
  have hb0 : b • generator H Δ lam = 0 := by
    induction hb using Submodule.span_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact rootWallGenerator_kills H Δ γ r lam hw
    | zero => exact zero_smul _ _
    | add x y _ _ hx hy => rw [add_smul,hx,hy,add_zero]
    | smul x y _ hy => rw [smul_eq_mul,mul_smul,hy,smul_zero]
  have hc0 : c • generator H Δ lam = 0 := by
    induction hc using Submodule.span_induction with
    | mem z hz => obtain ⟨x,rfl⟩ := hz; exact HighestWeightQuotient.positive_generator H (nPos H Δ) lam x
    | zero => exact zero_smul _ _
    | add x y _ _ hx hy => rw [add_smul,hx,hy,add_zero]
    | smul x y _ hy => rw [smul_eq_mul,mul_smul,hy,smul_zero]
  rw [add_smul,hb0,hc0,add_zero]

/-- Every explicit lower-degree negative-times-Cartan remainder gives the required
PBW normalization after specialization, for every highest weight. -/
theorem lowerBorel_remainder_specialize {ι : Type*} (S : Finset ι)
    (u : ι → UN) (p : ι → P) (M : UN) (d : ℕ)
    (hu : ∀ i ∈ S, u i ∈ wordFiltration (negativeRootBasis H Δ) d)
    (theta : UB) (he : theta = envelopingMap (negativeToLowerBorel H Δ) M +
      polynomialFamilyLowerBorel H Δ S u p) (lam : H →ₗ[K] K) :
    pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl theta • generator H Δ lam)-M ∈
      wordFiltration (negativeRootBasis H Δ) d := by
  rw [he,map_add,add_smul,map_add,enveloping_negativeToLowerBorel,
    ← pbwEquiv_symm_apply,LinearEquiv.apply_symm_apply,polynomialFamilyLowerBorel_specialize,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hu i hi))

/-- The actual constructed lift satisfies the normalization used in uniqueness at every parameter. -/
theorem normalizedLowerBorelLift_normalization (ν : H →ₗ[K] K)
    (p : RaisingWords H Δ ν → P) (M : UN) (hM : M ∈ negativeWeightFiber H Δ ν)
    (d : ℕ) (lam : H →ₗ[K] K) :
    pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p M d) •
      generator H Δ lam)-M ∈ wordFiltration (negativeRootBasis H Δ) d := by
  rw [normalizedLowerBorelLift_specialize H Δ ν p M hM]
  exact globallyNormalizedFamily_filtration H Δ ν p M hM d lam

/-- A shared coefficient-one top symbol removes the scalar ambiguity between two vectors. -/
theorem normalized_generatorWord_scalar_eq_one (v : List (nNeg H Δ))
    (hv : ∀ x ∈ v, x ≠ 0) (hl : 0 < v.length) (a b : UN) (c : K)
    (ha : a-generatorWord v ∈ wordFiltration (negativeRootBasis H Δ) (v.length-1))
    (hb : b-generatorWord v ∈ wordFiltration (negativeRootBasis H Δ) (v.length-1))
    (he : a=c • b) : c=1 := by
  have hsa := polynomialSymbol_eq_zero (negativeRootBasis H Δ) (j := v.length) (by omega) ha
  have hsb := polynomialSymbol_eq_zero (negativeRootBasis H Δ) (j := v.length) (by omega) hb
  rw [map_sub] at hsa hsb
  have hsa' := sub_eq_zero.mp hsa
  have hsb' := sub_eq_zero.mp hsb
  have he' := congrArg (polynomialSymbol (negativeRootBasis H Δ) v.length) he
  rw [map_smul,hsa',hsb'] at he'
  have hz : (c-1) • polynomialSymbol (negativeRootBasis H Δ) v.length (generatorWord v) = 0 := by
    rw [sub_smul,one_smul,← he',sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right
    (generatorWord_top_ne_zero (negativeRootBasis H Δ) v hv))

/-- Actual Cartan homogeneity and the original commutator ideal relations make each
wall specialization an actual highest-weight vector. -/
theorem lowerBorel_wall_highestWeight (theta : UB) (ν : H →ₗ[K] K) (γ : H.root) (r : ℕ)
    (hweight : ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta⁆ =
      ν h • envelopingMap (bNeg H Δ).incl theta)
    (hpositive : ∀ x : nPos H Δ,
      ⁅UniversalEnvelopingAlgebra.ι K (x : L),envelopingMap (bNeg H Δ).incl theta⁆ ∈ rootWallIdeal H Δ γ r)
    (lam : H →ₗ[K] K) (hw : (lam+rho H Δ) ((rootSystem H).coroot γ) = (r : K)) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) (lam+ν)
      (envelopingMap (bNeg H Δ).incl theta • generator H Δ lam) := by
  constructor
  · intro x
    have he := rootWallIdeal_kills H Δ γ r lam hw (hpositive x)
    rw [Ring.lie_def,sub_smul,mul_smul,mul_smul,HighestWeightQuotient.positive_generator,
      smul_zero,sub_zero] at he
    exact he
  · intro h
    exact homogeneous_smul_highestWeight H (nPos H Δ) lam _ ν hweight h

/-- Any two actual normalized lower-Borel solutions differ by the actual right root-wall
factor.  The normalization hypothesis is implied by every displayed remainder in (b). -/
theorem normalized_shapovalov_unique_mod_rootWall [IsAlgClosed K]
    (γ : H.root) (r : ℕ) (ν : H →ₗ[K] K) (v : List (nNeg H Δ))
    (hv : ∀ x ∈ v, x ≠ 0) (hl : 0 < v.length) (theta₁ theta₂ : UB)
    (hw₁ : ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta₁⁆ =
      ν h • envelopingMap (bNeg H Δ).incl theta₁)
    (hw₂ : ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta₂⁆ =
      ν h • envelopingMap (bNeg H Δ).incl theta₂)
    (hp₁ : ∀ x : nPos H Δ, ⁅UniversalEnvelopingAlgebra.ι K (x : L),
      envelopingMap (bNeg H Δ).incl theta₁⁆ ∈ rootWallIdeal H Δ γ r)
    (hp₂ : ∀ x : nPos H Δ, ⁅UniversalEnvelopingAlgebra.ι K (x : L),
      envelopingMap (bNeg H Δ).incl theta₂⁆ ∈ rootWallIdeal H Δ γ r)
    (hn₁ : ∀ lam : H →ₗ[K] K, (lam+rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl theta₁ • generator H Δ lam)-generatorWord v ∈
        wordFiltration (negativeRootBasis H Δ) (v.length-1))
    (hn₂ : ∀ lam : H →ₗ[K] K, (lam+rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl theta₂ • generator H Δ lam)-generatorWord v ∈
        wordFiltration (negativeRootBasis H Δ) (v.length-1)) :
    ∃ eta : UB, theta₁-theta₂ = eta *
      (UniversalEnvelopingAlgebra.ι K (cartanToLowerBorel H Δ ((rootSystem H).coroot γ)) +
        algebraMap K UB (rho H Δ ((rootSystem H).coroot γ)-(r : K))) := by
  apply lowerBorel_rootWall_factor_of_vanish H Δ
  intro lam hw
  let h₁ := lowerBorel_wall_highestWeight H Δ theta₁ ν γ r hw₁ hp₁ lam hw
  let h₂ := lowerBorel_wall_highestWeight H Δ theta₂ ν γ r hw₂ hp₂ lam hw
  let f₁ := HighestWeightQuotient.lift H (nPos H Δ) (lam+ν) h₁
  let f₂ := HighestWeightQuotient.lift H (nPos H Δ) (lam+ν) h₂
  have hf₂ : f₂ ≠ 0 := by
    intro hz
    have hz' := congrArg (fun f : Space H Δ (lam+ν) →ₗ[U] Space H Δ lam => f (generator H Δ (lam+ν))) hz
    have hz'' : envelopingMap (bNeg H Δ).incl theta₂ • generator H Δ lam = 0 := by
      simpa only [f₂,HighestWeightQuotient.lift_generator,LinearMap.zero_apply] using hz'
    apply normalized_generatorWord_ne_zero (negativeRootBasis H Δ) v hv hl _ (hn₂ lam hw)
    rw [hz'',map_zero]
  obtain ⟨c,hc⟩ := hom_eq_scalar_of_ne_zero H Δ (lam+ν) lam f₂ hf₂ f₁
  have he : envelopingMap (bNeg H Δ).incl theta₁ • generator H Δ lam =
      c • (envelopingMap (bNeg H Δ).incl theta₂ • generator H Δ lam) := by
    have hh := congrArg (fun f : Space H Δ (lam+ν) →ₗ[U] Space H Δ lam => f (generator H Δ (lam+ν))) hc
    simpa only [f₁,f₂,LinearMap.smul_apply,HighestWeightQuotient.lift_generator] using hh
  have hep := congrArg (pbwEquiv H Δ lam) he
  rw [map_smul (pbwEquiv H Δ lam) c] at hep
  have hc1 := normalized_generatorWord_scalar_eq_one H Δ v hv hl _ _ c (hn₁ lam hw) (hn₂ lam hw) hep
  rw [hc1,one_smul] at he
  rw [map_sub,sub_smul,he,sub_self]

end BGG.Verma
