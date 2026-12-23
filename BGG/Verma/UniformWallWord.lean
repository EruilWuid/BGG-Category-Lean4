import BGG.Verma.SimplePBWLeadingWord

/-! A uniform Shapovalov element rescaled for our PBW basis. Its polynomial
coefficients have a fixed leading word at every point of the Cartan dual. -/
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


theorem negativeFamily_scalar (ν : Wt) (p : RaisingWords H Δ ν → P) (c : K) (μ : Wt) :
    negativeFamily H Δ ν (fun i => MvPolynomial.C c * p i) μ =
      c • negativeFamily H Δ ν p μ := by
  simp only [negativeFamily,Finset.smul_sum,map_mul,MvPolynomial.aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply,smul_smul]

theorem uniform_wall_word (a : H.root) (ha : Δ.IsPos a) (r : ℕ) (hr : 0 < r) :
    let α := (r : K) • (rootSystem H).root a
    ∃ (w : List (I)) (p : RaisingWords H Δ (-α) → P) (θ : UB),
      0 < w.length ∧ negativeWordWeight H Δ w = -α ∧
      (∀ μ : Wt, pbwEquiv H Δ μ (jᵦ θ • generator H Δ μ) = negativeFamily H Δ (-α) p μ) ∧
      (∀ μ : Wt, negativeFamily H Δ (-α) p μ - word (b) w ∈ F (w.length-1)) ∧
      (∀ μ : Wt, (μ+Center.rho H Δ) ((rootSystem H).coroot a) = (r:K) →
        ∃ f : Space H Δ (μ+ -α) →ₗ[U] Space H Δ μ,
          f ≠ 0 ∧ f (generator H Δ (μ+ -α)) = jᵦ θ • generator H Δ μ) := by
  let α := (r:K) • (rootSystem H).root a
  obtain ⟨v,hv,hroot,p,hp⟩ := exists_normalized_root_family H Δ a ha r hr
  obtain ⟨w,c,hc,hl,hw,he⟩ := simple_product_scaled_word H Δ v
  rw [hroot] at hw
  let M : UN := generatorWord (v.map (Y))
  let d := v.length-1
  have hM : M ∈ negativeWeightFiber H Δ (-α) := by
    simpa only [hroot] using simpleGeneratorWord_mem_fiber H Δ v
  let q := globallyNormalizedFamily H Δ (-α) p M d
  let θ := normalizedLowerBorelLift H Δ (-α) p M d
  have hθ (μ : Wt) : pbwEquiv H Δ μ (jᵦ θ • generator H Δ μ) =
      negativeFamily H Δ (-α) q μ := normalizedLowerBorelLift_specialize H Δ _ p M hM d μ
  refine ⟨w,(fun i => MvPolynomial.C c⁻¹ * q i),c⁻¹ • θ,by omega,hw,?_,?_,?_⟩
  · intro μ
    rw [map_smul (jᵦ) c⁻¹ θ,smul_assoc,map_smul,hθ,negativeFamily_scalar]
  · intro μ
    have ht := (F d).smul_mem c⁻¹ (globallyNormalizedFamily_filtration H Δ _ p M hM d μ)
    change c⁻¹ • (negativeFamily H Δ (-α) q μ - M) ∈ F d at ht
    rw [smul_sub,show M = c • word (b) w from he,inv_smul_smul₀ hc] at ht
    rw [negativeFamily_scalar,hl]
    exact ht
  · intro μ hμ
    have hne : ∀ x ∈ v.map (Y), x ≠ 0 := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      intro hz
      exact negativeSimple_iota_ne_zero H Δ i (by rw [hz,map_zero])
    obtain ⟨f,hf,heq⟩ := exists_hom_of_normalized_family H Δ (-α) p μ (hp μ hμ).1
      (v.map (Y)) hne (by simpa only [List.length_map] using hv)
      (by simpa only [List.length_map] using (hp μ hμ).2)
    have hfθ : f (generator H Δ (μ+ -α)) = jᵦ θ • generator H Δ μ := by
      apply (pbwEquiv H Δ μ).injective
      rw [hθ,heq]
      exact (globallyNormalizedFamily_eq H Δ _ p M d μ (hp μ hμ).2).symm
    refine ⟨c⁻¹ • f,smul_ne_zero (inv_ne_zero hc) hf,?_⟩
    rw [LinearMap.smul_apply,hfθ,map_smul,smul_assoc]

end BGG.Verma
