import BGG.Verma.ShapovalovElementNormalizationLift
import BGG.Verma.ShapovalovElementIdeal

/-! Normalized uniform Shapovalov elements for every positive root. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ

/-- Every actual negative PBW weight fiber is homogeneous for the Cartan commutator. -/
theorem negativeWeightFiber_commutator (ν : H →ₗ[K] K) {u : UN}
    (hu : u ∈ negativeWeightFiber H Δ ν) (h : H) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (nNeg H Δ).incl u⁆ =
      ν h • envelopingMap (nNeg H Δ).incl u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    change negativeWordWeight H Δ w.val = ν at hw
    have he := lie_negativeWord H Δ h w.val
    simpa only [negativeWord,← orderedMonomialBasis_apply,hw] using he
  | zero => simp only [map_zero,lie_zero,smul_zero]
  | add u v _ _ hu hv => simp only [map_add,lie_add,hu,hv,smul_add]
  | smul c u _ hu => simp only [map_smul,lie_smul,hu,smul_comm c]

include Δ in
/-- Genuine Cartan enveloping factors commute with Cartan generators. -/
theorem cartanEnveloping_commutator (h : H) (a : UH) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap H.incl a⁆ = 0 := by
  have he : UniversalEnvelopingAlgebra.ι K h * a = a * UniversalEnvelopingAlgebra.ι K h := by
    apply (Center.cartanPolynomialEquiv H Δ).injective
    simp only [map_mul]
    exact mul_comm _ _
  have hm := congrArg (envelopingMap H.incl) he
  simp only [map_mul,envelopingMap_iota] at hm
  exact sub_eq_zero.mpr hm

/-- A finite family of homogeneous negative factors times Cartan polynomials remains homogeneous. -/
theorem polynomialFamilyLowerBorel_commutator {ι : Type*} (S : Finset ι)
    (u : ι → UN) (p : ι → P) (ν : H →ₗ[K] K)
    (hu : ∀ i ∈ S, u i ∈ negativeWeightFiber H Δ ν) (h : H) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L),
      envelopingMap (bNeg H Δ).incl (polynomialFamilyLowerBorel H Δ S u p)⁆ =
      ν h • envelopingMap (bNeg H Δ).incl (polynomialFamilyLowerBorel H Δ S u p) := by
  simp only [polynomialFamilyLowerBorel,map_sum,map_mul,enveloping_negativeToLowerBorel,
    enveloping_cartanToLowerBorel,lie_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hcomm (a b c : U) : ⁅a,b*c⁆ = ⁅a,b⁆*c+b*⁅a,c⁆ := by
    simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
    abel
  rw [hcomm,negativeWeightFiber_commutator H Δ ν (hu i hi),cartanEnveloping_commutator H Δ,
    mul_zero,add_zero,smul_mul_assoc]

/-- The displayed normalized lower-Borel lift has exactly its prescribed weight. -/
theorem normalizedLowerBorelLift_commutator (ν : H →ₗ[K] K)
    (p : RaisingWords H Δ ν → P) (M : UN) (hM : M ∈ negativeWeightFiber H Δ ν)
    (d : ℕ) (h : H) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L),
      envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p M d)⁆ =
      ν h • envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p M d) := by
  rw [normalizedLowerBorelLift,map_add,lie_add,enveloping_negativeToLowerBorel,
    negativeWeightFiber_commutator H Δ ν hM,polynomialFamilyLowerBorel_commutator]
  · exact (smul_add _ _ _).symm
  · intro w hw
    exact Submodule.subset_span ⟨w.val,w.property,rfl⟩

/-- The constructed normalized family gives actual singular vectors on its root wall. -/
theorem normalizedLowerBorelLift_positive (ν : H →ₗ[K] K)
    (p : RaisingWords H Δ ν → P) (v : List Δ.support)
    (hv : 0 < v.length)
    (hM : generatorWord (v.map (Center.negativeSimple H Δ)) ∈ negativeWeightFiber H Δ ν)
    (lam : H →ₗ[K] K)
    (hp : ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
      (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0)
    (hn : negativeFamily H Δ ν p lam-generatorWord (v.map (Center.negativeSimple H Δ)) ∈
      wordFiltration (negativeRootBasis H Δ) (v.length-1))
    (x : nPos H Δ) :
    UniversalEnvelopingAlgebra.ι K (x : L) •
      (envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p
        (generatorWord (v.map (Center.negativeSimple H Δ))) (v.length-1)) • generator H Δ lam) = 0 := by
  have hvn : ∀ z ∈ v.map (Center.negativeSimple H Δ), z ≠ 0 := by
    intro z hz hz0
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact negativeSimple_iota_ne_zero H Δ i (by rw [hz0,map_zero])
  obtain ⟨f,hf,he⟩ := exists_hom_of_normalized_family H Δ ν p lam hp
    (v.map (Center.negativeSimple H Δ)) hvn (by simpa only [List.length_map] using hv)
    (by simpa only [List.length_map] using hn)
  have ht := normalizedLowerBorelLift_specialize_wall H Δ ν p _ hM (v.length-1) lam hn
  have hs := (pbwEquiv H Δ lam).injective (ht.trans he.symm)
  rw [hs,← map_smul,HighestWeightQuotient.positive_generator,map_zero]

/-- Humphreys 4.12(a),(b): every positive root has a uniform lower-Borel element of the
correct weight, with coefficient-one leading product in the actual simple generators
and all remaining negative PBW factors of strictly smaller degree. -/
theorem exists_normalized_shapovalov_element (γ : H.root) (hγ : Δ.IsPos γ) (r : ℕ) (hr : 0 < r) :
    ∃ (v : List Δ.support) (p : RaisingWords H Δ (-((r : K) • (rootSystem H).root γ)) → P)
      (theta : UB),
      0 < v.length ∧ (v.map (G).baseSupp).sum = (r : K) • (rootSystem H).root γ ∧
      (v.length : ℤ) = (r : ℤ)*Δ.height γ ∧
      theta = normalizedLowerBorelLift H Δ (-((r : K) • (rootSystem H).root γ)) p
        (generatorWord (v.map (Center.negativeSimple H Δ))) (v.length-1) ∧
      (∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta⁆ =
        (-((r : K) • (rootSystem H).root γ)) h • envelopingMap (bNeg H Δ).incl theta) ∧
      (∀ x : nPos H Δ, ⁅UniversalEnvelopingAlgebra.ι K (x : L),envelopingMap (bNeg H Δ).incl theta⁆ ∈
        rootWallIdeal H Δ γ r) := by
  obtain ⟨v,hv,hroot,p,hp⟩ := exists_normalized_root_family H Δ γ hγ r hr
  let M : UN := generatorWord (v.map (Center.negativeSimple H Δ))
  have hM : M ∈ negativeWeightFiber H Δ (-((r : K) • (rootSystem H).root γ)) := by
    simpa only [hroot] using simpleGeneratorWord_mem_fiber H Δ v
  refine ⟨v,p,normalizedLowerBorelLift H Δ _ p M (v.length-1),hv,hroot,
    simpleWord_length_eq_root_height H Δ γ r v hroot,rfl,?_,?_⟩
  · exact normalizedLowerBorelLift_commutator H Δ _ p M hM (v.length-1)
  · intro x
    apply mem_rootWallIdeal_of_vanish H Δ
    intro lam hlam
    rw [Ring.lie_def,sub_smul,mul_smul,mul_smul,
      HighestWeightQuotient.positive_generator,smul_zero,sub_zero]
    exact normalizedLowerBorelLift_positive H Δ _ p v hv hM lam (hp lam hlam).1 (hp lam hlam).2 x

end BGG.Verma
