import BGG.Verma.ShapovalovElementExistence
import BGG.Verma.ShapovalovElementWall

/-! Global leading normalization and lower-Borel lifts of the constructed root families. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K
local notation "W" => OrderedWord (finrank K (nNeg H Δ))
local notation "G" => generatorBasis H Δ

/-- Actual simple-generator products have the sum of their negative simple weights. -/
theorem simpleGeneratorWord_commutator (v : List Δ.support) (h : H) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L),
      envelopingMap (nNeg H Δ).incl (generatorWord (v.map (Center.negativeSimple H Δ)))⁆ =
      -((v.map (G).baseSupp).sum h) •
        envelopingMap (nNeg H Δ).incl (generatorWord (v.map (Center.negativeSimple H Δ))) := by
  induction v with
  | nil => simp [generatorWord,Ring.lie_def]
  | cons i v ih =>
    have he : ⁅(h : L),(G).f i⁆ = -((G).baseSupp i h) • (G).f i := by
      have hh := (G).baseSupp_apply_smul_f i h
      change (G).baseSupp i h • (G).f i = -⁅(h : L),(G).f i⁆ at hh
      simpa only [neg_neg,neg_smul] using congrArg (fun x : L => -x) hh.symm
    have hcomm (a b c : U) : ⁅a,b*c⁆ = ⁅a,b⁆*c+b*⁅a,c⁆ := by
      simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
      abel
    simp only [List.map_cons,generatorWord,List.prod_cons,map_mul,envelopingMap_iota]
    rw [hcomm,← LieHom.map_lie]
    change UniversalEnvelopingAlgebra.ι K ⁅(h : L),(G).f i⁆ *
      envelopingMap (nNeg H Δ).incl (generatorWord (v.map (Center.negativeSimple H Δ))) +
      UniversalEnvelopingAlgebra.ι K ((G).f i) *
        ⁅UniversalEnvelopingAlgebra.ι K (h : L),
          envelopingMap (nNeg H Δ).incl (generatorWord (v.map (Center.negativeSimple H Δ)))⁆ = _
    rw [he,map_smul,ih]
    simp only [List.sum_cons,LinearMap.add_apply,neg_add_rev,add_smul,smul_mul_assoc,mul_smul_comm]
    exact add_comm _ _

/-- The product of actual simple generators lies in the prescribed negative PBW fiber. -/
theorem simpleGeneratorWord_mem_fiber (v : List Δ.support) :
    generatorWord (v.map (Center.negativeSimple H Δ)) ∈
      negativeWeightFiber H Δ (-(v.map (G).baseSupp).sum) := by
  let M : UN := generatorWord (v.map (Center.negativeSimple H Δ))
  have hw : (pbwEquiv H Δ (0 : H →ₗ[K] K)).symm M ∈
      LieModule.weightSpace (Space H Δ (0 : H →ₗ[K] K)) ((0 : H →ₗ[K] K) + -(v.map (G).baseSupp).sum) := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • (pbwEquiv H Δ (0 : H →ₗ[K] K)).symm M = _
    rw [pbwEquiv_symm_apply]
    exact homogeneous_smul_highestWeight H (nPos H Δ) 0 _ (-(v.map (G).baseSupp).sum)
      (fun h => simpleGeneratorWord_commutator H Δ v h) h
  have hf := pbwEquiv_mem_negativeWeightFiber H Δ 0 (-(v.map (G).baseSupp).sum) hw
  simpa only [LinearEquiv.apply_symm_apply] using hf

/-- Family coefficients are precisely their actual target-weight PBW coordinates. -/
theorem negativeFamily_coefficient (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (lam : H →ₗ[K] K) (w : RaisingWords H Δ ν) :
    negativeCoefficient H Δ w.val (negativeFamily H Δ ν p lam) =
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w) := by
  simp only [negativeFamily,map_sum,map_smul,negativeCoefficient,Module.Basis.coord_apply]
  rw [Finset.sum_eq_single w]
  · simp only [Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro z hz hne
    have hval : z.val ≠ w.val := fun he => hne (Subtype.ext he)
    simp only [Basis.repr_self,Finsupp.single_apply,ite_eq_right hval,smul_zero]
  · simp

/-- A coordinate above the genuine filtration degree vanishes. -/
theorem negativeCoefficient_filtration_zero (d : ℕ) {u : UN}
    (hu : u ∈ wordFiltration (negativeRootBasis H Δ) d) (w : W) (hw : d < w.val.length) :
    negativeCoefficient H Δ w u = 0 := by
  rw [wordFiltration_eq_ordered_span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨z,hz,rfl⟩ := hu
    rw [← orderedMonomialBasis_apply]
    have hne : z ≠ w := by intro he; subst z; omega
    simp only [negativeCoefficient,Module.Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul r x _ hx => rw [map_smul,hx,smul_zero]

/-- Replace only coefficients above a chosen degree by their fixed leading-product constants. -/
def globallyNormalizedFamily (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P) (M : UN) (d : ℕ) :
    RaisingWords H Δ ν → P := fun w =>
  if w.val.val.length ≤ d then p w else MvPolynomial.C (negativeCoefficient H Δ w.val M)

/-- The replacement has the required leading normalization at every parameter value. -/
theorem globallyNormalizedFamily_filtration (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (M : UN) (hM : M ∈ negativeWeightFiber H Δ ν) (d : ℕ) (lam : H →ₗ[K] K) :
    negativeFamily H Δ ν (globallyNormalizedFamily H Δ ν p M d) lam-M ∈
      wordFiltration (negativeRootBasis H Δ) d := by
  have he : M = ∑ w : RaisingWords H Δ ν, negativeCoefficient H Δ w.val M •
      orderedMonomialBasis (negativeRootBasis H Δ) w.val := (negativeWeightFiber_sum H Δ ν hM).symm
  have he' : negativeFamily H Δ ν (globallyNormalizedFamily H Δ ν p M d) lam-M =
      ∑ w : RaisingWords H Δ ν,
        (MvPolynomial.aeval (Center.weightCoordinates H Δ lam)
          (globallyNormalizedFamily H Δ ν p M d w)-negativeCoefficient H Δ w.val M) •
            orderedMonomialBasis (negativeRootBasis H Δ) w.val := by
    calc
      _ = negativeFamily H Δ ν (globallyNormalizedFamily H Δ ν p M d) lam -
          ∑ w : RaisingWords H Δ ν, negativeCoefficient H Δ w.val M •
            orderedMonomialBasis (negativeRootBasis H Δ) w.val := congrArg (fun z => _-z) he
      _ = _ := by simp only [negativeFamily,Finset.sum_sub_distrib,sub_smul]
  rw [he']
  apply Submodule.sum_mem
  intro w hw
  by_cases hd : w.val.val.length ≤ d
  · apply Submodule.smul_mem
    simpa only [orderedMonomialBasis_apply] using word_mem_filtration (negativeRootBasis H Δ) w.val.val hd
  · simp only [globallyNormalizedFamily,ite_eq_right hd,MvPolynomial.aeval_C,
      Algebra.algebraMap_self,RingHom.id_apply,sub_self,zero_smul]
    exact Submodule.zero_mem _

/-- Where the original family was normalized, the replacement leaves its exact value unchanged. -/
theorem globallyNormalizedFamily_eq (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (M : UN) (d : ℕ) (lam : H →ₗ[K] K)
    (hn : negativeFamily H Δ ν p lam-M ∈ wordFiltration (negativeRootBasis H Δ) d) :
    negativeFamily H Δ ν (globallyNormalizedFamily H Δ ν p M d) lam = negativeFamily H Δ ν p lam := by
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hd : w.val.val.length ≤ d
  · simp only [globallyNormalizedFamily,ite_eq_left hd]
  · have he := negativeCoefficient_filtration_zero H Δ d hn w.val (by omega)
    rw [map_sub,negativeFamily_coefficient] at he
    have he' := sub_eq_zero.mp he
    simp only [globallyNormalizedFamily,ite_eq_right hd,MvPolynomial.aeval_C,
      Algebra.algebraMap_self,RingHom.id_apply,he']


/-- The number of actual simple factors is precisely r times the root height. -/
theorem simpleWord_length_eq_root_height (γ : H.root) (r : ℕ) (v : List Δ.support)
    (hv : (v.map (G).baseSupp).sum = (r : K) • (rootSystem H).root γ) :
    (v.length : ℤ) = (r : ℤ) * Δ.height γ := by
  let ht : (H →ₗ[K] K) →ₗ[K] K := Δ.toWeightBasis.constr K (fun _ => 1)
  have hi (i : Δ.support) : ht ((rootSystem H).root i) = 1 := by
    change Δ.toWeightBasis.constr K (fun _ => (1 : K)) ((rootSystem H).root i) = 1
    simpa only [RootPairing.Base.toWeightBasis_apply] using
      Δ.toWeightBasis.constr_basis K (fun _ => (1 : K)) i
  have hs (i : Δ.support) : ht ((G).baseSupp i) = 1 := by
    rw [generatorBasis_baseSupp]
    exact hi i
  have hg : ht ((rootSystem H).root γ) = (Δ.height γ : K) := by
    obtain ⟨f,hf,hsgn,hroot⟩ := Δ.exists_root_eq_sum_int γ
    rw [hroot,map_sum,RootPairing.Base.height_eq_sum hroot]
    simp only [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_zsmul,hi ⟨j,hj⟩]
    simp
  have hl : ht ((v.map (G).baseSupp).sum) = (v.length : K) := by
    clear hv
    induction v with
    | nil => simp
    | cons i v ih => simp only [List.map_cons,List.sum_cons,map_add,hs,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring
  have he := congrArg ht hv
  rw [hl,map_smul,hg,smul_eq_mul] at he
  exact_mod_cast he


/-- A concrete lower-Borel element with the actual leading product displayed and every
remaining negative PBW factor restricted to strictly smaller degree. -/
def normalizedLowerBorelLift (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P) (M : UN) (d : ℕ) : UB :=
  envelopingMap (negativeToLowerBorel H Δ) M +
    polynomialFamilyLowerBorel H Δ (Finset.univ.filter (fun w : RaisingWords H Δ ν => w.val.val.length ≤ d))
      (fun w => orderedMonomialBasis (negativeRootBasis H Δ) w.val)
      (fun w => p w-MvPolynomial.C (negativeCoefficient H Δ w.val M))

/-- Specialization of the concrete displayed lift is exactly the globally normalized family. -/
theorem normalizedLowerBorelLift_specialize (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (M : UN) (hM : M ∈ negativeWeightFiber H Δ ν) (d : ℕ) (lam : H →ₗ[K] K) :
    pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p M d) •
      generator H Δ lam) = negativeFamily H Δ ν (globallyNormalizedFamily H Δ ν p M d) lam := by
  rw [normalizedLowerBorelLift,map_add,add_smul,map_add,enveloping_negativeToLowerBorel,
    ← pbwEquiv_symm_apply,LinearEquiv.apply_symm_apply,polynomialFamilyLowerBorel_specialize]
  have hcoord : (fun j => lam ((G).h' j)) = Center.weightCoordinates H Δ lam := by
    funext j
    exact (congrArg lam (Center.cartanBasis_apply H Δ j)).symm
  simp only [hcoord,map_sub,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply]
  have he : M = ∑ w : RaisingWords H Δ ν, negativeCoefficient H Δ w.val M •
      orderedMonomialBasis (negativeRootBasis H Δ) w.val := (negativeWeightFiber_sum H Δ ν hM).symm
  calc
    _ = (∑ w : RaisingWords H Δ ν, negativeCoefficient H Δ w.val M •
        orderedMonomialBasis (negativeRootBasis H Δ) w.val) +
      ∑ w ∈ Finset.univ.filter (fun w : RaisingWords H Δ ν => w.val.val.length ≤ d),
        (MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)-negativeCoefficient H Δ w.val M) •
          orderedMonomialBasis (negativeRootBasis H Δ) w.val := congrArg (fun z => z+_) he
    _ = _ := by
      rw [Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hd : w.val.val.length ≤ d
      · simp only [globallyNormalizedFamily,ite_eq_left hd]
        module
      · simp only [globallyNormalizedFamily,ite_eq_right hd,add_zero,MvPolynomial.aeval_C,
          Algebra.algebraMap_self,RingHom.id_apply]

/-- On a normalized wall the concrete lift specializes to the original constructed singular family. -/
theorem normalizedLowerBorelLift_specialize_wall (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (M : UN) (hM : M ∈ negativeWeightFiber H Δ ν) (d : ℕ) (lam : H →ₗ[K] K)
    (hn : negativeFamily H Δ ν p lam-M ∈ wordFiltration (negativeRootBasis H Δ) d) :
    pbwEquiv H Δ lam (envelopingMap (bNeg H Δ).incl (normalizedLowerBorelLift H Δ ν p M d) •
      generator H Δ lam) = negativeFamily H Δ ν p lam := by
  rw [normalizedLowerBorelLift_specialize H Δ ν p M hM,
    globallyNormalizedFamily_eq H Δ ν p M d lam hn]

end BGG.Verma


