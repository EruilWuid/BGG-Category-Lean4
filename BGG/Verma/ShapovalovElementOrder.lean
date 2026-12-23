import BGG.Verma.ShapovalovElement
import BGG.Verma.ShapovalovElementLowerBorel

/-! Prescribing the order of the genuine simple-root leading monomial. -/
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
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ

/-- The coefficient of a simple root in a simple-root word is its actual multiplicity. -/
theorem simpleWord_coordinate_count (v : List Δ.support) (i : Δ.support) :
    Δ.toWeightBasis.coord i ((v.map (G).baseSupp).sum) = (v.count i : K) := by
  have hi (j : Δ.support) : Δ.toWeightBasis.coord i ((G).baseSupp j) = if i=j then 1 else 0 := by
    rw [generatorBasis_baseSupp]
    rw [← RootPairing.Base.toWeightBasis_apply]
    simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    split_ifs with h <;> simp_all
  induction v with
  | nil => simp
  | cons j v ih =>
    simp only [List.map_cons,List.sum_cons,map_add,hi,ih]
    by_cases hij : i=j
    · subst j
      simp [List.count_cons,add_comm]
    · simp [List.count_cons,hij,Ne.symm hij]

/-- The multiplicity of each genuine simple factor is r times the corresponding root coefficient. -/
theorem simpleWord_count_eq_scaled_root_coordinate (γ : H.root) (r : ℕ) (v : List Δ.support)
    (hv : (v.map (G).baseSupp).sum = (r : K) • (rootSystem H).root γ) (i : Δ.support) :
    (v.count i : K) = (r : K) * Δ.toWeightBasis.coord i ((rootSystem H).root γ) := by
  rw [← simpleWord_coordinate_count H Δ v i,hv,map_smul,smul_eq_mul]

/-- Equal total root weights force two lists of actual simple generators to be permutations. -/
theorem simpleWord_perm_of_sum_eq (v w : List Δ.support)
    (h : (v.map (G).baseSupp).sum = (w.map (G).baseSupp).sum) : v.Perm w := by
  apply List.perm_iff_count.mpr
  intro i
  have he := congrArg (Δ.toWeightBasis.coord i) h
  rw [simpleWord_coordinate_count,simpleWord_coordinate_count] at he
  exact_mod_cast he

/-- The root-height family may be normalized against any prescribed simple word having
exactly the requested total root weight. -/
theorem exists_normalized_root_family_prescribed_word (γ : H.root) (hγ : Δ.IsPos γ)
    (r : ℕ) (hr : 0 < r) (v : List Δ.support)
    (hvroot : (v.map (G).baseSupp).sum = (r : K) • (rootSystem H).root γ) :
    0 < v.length ∧ ∃ p : RaisingWords H Δ (-((r : K) • (rootSystem H).root γ)) → P,
      ∀ lam : H →ₗ[K] K, (lam+Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      ((raisingMatrix H Δ (-((r : K) • (rootSystem H).root γ))).map
        (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0 ∧
      negativeFamily H Δ _ p lam-generatorWord (v.map (Center.negativeSimple H Δ)) ∈
        wordFiltration (negativeRootBasis H Δ) (v.length-1) := by
  obtain ⟨w,hw,hwroot,p,hp⟩ := exists_normalized_root_family H Δ γ hγ r hr
  have hperm := simpleWord_perm_of_sum_eq H Δ w v (hwroot.trans hvroot.symm)
  have hlen := hperm.length_eq
  have hv : 0 < v.length := by omega
  refine ⟨hv,p,?_⟩
  intro lam hlam
  refine ⟨(hp lam hlam).1,?_⟩
  have hn := (hp lam hlam).2
  rw [hlen] at hn
  have hd := generatorWord_perm_sub_filtration (negativeRootBasis H Δ)
    (hperm.map (Center.negativeSimple H Δ)) (v.length-1) (by simp only [List.length_map]; omega)
  simpa only [sub_add_sub_cancel] using (wordFiltration (negativeRootBasis H Δ) (v.length-1)).add_mem hn hd

/-- Ambient Cartan homogeneity is the actual Cartan weight equation inside the lower Borel. -/
theorem lowerBorel_weight_of_ambient (theta : UB) (ν : H →ₗ[K] K)
    (hw : ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta⁆ =
      ν h • envelopingMap (bNeg H Δ).incl theta) :
    ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (cartanToLowerBorel H Δ h),theta⁆ = ν h • theta := by
  intro h
  apply lowerBorelEnveloping_injective H Δ
  simp only [Ring.lie_def,map_sub,map_mul,map_smul,envelopingMap_iota]
  change ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta⁆ = _
  exact hw h

/-- The normalized uniform element exists for any chosen order of the prescribed simple-root
monomial; its leading term is that exact genuine monomial with coefficient one. -/
theorem exists_normalized_shapovalov_element_prescribed_word (γ : H.root) (hγ : Δ.IsPos γ)
    (r : ℕ) (hr : 0 < r) (v : List Δ.support)
    (hvroot : (v.map (G).baseSupp).sum = (r : K) • (rootSystem H).root γ) :
    ∃ (p : RaisingWords H Δ (-((r : K) • (rootSystem H).root γ)) → P) (theta : UB),
      0 < v.length ∧ (v.length : ℤ) = (r : ℤ)*Δ.height γ ∧
      theta = normalizedLowerBorelLift H Δ (-((r : K) • (rootSystem H).root γ)) p
        (generatorWord (v.map (Center.negativeSimple H Δ))) (v.length-1) ∧
      (∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h : L),envelopingMap (bNeg H Δ).incl theta⁆ =
        (-((r : K) • (rootSystem H).root γ)) h • envelopingMap (bNeg H Δ).incl theta) ∧
      (∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (cartanToLowerBorel H Δ h),theta⁆ =
        (-((r : K) • (rootSystem H).root γ)) h • theta) ∧
      (∀ x : nPos H Δ, ⁅UniversalEnvelopingAlgebra.ι K (x : L),envelopingMap (bNeg H Δ).incl theta⁆ ∈
        rootWallIdeal H Δ γ r) := by
  obtain ⟨hv,p,hp⟩ := exists_normalized_root_family_prescribed_word H Δ γ hγ r hr v hvroot
  let M : UN := generatorWord (v.map (Center.negativeSimple H Δ))
  have hM : M ∈ negativeWeightFiber H Δ (-((r : K) • (rootSystem H).root γ)) := by
    simpa only [hvroot] using simpleGeneratorWord_mem_fiber H Δ v
  refine ⟨p,normalizedLowerBorelLift H Δ _ p M (v.length-1),hv,
    simpleWord_length_eq_root_height H Δ γ r v hvroot,rfl,?_,?_,?_⟩
  · exact normalizedLowerBorelLift_commutator H Δ _ p M hM (v.length-1)
  · exact lowerBorel_weight_of_ambient H Δ _ _
      (normalizedLowerBorelLift_commutator H Δ _ p M hM (v.length-1))
  · intro x
    apply mem_rootWallIdeal_of_vanish H Δ
    intro lam hlam
    rw [Ring.lie_def,sub_smul,mul_smul,mul_smul,HighestWeightQuotient.positive_generator,
      smul_zero,sub_zero]
    exact normalizedLowerBorelLift_positive H Δ _ p v hv hM lam (hp lam hlam).1 (hp lam hlam).2 x

end BGG.Verma
