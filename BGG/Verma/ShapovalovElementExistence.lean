import BGG.Verma.ShapovalovElementFamily
import BGG.Verma.ShapovalovElementRootStep
import Mathlib.Tactic.Module

/-! Root-height construction of normalized polynomial Shapovalov families. -/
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
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "R" => rootSystem H

/-- Exact PBW equality to a genuine homomorphism gives all finite raising equations. -/
theorem negativeFamily_raising_of_hom (ν : H →ₗ[K] K) (p : RaisingWords H Δ ν → P)
    (lam μ η : H →ₗ[K] K) (hη : η = lam) (f : Space H Δ μ →ₗ[U] Space H Δ η)
    (he : negativeFamily H Δ ν p lam = pbwEquiv H Δ η (f (generator H Δ μ))) :
    ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
      (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0 := by
  subst η
  let c := fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)
  have hi : (raisingInput H Δ lam ν c : Space H Δ lam) = f (generator H Δ μ) := by
    apply (pbwEquiv H Δ lam).injective
    exact (negativeFamily_eq_pbwInput H Δ ν p lam).symm.trans he
  have hz (i : Δ.support) : UniversalEnvelopingAlgebra.ι K ((G).e i) •
      (raisingInput H Δ lam ν c : Space H Δ lam) = 0 := by
    rw [hi,← map_smul]
    have hpos : (G).e i ∈ nPos H Δ := LieSubalgebra.subset_lieSpan ⟨i,rfl⟩
    rw [HighestWeightQuotient.positive_generator H (nPos H Δ) μ ⟨_,hpos⟩,map_zero]
  have hk := (raisingMatrix_kernel_iff H Δ lam ν c).mpr hz
  have hcoord : Center.weightCoordinates H Δ lam = (fun j => lam ((G).h' j)) := by
    funext j
    exact congrArg lam (Center.cartanBasis_apply H Δ j)
  simpa only [hcoord,c] using hk

/-- One actual root-height step constructs the new normalized polynomial family,
then extends its properties to the entire target wall. -/
theorem normalized_root_family_reflection (γ : H.root) (hγ : Δ.IsPos γ)
    (i : Δ.support) (hne : γ ≠ i.val) (a r : ℕ) (hr : 0 < r)
    (hroot : (R).root γ = (R).root ((R).reflectionPerm i γ) + (a : K) • (R).root i)
    (hpair : (R).root γ ((G).h' i) = (a : K))
    (v : List Δ.support) (hv : 0 < v.length)
    (p : RaisingWords H Δ (-((r : K) • (R).root ((R).reflectionPerm i γ))) → P)
    (hp : ∀ lam : H →ₗ[K] K,
      (lam+Center.rho H Δ) ((R).coroot ((R).reflectionPerm i γ)) = (r : K) →
      ((raisingMatrix H Δ (-((r : K) • (R).root ((R).reflectionPerm i γ)))).map
        (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0 ∧
      negativeFamily H Δ _ p lam-generatorWord (v.map (Center.negativeSimple H Δ)) ∈
        wordFiltration (negativeRootBasis H Δ) (v.length-1)) :
    ∃ p' : RaisingWords H Δ (-((r : K) • (R).root γ)) → P,
      ∀ lam : H →ₗ[K] K, (lam+Center.rho H Δ) ((R).coroot γ) = (r : K) →
      ((raisingMatrix H Δ (-((r : K) • (R).root γ))).map
        (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p' w)) = 0 ∧
      negativeFamily H Δ _ p' lam-
        generatorWord ((List.replicate (r*a) i ++ v).map (Center.negativeSimple H Δ)) ∈
        wordFiltration (negativeRootBasis H Δ) ((r*a)+v.length-1) := by
  let β := (R).reflectionPerm i γ
  let ν := -((r : K) • (R).root β)
  let ν' := -((r : K) • (R).root γ)
  let d := r*a
  let u : RaisingWords H Δ ν → UN := fun w => orderedMonomialBasis (negativeRootBasis H Δ) w.val
  let p₀ := fun w => Center.simpleDotSubstitution H Δ i (p w)
  let Q : P := -(MvPolynomial.X i+1)
  obtain ⟨k,hdk,hk⟩ := negativeSimple_family_ad_cutoff H Δ i Finset.univ u d
  let p' := reflectedCoefficientFamily H Δ i Finset.univ u p₀ Q k d ν'
  have hν : ν-(d : K) • (G).baseSupp i = ν' := by
    dsimp only [ν,ν',d,β]
    rw [hroot, generatorBasis_baseSupp]
    simp only [Nat.cast_mul, smul_add, mul_smul]
    abel
  have hword : generatorWord ((List.replicate d i ++ v).map (Center.negativeSimple H Δ)) =
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^d *
        generatorWord (v.map (Center.negativeSimple H Δ)) := by
    simp [generatorWord, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
  have hhalf (lam : H →ₗ[K] K) (hlam : (lam+Center.rho H Δ) ((R).coroot γ) = (r : K))
      (hcut : ∃ q : ℕ, k+1 ≤ q ∧ (lam+Center.rho H Δ) ((R).coroot i) = -(q : K)) :
      ((raisingMatrix H Δ ν').map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
        (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p' w)) = 0 ∧
      negativeFamily H Δ ν' p' lam-generatorWord ((List.replicate d i ++ v).map (Center.negativeSimple H Δ)) ∈
        wordFiltration (negativeRootBasis H Δ) (d+v.length-1) := by
    obtain ⟨q,hq,hqval⟩ := hcut
    let μ := Center.simpleDotWeight H Δ i lam
    have hwall := shapovalov_reflected_wall H Δ γ i r lam hlam
    obtain ⟨hpk,hpn⟩ := hp μ hwall
    have hv' : 0 < (v.map (Center.negativeSimple H Δ)).length := by simpa only [List.length_map] using hv
    have hfv : ∀ x ∈ v.map (Center.negativeSimple H Δ), x ≠ 0 := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      intro hz
      exact negativeSimple_iota_ne_zero H Δ j (by rw [hz,map_zero])
    obtain ⟨f,hf,hfam⟩ := exists_hom_of_normalized_family H Δ ν p μ hpk
      (v.map (Center.negativeSimple H Δ)) hfv hv' (by simpa only [List.length_map] using hpn)
    have hqval' : (lam+Center.rho H Δ) ((G).h' i) = -(q : K) := by
      have hc : (R).coroot i = (G).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
      simpa only [hc] using hqval
    obtain ⟨hm,hs⟩ := shapovalov_reflected_parameters H Δ γ i r a q hpair lam hqval'
    have hq' : q = (q-1)+1 := by omega
    have hqn : ((q : K)-1) = ((q-1 : ℕ) : K) := by
      calc
        _ = (((q-1)+1 : ℕ) : K)-1 := by rw [← hq']
        _ = _ := by simp
    have hm' : μ ((G).h' i) = ((q-1 : ℕ) : K) := hm.trans hqn
    have hs' : (μ+ν) ((G).h' i) = (((q-1)+d : ℕ) : K) := by
      dsimp only [ν]
      rw [← sub_eq_add_neg]
      rw [hs, Nat.cast_add, ← hqn]
      simp only [d, Nat.cast_mul]
      ring
    have heval (w : RaisingWords H Δ ν) :
        MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p₀ w) =
          MvPolynomial.aeval (Center.weightCoordinates H Δ μ) (p w) := by
      rw [Center.eval_simpleDotSubstitution]
      have hc : (fun j => Center.weightCoordinates H Δ lam j -
          (Center.weightCoordinates H Δ lam i+1)*((G).A i j : K)) = Center.weightCoordinates H Δ μ := by
        funext j
        simp only [Center.weightCoordinates,Center.cartanBasis_apply]
        exact (Center.simpleDotWeight_apply_coroot H Δ i j lam).symm
      rw [hc]
    have hQ : MvPolynomial.aeval (Center.weightCoordinates H Δ lam) Q = (((q-1)+1 : ℕ) : K) := by
      simp only [Q, map_neg, map_add, MvPolynomial.aeval_X, map_one]
      rw [← hq']
      change -(lam ((Center.cartanBasis H Δ) i)+1) = (q : K)
      rw [Center.cartanBasis_apply]
      simp only [LinearMap.add_apply, Center.rho_coroot] at hqval'
      linear_combination -hqval'
    have hfam' : pbwEquiv H Δ μ (f (generator H Δ (μ+ν))) =
        ∑ j ∈ Finset.univ, MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p₀ j) • u j := by
      rw [hfam]
      simp only [negativeFamily, heval, u]
      rfl
    have hn' : (∑ j ∈ Finset.univ, MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p₀ j) • u j) -
        generatorWord (v.map (Center.negativeSimple H Δ)) ∈
        wordFiltration (negativeRootBasis H Δ) ((v.map (Center.negativeSimple H Δ)).length-1) := by
      simpa only [negativeFamily, heval, u, List.length_map] using hpn
    obtain ⟨g,hg,hgs,hgn⟩ := reflectedCoefficientFamily_actual_normalized H Δ i Finset.univ
      u p₀ Q k d ν hk hdk (Center.weightCoordinates H Δ lam) (q-1) hQ (by omega)
      μ (μ+ν) rfl hm' hs' f hf hfam' (v.map (Center.negativeSimple H Δ)) hv' hn'
    have ht : μ-(((q-1)+1 : ℕ) : K) • (G).baseSupp i = lam := by
      have ht := (shapovalov_reflected_endpoints H Δ γ i r lam hlam).1
      change Center.simpleDotWeight H Δ i μ = lam at ht
      rw [Center.simpleDotWeight,hm'] at ht
      simpa only [Nat.cast_add,Nat.cast_one] using ht
    rw [hν] at hgs hgn
    have hgs' : negativeFamily H Δ ν' p' lam = pbwEquiv H Δ _ (g (generator H Δ _)) := hgs
    refine ⟨negativeFamily_raising_of_hom H Δ ν' p' lam _ _ ht g hgs',?_⟩
    rw [hword]
    simpa only [negativeFamily, p', List.length_map] using hgn
  refine ⟨p',?_⟩
  intro lam hlam
  have hα : Δ.IsPos i.val := Δ.isPos_of_mem_support i.property
  refine ⟨negativeFamily_raising_extend H Δ ν' p' γ i hγ hα hne (r : ℤ) (k+1)
    (fun μ _ hw hc => (hhalf μ (by simpa using hw) hc).1) lam (by simpa using hlam),?_⟩
  exact negativeFamily_normalization_extend H Δ ν' p' _ (d+v.length-1)
    γ i hγ hα hne (r : ℤ) (k+1)
    (fun μ _ hw hc => (hhalf μ (by simpa using hw) hc).2) lam (by simpa using hlam)


/-- Every positive root has a genuinely constructed polynomial singular family with
coefficient-one leading product of actual simple generators.  The list of simple factors
has total root weight r times the requested root. -/
theorem exists_normalized_root_family (γ : H.root) (hγ : Δ.IsPos γ) (r : ℕ) (hr : 0 < r) :
    ∃ v : List Δ.support, 0 < v.length ∧
      (v.map (G).baseSupp).sum = (r : K) • (R).root γ ∧
      ∃ p : RaisingWords H Δ (-((r : K) • (R).root γ)) → P,
        ∀ lam : H →ₗ[K] K, (lam+Center.rho H Δ) ((R).coroot γ) = (r : K) →
        ((raisingMatrix H Δ (-((r : K) • (R).root γ))).map
          (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec
          (fun w => MvPolynomial.aeval (Center.weightCoordinates H Δ lam) (p w)) = 0 ∧
        negativeFamily H Δ _ p lam-generatorWord (v.map (Center.negativeSimple H Δ)) ∈
          wordFiltration (negativeRootBasis H Δ) (v.length-1) := by
  generalize hN : (Δ.height γ).natAbs = N
  induction N using Nat.strong_induction_on generalizing γ with
  | h N ih =>
    by_cases hs : γ ∈ Δ.support
    · let i : Δ.support := ⟨γ,hs⟩
      have hri : (R).root γ = (G).baseSupp i := (generatorBasis_baseSupp H Δ i).symm
      refine ⟨List.replicate r i,by simpa only [List.length_replicate] using hr,?_,?_⟩
      · simp only [List.map_replicate,List.sum_replicate,← Nat.cast_smul_eq_nsmul K,hri]
      · rw [hri]
        refine ⟨simpleRootCoefficientFamily H Δ i r,?_⟩
        intro lam hlam
        have hc : (R).coroot γ = (G).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
        have hl : lam ((G).h' i)+1 = (r : K) := by
          simpa only [hc,LinearMap.add_apply,Center.rho_coroot] using hlam
        refine ⟨simpleRootCoefficientFamily_raising H Δ i r hr lam hl,?_⟩
        rw [simpleRootCoefficientFamily_specialize]
        simp only [List.map_replicate,generatorWord,List.map_replicate,List.prod_replicate,sub_self]
        exact (wordFiltration (negativeRootBasis H Δ) _).zero_mem
    · obtain ⟨i,a,ha,hβ,hheight,hroot,hpair⟩ := shapovalov_root_descent H Δ γ hγ hs
      have hsmall : (Δ.height ((R).reflectionPerm i γ)).natAbs < N := by
        have hγpos : 0 < Δ.height γ := (RootPairing.Base.isPos_iff _).mp hγ
        have hβpos : 0 < Δ.height ((R).reflectionPerm i γ) := (RootPairing.Base.isPos_iff _).mp hβ
        have hnγ := Int.natAbs_of_nonneg hγpos.le
        have hnβ := Int.natAbs_of_nonneg hβpos.le
        omega
      obtain ⟨v,hv,hvroot,p,hp⟩ := ih _ hsmall _ hβ rfl
      have hne : γ ≠ i.val := fun he => hs (he ▸ i.property)
      obtain ⟨p',hp'⟩ := normalized_root_family_reflection H Δ γ hγ i hne a r hr hroot hpair v hv p hp
      refine ⟨List.replicate (r*a) i ++ v,by simp only [List.length_append,List.length_replicate]; omega,?_,p',?_⟩
      · rw [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,hvroot]
        rw [← Nat.cast_smul_eq_nsmul K, generatorBasis_baseSupp, hroot]
        simp only [Nat.cast_mul, smul_add, mul_smul]
        abel
      · intro lam hlam
        simpa only [List.length_append,List.length_replicate] using hp' lam hlam

end BGG.Verma

