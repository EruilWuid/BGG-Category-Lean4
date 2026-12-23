import BGG.Examples.Sl3.Bruhat
import BGG.Verma.RankTwoShapovalov
import BGG.Verma.RankTwoPBW
import BGG.Examples.Sl3.Partition

/-! The actual A2 Gram matrix in Humphreys 5.8. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] Verma.lieRingModule Verma.lieModule

/-- The two actual simple-root indices are distinct. -/
theorem simpleIndex_ne : simpleIndex 0 ≠ simpleIndex 1 := by
  intro he
  exact simpleRoots_ne (congrArg Subtype.val he)

/-- Canonical coroots of the chosen Chevalley triples are the concrete Cartan matrices. -/
theorem generator_simple_h (i : Fin 2) :
    (generatorBasis cartan standardBase).h' (simpleIndex i) = simpleCoroot i := by
  apply Subtype.ext
  rw [show (((generatorBasis cartan standardBase).h' (simpleIndex i) : cartan) : Algebra) =
      (generatorBasis cartan standardBase).h (simpleIndex i) from rfl,
    generatorBasis_h]
  have he : (LieAlgebra.IsKilling.rootSystem cartan).coroot (simpleIndex i) = simpleCoroot i := by
    fin_cases i <;>
      simp [simpleIndex, rootSystem_coroot_apply, coroot_matrixRoot, simpleCoroot_eq]
  exact congrArg Subtype.val he

/-- The actual simple-root functionals agree with the displayed matrix roots. -/
theorem generator_simple_root (i : Fin 2) :
    (generatorBasis cartan standardBase).baseSupp (simpleIndex i) = simpleRoot i := by
  rw [generatorBasis_baseSupp]
  fin_cases i <;> simp [simpleIndex, simpleRoot] <;> rfl

/-- The off-diagonal Cartan entries are both minus one. -/
theorem generator_simple_cartan (i j : Fin 2) (hij : i ≠ j) :
    (generatorBasis cartan standardBase).baseSupp (simpleIndex i)
      ((generatorBasis cartan standardBase).h' (simpleIndex j)) = -1 := by
  rw [generator_simple_root, generator_simple_h, simpleRoot_simpleCoroot, if_neg hij]

/-- The actual two-vector Gram matrix at every highest weight. -/
theorem actual_shapovalov_matrix (μ : cartan →ₗ[ℂ] ℂ) :
    Verma.rankTwoGram cartan standardBase μ (simpleIndex 0) (simpleIndex 1) =
      !![(μ (simpleCoroot 0)+1)*μ (simpleCoroot 1), -μ (simpleCoroot 1);
        -μ (simpleCoroot 1), μ (simpleCoroot 0)+μ (simpleCoroot 1)] := by
  rw [Verma.rankTwoGram_eq cartan standardBase μ (simpleIndex 0) (simpleIndex 1)
    simpleIndex_ne (generator_simple_cartan 1 0 (by decide))
    (generator_simple_cartan 0 1 (by decide)), generator_simple_h, generator_simple_h]

/-- Its determinant has exactly the three rank-two root-wall factors. -/
theorem actual_shapovalov_determinant (μ : cartan →ₗ[ℂ] ℂ) :
    (Verma.rankTwoGram cartan standardBase μ (simpleIndex 0) (simpleIndex 1)).det =
      μ (simpleCoroot 0)*μ (simpleCoroot 1)*
        (μ (simpleCoroot 0)+μ (simpleCoroot 1)+1) := by
  rw [Verma.rankTwoGram_det cartan standardBase μ (simpleIndex 0) (simpleIndex 1)
    simpleIndex_ne (generator_simple_cartan 1 0 (by decide))
    (generator_simple_cartan 0 1 (by decide)), generator_simple_h, generator_simple_h]

/-- Both displayed actual vectors belong to the weight space in the book's example. -/
theorem actual_rankTwo_weight (μ : cartan →ₗ[ℂ] ℂ) (r : Fin 2) :
    Verma.rankTwoFamily cartan standardBase μ (simpleIndex 0) (simpleIndex 1) r ∈
      LieModule.weightSpace (Verma.Space cartan standardBase μ) (μ + negativeSimpleWeight 1 1) := by
  have he : μ - (generatorBasis cartan standardBase).baseSupp (simpleIndex 0) -
      (generatorBasis cartan standardBase).baseSupp (simpleIndex 1) =
        μ + negativeSimpleWeight 1 1 := by
    rw [generator_simple_root,generator_simple_root]
    simp only [negativeSimpleWeight,Nat.cast_one,one_smul,simpleRoot]
    norm_num
    abel
  apply (LieModule.mem_weightSpace _ _).mpr
  intro h
  fin_cases r
  · change ⁅h,Verma.rankTwoFirst cartan standardBase μ (simpleIndex 0) (simpleIndex 1)⁆ = _
    rw [Verma.rankTwoFirst_weight,he]
    rfl
  · change ⁅h,Verma.rankTwoSecond cartan standardBase μ (simpleIndex 0) (simpleIndex 1)⁆ = _
    rw [Verma.rankTwoSecond_weight,he]
    rfl

/-- The same vectors regarded as vectors of the genuine two-dimensional weight space. -/
def actualWeightFamily (μ : cartan →ₗ[ℂ] ℂ) : Fin 2 →
    LieModule.weightSpace (Verma.Space cartan standardBase μ) (μ + negativeSimpleWeight 1 1) :=
  fun r => ⟨Verma.rankTwoFamily cartan standardBase μ (simpleIndex 0) (simpleIndex 1) r,
    actual_rankTwo_weight μ r⟩

/-- Independence holds inside the actual weight space for every highest weight. -/
theorem actualWeightFamily_independent (μ : cartan →ₗ[ℂ] ℂ) :
    LinearIndependent ℂ (actualWeightFamily μ) := by
  have hi := Verma.rankTwoFamily_independent cartan standardBase μ (simpleIndex 0) (simpleIndex 1)
    simpleIndex_ne (generator_simple_cartan 1 0 (by decide))
    (generator_simple_cartan 0 1 (by decide))
  exact LinearIndependent.of_comp (f := (LieModule.weightSpace
    (Verma.Space cartan standardBase μ) (μ + negativeSimpleWeight 1 1)).toSubmodule.subtype) hi

/-- The book's two vectors form a complete basis, by actual PBW dimension two. -/
def actualWeightBasis (μ : cartan →ₗ[ℂ] ℂ) : Module.Basis (Fin 2) ℂ
    (LieModule.weightSpace (Verma.Space cartan standardBase μ) (μ + negativeSimpleWeight 1 1)) :=
  basisOfLinearIndependentOfCardEqFinrank (actualWeightFamily_independent μ)
    (by simpa [weightCharacter] using (verma_weightCharacter_A2 μ 1 1).symm)

/-- This complete basis evaluates to the two displayed actual vectors. -/
theorem actualWeightBasis_apply (μ : cartan →ₗ[ℂ] ℂ) (r : Fin 2) :
    ((actualWeightBasis μ r : LieModule.weightSpace (Verma.Space cartan standardBase μ)
      (μ + negativeSimpleWeight 1 1)) : Verma.Space cartan standardBase μ) =
      Verma.rankTwoFamily cartan standardBase μ (simpleIndex 0) (simpleIndex 1) r := by
  rw [actualWeightBasis,coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- The complete actual basis has precisely the matrix computed in the book. -/
theorem actualWeightBasis_gram (μ : cartan →ₗ[ℂ] ℂ) (r s : Fin 2) :
    Verma.shapovalovBilin cartan standardBase μ (actualWeightBasis μ r).val
      (actualWeightBasis μ s).val =
      (!![(μ (simpleCoroot 0)+1)*μ (simpleCoroot 1), -μ (simpleCoroot 1);
        -μ (simpleCoroot 1), μ (simpleCoroot 0)+μ (simpleCoroot 1)] : Matrix (Fin 2) (Fin 2) ℂ) r s := by
  rw [actualWeightBasis_apply,actualWeightBasis_apply]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A r s) (actual_shapovalov_matrix μ)

end BGG.Examples.Sl3
