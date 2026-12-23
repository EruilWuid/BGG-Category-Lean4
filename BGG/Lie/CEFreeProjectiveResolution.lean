import BGG.Lie.CEFreeAugmented
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
namespace BGG.CEAugmentation
open CategoryTheory
open scoped TensorProduct
universe u
variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
attribute [local instance] freeTrivialModule
local notation "U" => UniversalEnvelopingAlgebra K L

def freeAugmentationChainMap :
    (freeChainComplex (K := K) (L := L)) ⟶
      (ChainComplex.single₀ (ModuleCat U)).obj (ModuleCat.of U K) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom freeAugmentation, by
    rw [freeChainComplex_d]
    apply ModuleCat.hom_ext
    exact freeAugmentation_exact.linearMap_comp_eq_zero⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem freeAugmentation_quasiIso {m : ℕ} (b : Module.Basis (Fin m) K L) :
    QuasiIso (freeAugmentationChainMap (K := K) (L := L)) where
  quasiIsoAt i := by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        simpa [freeAugmentationChainMap, ChainComplex.toSingle₀Equiv, freeChainComplex_d]
          using freeAugmentation_range_ker (K := K) (L := L)
      · rw [ModuleCat.epi_iff_surjective]
        intro y
        obtain ⟨z, hz⟩ := freeAugmentation_surjective (K := K) (L := L) y
        refine ⟨z, ?_⟩
        change freeAugmentation z = y
        exact hz
    | succ i =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      simpa [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', freeChainComplex_d]
        using (BGG.CEFreeExactness.freeBoundaryU_exact b i).linearMap_ker_eq.symm

def freeProjectiveResolution {m : ℕ} (b : Module.Basis (Fin m) K L) :
    ProjectiveResolution (ModuleCat.of U K) where
  complex := freeChainComplex
  projective n := by
    change Projective (ModuleCat.of U (U ⊗[K] (⋀[K]^n L)))
    letI := freeChain_moduleFree (K := K) (L := L) n
    infer_instance
  π := freeAugmentationChainMap
  quasiIso := freeAugmentation_quasiIso b

end BGG.CEAugmentation
