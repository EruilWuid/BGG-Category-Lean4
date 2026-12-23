import BGG.CategoryO.FiniteWeights
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite-dimensional morphism spaces in category O. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- All possible images of one vector under morphisms to N. -/
def homEvaluationRange (m : M) : Submodule K N :=
  Submodule.span K (Set.range fun f : M →ₗ[UniversalEnvelopingAlgebra K L] N => f m)

def homEvaluation (s : Finset M) :
    (M →ₗ[UniversalEnvelopingAlgebra K L] N) →ₗ[K]
      ((i : s) → homEvaluationRange (K:=K) (L:=L) (N:=N) i.val) where
  toFun f i := ⟨f i.val, Submodule.subset_span (Set.mem_range_self f)⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

theorem homEvaluation_injective (s : Finset M)
    (hs : Submodule.span (UniversalEnvelopingAlgebra K L) (s : Set M) = ⊤) :
    Function.Injective (homEvaluation (K:=K) (L:=L) (N:=N) s) := by
  intro f g he
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span (UniversalEnvelopingAlgebra K L) (s : Set M) := by
    rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact congrArg Subtype.val (congrFun he ⟨x,hx⟩)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul u x _ hx => simp only [map_smul, hx]

variable [CharZero K] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Weight preservation confines the images of any vector to a finite-dimensional subspace. -/
theorem homEvaluationRange_finite (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N) (m : M) :
    Module.Finite K (homEvaluationRange (K:=K) (L:=L) (N:=N) m) := by
  classical
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI (χ : H →ₗ[K] K) : Module.Finite K (LieModule.weightSpace N χ) := hN.weightSpace_finite H Δ χ
  have hm : m ∈ ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace M χ : Submodule K M) := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hM.2.1]
    trivial
  obtain ⟨a,ha,hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hm
  let W : Submodule K N := a.support.sup fun χ => (LieModule.weightSpace N χ).toSubmodule
  have hle : homEvaluationRange (K:=K) (L:=L) (N:=N) m ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    have hs : ∑ χ ∈ a.support, a χ = m := hsum
    change f m ∈ W
    rw [← hs, map_sum]
    apply Submodule.sum_mem
    intro χ hχ
    apply (Finset.le_sup (f := fun ψ : H →ₗ[K] K => (LieModule.weightSpace N ψ).toSubmodule)
      (b:=χ) (s:=a.support) hχ)
    apply (LieModule.mem_weightSpace _ _).mpr
    intro h
    have hx := (LieModule.mem_weightSpace _ _).mp (ha χ) h
    change UniversalEnvelopingAlgebra.ι K (h:L) • f (a χ) = χ h • f (a χ)
    rw [← f.map_smul, show UniversalEnvelopingAlgebra.ι K (h:L) • a χ = χ h • a χ from hx]
    exact (f.restrictScalars K).map_smul _ _
  letI : Module.Finite K W := inferInstance
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Morphism spaces between arbitrary O objects are finite dimensional. -/
theorem IsInCategoryO.hom_finite (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N) :
    Module.Finite K (M →ₗ[UniversalEnvelopingAlgebra K L] N) := by
  classical
  let : Module.Finite (UniversalEnvelopingAlgebra K L) M := hM.1
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=UniversalEnvelopingAlgebra K L) (M:=M)
  letI (i : s) : Module.Finite K (homEvaluationRange (K:=K) (L:=L) (N:=N) i.val) :=
    homEvaluationRange_finite H Δ hM hN i.val
  exact Module.Finite.of_injective (homEvaluation (K:=K) (L:=L) (N:=N) s)
    (homEvaluation_injective s hs)

end BGG

