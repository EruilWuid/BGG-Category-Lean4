import BGG.Lie.CEFreeCochains
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! Ordinary Chevalley--Eilenberg cocycles represent classes in the actual enveloping Ext. -/
noncomputable section
namespace BGG.CEFreeExt
open CategoryTheory CategoryTheory.Abelian CEAugmentation CEFreeCochains
open scoped TensorProduct

universe u
variable {K L M : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] freeTrivialModule
local instance envelopingHasExt : HasExt.{u} (ModuleCat.{u} U) :=
  hasExt_of_enoughProjectives.{u} _

def cochainHom (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) :
    (freeChainComplex (K := K) (L := L)).X n ⟶ ModuleCat.of U M :=
  ModuleCat.ofHom (extend f)

theorem cochainHom_bijective (n : ℕ) :
    Function.Bijective (cochainHom (K := K) (L := L) (M := M) n) := by
  constructor
  · intro f g h
    exact (cochainEquiv n).symm.injective (congrArg ModuleCat.Hom.hom h)
  · intro f
    refine ⟨cochainEquiv n f.hom, ModuleCat.hom_ext ?_⟩
    exact (cochainEquiv n).symm_apply_apply f.hom

theorem cochainHom_zero (n : ℕ) : cochainHom (K := K) (L := L) (M := M) n 0 = 0 := by
  apply ModuleCat.hom_ext
  exact (cochainEquiv n).symm.map_zero

theorem cochainHom_d (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) :
    (freeChainComplex (K := K) (L := L)).d (n+1) n ≫ cochainHom n f =
      cochainHom (n+1) (differential n f) := by
  rw [freeChainComplex_d]
  apply ModuleCat.hom_ext
  exact (extend_differential n f).symm

variable {m : ℕ} (b : Module.Basis (Fin m) K L)

theorem closed_morphism (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) (hf : differential n f = 0) :
    (freeProjectiveResolution b).complex.d (n+1) n ≫ cochainHom n f = 0 := by
  change (freeChainComplex (K := K) (L := L)).d (n+1) n ≫ cochainHom n f = _
  rw [cochainHom_d, hf, cochainHom_zero] <;> rfl

/-- Use the actual free Chevalley--Eilenberg projective resolution to represent an Ext class. -/
def classOf (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] M) (hf : differential n f = 0) :
    Ext (ModuleCat.of U K) (ModuleCat.of U M) n :=
  (freeProjectiveResolution b).extMk (cochainHom n f) (n+1) rfl
    (closed_morphism b n f hf)

theorem classOf_surjective (n : ℕ) (x : Ext (ModuleCat.of U K) (ModuleCat.of U M) n) :
    ∃ f : (⋀[K]^n L) →ₗ[K] M, ∃ hf : differential n f = 0, classOf b n f hf = x := by
  obtain ⟨g, hg, he⟩ := (freeProjectiveResolution b).extMk_surjective x (n+1) rfl
  obtain ⟨f, rfl⟩ := (cochainHom_bijective (K := K) (L := L) (M := M) n).2 g
  have hh : (freeChainComplex (K := K) (L := L)).d (n+1) n ≫ cochainHom n f = 0 := hg
  rw [cochainHom_d, ← cochainHom_zero (K := K) (L := L) (M := M) (n+1)] at hh
  exact ⟨f, (cochainHom_bijective (K := K) (L := L) (M := M) (n+1)).1 hh, he⟩

/-- A positive-degree cocycle is zero in Ext exactly when it is an ordinary CE coboundary. -/
theorem classOf_succ_eq_zero_iff (n : ℕ)
    (f : (⋀[K]^(n+1) L) →ₗ[K] M) (hf : differential (n+1) f = 0) :
    classOf b (n+1) f hf = 0 ↔ ∃ g : (⋀[K]^n L) →ₗ[K] M, differential n g = f := by
  refine ((freeProjectiveResolution b).extMk_eq_zero_iff (cochainHom (n+1) f) (n+2) rfl
    (closed_morphism b (n+1) f hf) n rfl).trans ?_
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨g, rfl⟩ := (cochainHom_bijective (K := K) (L := L) (M := M) n).2 i
    change (freeChainComplex (K := K) (L := L)).d (n+1) n ≫ cochainHom n g =
      cochainHom (n+1) f at hi
    rw [cochainHom_d] at hi
    exact ⟨g, (cochainHom_bijective (K := K) (L := L) (M := M) (n+1)).1 hi⟩
  · rintro ⟨g, rfl⟩
    exact ⟨cochainHom n g, cochainHom_d n g⟩

end BGG.CEFreeExt
