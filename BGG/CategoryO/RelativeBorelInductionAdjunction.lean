import BGG.CategoryO.RelativeBorelInduction
import BGG.Verma.TensorIdentityUniversal
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-! Exact relative induction and restriction, with their actual derived adjunction. -/

noncomputable section

namespace BGG.RelativeBorelInduction

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "W" => RelativeWeightModules.Category K L H
local notation "fᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "F" => induce H Δ
local notation "G" => relativeRestriction H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

/-- Induction is additive on the free generators of each balanced tensor module. -/
instance induce_additive : (F).Additive where
  map_add {X Y} g h := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply Induction.hom_ext
    intro v
    change Induction.tensor (fᵇ) 1 (g.hom.hom v + h.hom.hom v) =
      Induction.tensor (fᵇ) 1 (g.hom.hom v) + Induction.tensor (fᵇ) 1 (h.hom.hom v)
    exact (Induction.unit (fᵇ)).map_add _ _

instance induce_linear : Functor.Linear K (F) where
  map_smul {X Y} g r := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply Induction.hom_ext
    intro v
    change Induction.tensor (fᵇ) 1 ((algebraMap K Uᵇ r) • g.hom.hom v) =
      (algebraMap K U r) • Induction.tensor (fᵇ) 1 (g.hom.hom v)
    rw [← Induction.tensor_balance,one_mul,AlgHom.commutes,Induction.smul_tensor,mul_one]

/-- Restrict an ambient map by evaluating it on the inducing module at unit tensors. -/
def evaluate {X : Wᵇ} {Y : W} (g : (F).obj X ⟶ Y) : X ⟶ (G).obj Y := by
  let e : Y.obj ≃ₗ[K] ((G).obj Y).obj := (restrictionScalars H Δ Y.obj).symm
  let b : X.obj →ₗ[K] ((G).obj Y).obj := e.toLinearMap.comp
    ((g.hom.hom.restrictScalars K).comp (Induction.unit (fᵇ)))
  let k : X.obj →ₗ[Uᵇ] ((G).obj Y).obj :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := by
        intro z v
        change (g.hom.hom (Induction.tensor (fᵇ) 1 (z • v)) : Y.obj) =
          (fᵇ) z • g.hom.hom (Induction.tensor (fᵇ) 1 v)
        rw [← Induction.tensor_balance,one_mul,← g.hom.hom.map_smul,Induction.smul_tensor,mul_one] }
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := X.obj) (Y := ((G).obj Y).obj) k)

theorem evaluate_apply {X : Wᵇ} {Y : W} (g : (F).obj X ⟶ Y) (v : X.obj) :
    (evaluate H Δ g).hom.hom v =
      (show ((G).obj Y).obj from g.hom.hom (Induction.tensor (fᵇ) 1 v)) := rfl

/-- Extend a Borel-linear map by the universal property of the actual induced module. -/
def extend {X : Wᵇ} {Y : W} (g : X ⟶ (G).obj Y) : (F).obj X ⟶ Y := by
  let k := (restrictionScalars H Δ Y.obj).toLinearMap.comp (g.hom.hom.restrictScalars K)
  have hk (z : Uᵇ) (v : X.obj) : k (z • v) = (fᵇ) z • k v := g.hom.hom.map_smul z v
  exact ObjectProperty.homMk (ModuleCat.ofHom (Induction.universal (fᵇ) k hk))

theorem extend_tensor {X : Wᵇ} {Y : W} (g : X ⟶ (G).obj Y) (a : U) (v : X.obj) :
    (extend H Δ g).hom.hom (Induction.tensor (fᵇ) a v) = a • (show Y.obj from g.hom.hom v) :=
  rfl

/-- Ordinary induction-restriction Hom comparison on the actual weight categories. -/
def homEquiv (X : Wᵇ) (Y : W) : ((F).obj X ⟶ Y) ≃ (X ⟶ (G).obj Y) where
  toFun := evaluate H Δ
  invFun := extend H Δ
  left_inv g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply Induction.hom_ext
    intro v
    exact (extend_tensor H Δ (evaluate H Δ g) (1 : U) v).trans (one_smul U _)
  right_inv g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (extend_tensor H Δ g (1 : U) v).trans (one_smul U _)

/-- The two actual weight-category functors are adjoint. -/
def adjunction : (F) ⊣ (G) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv H Δ
    homEquiv_naturality_left_symm := fun g h => by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply Induction.hom_ext
      intro v
      change (extend H Δ (g ≫ h)).hom.hom (Induction.tensor (fᵇ) 1 v) =
        (extend H Δ h).hom.hom (Induction.map (fᵇ) g.hom.hom (Induction.tensor (fᵇ) 1 v))
      rw [Induction.map_tensor,extend_tensor,extend_tensor]
      rfl
    homEquiv_naturality_right := fun g h => by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      rfl }

/-- PBW freeness makes relative weight-category induction exact. -/
theorem induce_exact : PreservesFiniteLimits (F) ∧ PreservesFiniteColimits (F) := by
  let J := RelativeWeightModules.inclusion K L H
  let Jb := RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
  apply ((CategoryTheory.Functor.exact_tfae (F)).out 2 4).mp
  intro S hS
  have hSb := hS.map Jb
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSb
  apply ((S.map (F)).exact_map_iff_of_faithful J).mp
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  exact Induction.borel_map_exact H Δ S.f.hom.hom S.g.hom.hom h

instance induce_preservesFiniteLimits : PreservesFiniteLimits (F) := (induce_exact H Δ).1

instance induce_preservesFiniteColimits : PreservesFiniteColimits (F) := (induce_exact H Δ).2

local instance ambientHasExt : HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K L H) :=
  HasExt.standard _

local instance borelHasExt :
    HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)) :=
  HasExt.standard _

/-- Exact induction and restriction give the actual linear adjunction on relative Ext groups. -/
def extEquiv (X : Wᵇ) (Y : W) (n : ℕ) :
    Ext.{u+1} ((F).obj X) Y n ≃ₗ[K] Ext.{u+1} X ((G).obj Y) n :=
  (adjunction H Δ).extLinearEquiv K

end BGG.RelativeBorelInduction

