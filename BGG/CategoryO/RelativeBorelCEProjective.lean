import BGG.CategoryO.RelativeBorelCEFiber
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-! Projectivity of the actual free CE terms in the Borel weight category. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "V" n => (⋀[K]^n (nNeg H Δ))
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (RelativeBorel.cartan H Δ)
local notation "Idx" n => Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

/-- A morphism from the free term is determined by its values on the basis generators. -/
theorem hom_ext_of_generators (n : ℕ) (X : W) {f g : term H Δ μ n ⟶ X}
    (h : ∀ i : Idx n, f.hom.hom (generator H Δ μ n i) = g.hom.hom (generator H Δ μ n i)) :
    f = g := by
  let s := scalarEquiv H Δ μ n
  let b := (negativeRootBasis H Δ).exteriorPower n
  let F := (f.hom.hom.restrictScalars K).comp s.symm.toLinearMap
  let G := (g.hom.hom.restrictScalars K).comp s.symm.toLinearMap
  have hFG : F = G := by
    apply TensorProduct.ext'
    intro a v
    let t := TensorProduct.mk K U₋ (V n) a
    have hb : F.comp t = G.comp t := by
      apply b.ext
      intro i
      have ha : s.symm (a ⊗ₜ[K] b i) =
          negativeEnvelopingMap H Δ a • generator H Δ μ n i := by
        apply s.injective
        rw [s.apply_symm_apply,scalarEquiv_negative]
        change a ⊗ₜ[K] b i = a • s (s.symm ((1 : U₋) ⊗ₜ[K] b i))
        rw [s.apply_symm_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      change f.hom.hom (s.symm (a ⊗ₜ[K] b i)) = g.hom.hom (s.symm (a ⊗ₜ[K] b i))
      rw [ha,f.hom.hom.map_smul,g.hom.hom.map_smul,h i]
    exact LinearMap.congr_fun hb v
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz := LinearMap.congr_fun hFG (s z)
  change f.hom.hom (s.symm (s z)) = g.hom.hom (s.symm (s z)) at hz
  rwa [s.symm_apply_apply] at hz

/-- Evaluation on generators is a linear isomorphism onto their target weight spaces. -/
def homFiberEquiv (n : ℕ) (X : W) :
    (term H Δ μ n ⟶ X) ≃ₗ[K] (∀ i : Idx n, fiber H Δ μ n X i) := by
  let F : (term H Δ μ n ⟶ X) →ₗ[K] (∀ i : Idx n, fiber H Δ μ n X i) :=
    { toFun := evaluate H Δ μ n X
      map_add' := by
        intro f g
        funext i
        apply Subtype.ext
        rfl
      map_smul' := by
        intro r f
        funext i
        apply Subtype.ext
        rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    apply hom_ext_of_generators H Δ μ n X
    intro i
    exact congrArg (fun v : ∀ i : Idx n, fiber H Δ μ n X i => (v i).val) h
  · intro v
    refine ⟨fromFiber H Δ μ n X v,?_⟩
    funext i
    apply Subtype.ext
    exact fromFiber_generator H Δ μ n X v i

/-- Weight-space surjectivity allows independent lifts on the generators of the free term. -/
theorem projective_term (n : ℕ) : Projective (term H Δ μ n) where
  factors := by
    intro X Y f p hp
    let I := RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)
    letI : Epi (I.map p) := I.map_epi p
    have hsurj : Function.Surjective p.hom.hom :=
      (ModuleCat.epi_iff_surjective (I.map p)).mp inferInstance
    let r := (envelopingLinearMapToLie p.hom.hom).restrictLie (cartan H Δ)
    have h (i : Idx n) : ∃ x : fiber H Δ μ n X i,
        p.hom.hom x.val = (evaluate H Δ μ n Y f i).val := by
      let generatorWeight := restrictWeight H Δ (μ-Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ n i)
      let y := (evaluate H Δ μ n Y f i).val
      have hy : y ∈ LieModule.weightSpace Y.obj generatorWeight :=
        (evaluate H Δ μ n Y f i).property
      obtain ⟨x,hx,he⟩ := exists_weight_preimage X.property r hsurj generatorWeight hy
      exact ⟨⟨x,hx⟩,he⟩
    choose v hv using h
    refine ⟨fromFiber H Δ μ n X v,?_⟩
    apply hom_ext_of_generators H Δ μ n Y
    intro i
    change p.hom.hom ((fromFiber H Δ μ n X v).hom.hom (generator H Δ μ n i)) =
      f.hom.hom (generator H Δ μ n i)
    rw [fromFiber_generator]
    exact hv i

end BGG.RelativeBorelFreeCE