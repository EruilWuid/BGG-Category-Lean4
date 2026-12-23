import BGG.Lie.CartanRelativeCohomology
import BGG.Weight.FiniteBasis

/-! Evaluation of actual relative cochains on a finite exterior weight basis. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "I[" n "]" => Fin (Module.finrank K (⋀[K]^n (Space H)))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

include Δ in
/-- The actual Cartan quotient exterior power has a finite basis of ordinary weight vectors. -/
theorem exists_exterior_weightBasis (n : ℕ) :
    ∃ (b : Basis I[n] K Q[n]) (χ : I[n] → H →ₗ[K] K),
      ∀ i h, ⁅h,b i⁆ = χ i h • b i := by
  letI : Module.Finite K (Space H) := Module.Finite.of_surjective (quotientMap H).toLinearMap
    (LieSubmodule.Quotient.surjective_mk' H.toLieSubmodule)
  exact (exterior_weightSemisimple H Δ n).exists_fin_weightBasis

/-- Fix a homogeneous basis of the actual exterior quotient. -/
def exteriorBasis (n : ℕ) : Basis I[n] K Q[n] := (exists_exterior_weightBasis H Δ n).choose

/-- Its actual Cartan weights. -/
def exteriorWeight (n : ℕ) : I[n] → H →ₗ[K] K :=
  (exists_exterior_weightBasis H Δ n).choose_spec.choose

theorem exteriorBasis_weight (n : ℕ) (i : I[n]) (h : H) :
    ⁅h,exteriorBasis H Δ n i⁆ = exteriorWeight H Δ n i h • exteriorBasis H Δ n i :=
  (exists_exterior_weightBasis H Δ n).choose_spec.choose_spec i h

/-- Evaluate on a selected exterior basis vector. Its value has the same ordinary weight. -/
def basisEvaluate (n : ℕ) (M : ModuleCat.{u} U)
    (f : RelativeCochains (M := M) H n) (i : I[n]) :
    LieModule.weightSpace M (exteriorWeight H Δ n i) :=
  ⟨f (exteriorBasis H Δ n i),by
    rw [LieModule.mem_weightSpace]
    intro h
    rw [← f.map_lie,exteriorBasis_weight,map_smul]⟩

/-- A Cartan-equivariant cochain is equivalent to the family of its actual weight-valued basis values. -/
def basisEvaluationEquiv (n : ℕ) (M : ModuleCat.{u} U) :
    RelativeCochains (M := M) H n ≃ₗ[K]
      ((i : I[n]) → LieModule.weightSpace M (exteriorWeight H Δ n i)) := by
  let b := exteriorBasis H Δ n
  let χ := exteriorWeight H Δ n
  let F : RelativeCochains (M := M) H n →ₗ[K] ((i : I[n]) → LieModule.weightSpace M (χ i)) :=
    { toFun := basisEvaluate H Δ n M
      map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g hf
    have h : f.toLinearMap = g.toLinearMap := by
      apply b.ext
      intro i
      exact congrArg (fun a : (i : I[n]) → LieModule.weightSpace M (χ i) => (a i).val) hf
    apply LieModuleHom.ext
    exact LinearMap.congr_fun h
  · intro v
    let g := b.constr K (fun i => (v i).val)
    have hb (i : I[n]) : g (b i) = (v i).val := b.constr_basis K _ i
    let w : RelativeCochains (M := M) H n :=
      { __ := g
        map_lie' := by
          intro h x
          let a := LieModule.toEnd K H Q[n] h
          let c := LieModule.toEnd K H M h
          have hc : g.comp a = c.comp g := by
            apply b.ext
            intro i
            change g ⁅h,b i⁆ = ⁅h,g (b i)⁆
            rw [show ⁅h,b i⁆ = χ i h • b i from exteriorBasis_weight H Δ n i h,map_smul,hb]
            exact ((LieModule.mem_weightSpace _ _).mp (v i).property h).symm
          exact LinearMap.congr_fun hc x }
    refine ⟨w,funext fun i => Subtype.ext ?_⟩
    exact hb i

theorem basisEvaluationEquiv_apply (n : ℕ) (M : ModuleCat.{u} U)
    (f : RelativeCochains (M := M) H n) (i : I[n]) :
    (basisEvaluationEquiv H Δ n M f i).val = f (exteriorBasis H Δ n i) := rfl

end BGG.Lie.CartanQuotient

