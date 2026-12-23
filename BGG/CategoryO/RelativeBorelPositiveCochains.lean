import BGG.CategoryO.RelativeBorelCEResolution
import BGG.CategoryO.RelativeBorelDualInjective

/-! Compare the relative Borel cochains with ordinary positive nilradical cochains. -/

noncomputable section

namespace BGG.RelativeBorelPositiveCochains

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open CEAugmentation CEFreeCochains CEFreeCohomology CEFreeSignedComparison
open RelativeBorelFreeCE
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "A" n => (U₊ ⊗[K] (⋀[K]^n (nPos H Δ)))
local notation "V" n => (⋀[K]^n (nPos H Δ))
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "Idx" n => Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n
local notation "P" => RelativeBorelDual.positiveRestriction H Δ
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The positive exterior basis is the signed inverse image of the negative exterior basis. -/
def positiveBasis (n : ℕ) : Module.Basis (Idx n) K (V n) :=
  ((negativeRootBasis H Δ).exteriorPower n).map (exteriorEquiv H Δ n).symm

/-- Turn a relative Borel map into an ordinary equivariant positive cochain before evaluation. -/
def asPositive (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) : (A n) →ₗ[U₊] (P).obj X.obj := by
  let e := termEquiv H Δ n
  let s := scalarEquiv H Δ μ n
  let t := RelativeBorelDual.positiveScalars H Δ X.obj
  let F := t.symm.toLinearMap.comp
    ((f.hom.hom.restrictScalars K).comp (s.symm.toLinearMap.comp e.toLinearMap))
  apply envelopingMapOfIota F
  intro x z
  have he : s.symm (e (UniversalEnvelopingAlgebra.ι K x • z)) =
      UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • s.symm (e z) := by
    apply s.injective
    rw [s.apply_symm_apply,scalarEquiv_positive,s.apply_symm_apply,termEquiv_smul,PBW.envelopingMap_iota]
    rfl
  apply t.injective
  change t (t.symm (f.hom.hom (s.symm (e (UniversalEnvelopingAlgebra.ι K x • z))))) =
    t (UniversalEnvelopingAlgebra.ι K x • t.symm (f.hom.hom (s.symm (e z))))
  rw [t.apply_symm_apply,he,f.hom.hom.map_smul]
  change UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • f.hom.hom (s.symm (e z)) =
    PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) (UniversalEnvelopingAlgebra.ι K x) • f.hom.hom (s.symm (e z))
  rw [PBW.envelopingMap_iota]

/-- Its value on an arbitrary free tensor is the indicated coordinate transport. -/
theorem asPositive_apply (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) (z : A n) :
    asPositive H Δ μ n X f z =
      (RelativeBorelDual.positiveScalars H Δ X.obj).symm
        (f.hom.hom ((scalarEquiv H Δ μ n).symm (termEquiv H Δ n z))) := rfl

/-- Evaluate at the unit to obtain the ordinary cochain on the exterior power. -/
def ordinary (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) :
    (V n) →ₗ[K] (P).obj X.obj :=
  cochainEquiv n (asPositive H Δ μ n X f)

/-- Evaluation of an ordinary image on its positive exterior basis returns the Borel generator value. -/
theorem ordinary_basis (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) (i : Idx n) :
    RelativeBorelDual.positiveScalars H Δ X.obj (ordinary H Δ μ n X f (positiveBasis H Δ n i)) =
      f.hom.hom (generator H Δ μ n i) := by
  let w := ((negativeRootBasis H Δ).exteriorPower n) i
  have he : termEquiv H Δ n ((1 : U₊) ⊗ₜ[K] positiveBasis H Δ n i) =
      (1 : U₋) ⊗ₜ[K] w := by
    change termEquiv H Δ n ((1 : U₊) ⊗ₜ[K] (exteriorEquiv H Δ n).symm w) = _
    rw [termEquiv,TensorProduct.congr_tmul,LinearEquiv.apply_symm_apply]
    change Chevalley.signedEnvelopingEquiv H Δ (1 : U₊) ⊗ₜ[K] w = _
    rw [map_one]
  change RelativeBorelDual.positiveScalars H Δ X.obj
      (asPositive H Δ μ n X f ((1 : U₊) ⊗ₜ[K] positiveBasis H Δ n i)) = _
  rw [asPositive_apply,LinearEquiv.apply_symm_apply,he]
  rfl

/-- The scalar coordinates of a relative boundary are the ordinary negative free boundary. -/
theorem scalarEquiv_boundary (n : ℕ) (z : moduleTerm H Δ μ (n+1)) :
    scalarEquiv H Δ μ n ((boundary H Δ μ n).hom.hom z) =
      freeComplexD (K := K) (L := nNeg H Δ) n (scalarEquiv H Δ μ (n+1) z) :=
  (scalarEquiv H Δ μ n).apply_symm_apply _

/-- The equivariant comparison intertwines precomposition by the actual free boundaries. -/
theorem asPositive_boundary (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) :
    asPositive H Δ μ (n+1) X (boundary H Δ μ n ≫ f) =
      (asPositive H Δ μ n X f).comp (freeBoundaryU n) := by
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply,asPositive_apply,asPositive_apply]
  let s := scalarEquiv H Δ μ n
  let s' := scalarEquiv H Δ μ (n+1)
  have hs : (boundary H Δ μ n).hom.hom (s'.symm (termEquiv H Δ (n+1) z)) =
      s.symm (termEquiv H Δ n (freeBoundaryU n z)) := by
    apply s.injective
    rw [scalarEquiv_boundary,s'.apply_symm_apply,s.apply_symm_apply]
    exact (termEquiv_boundary H Δ n z).symm
  exact congrArg (fun w => (RelativeBorelDual.positiveScalars H Δ X.obj).symm (f.hom.hom w)) hs

/-- The ordinary CE coboundary is the image of the relative Borel cochain differential. -/
theorem ordinary_boundary (n : ℕ) (X : W) (f : term H Δ μ n ⟶ X) :
    ordinary H Δ μ (n+1) X (boundary H Δ μ n ≫ f) =
      coboundary n (ordinary H Δ μ n X f) := by
  change cochainEquiv (n+1) (asPositive H Δ μ (n+1) X (boundary H Δ μ n ≫ f)) =
    cochainEquiv (n+1) (((cochainEquiv n).symm (cochainEquiv n (asPositive H Δ μ n X f))).comp (freeBoundaryU n))
  rw [asPositive_boundary,LinearEquiv.symm_apply_apply]

/-- A relative cochain restricts to an ordinary cochain whose values lie in the prescribed weight fibers. -/
def weighted (n : ℕ) (X : W) : Submodule K ((V n) →ₗ[K] (P).obj X.obj) where
  carrier := {f | ∀ i : Idx n, RelativeBorelDual.positiveScalars H Δ X.obj (f (positiveBasis H Δ n i)) ∈
    fiber H Δ μ n X i}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro f g hf hg i
    rw [LinearMap.add_apply,map_add]
    exact (fiber H Δ μ n X i).add_mem (hf i) (hg i)
  smul_mem' := by
    intro r f hf i
    rw [LinearMap.smul_apply,map_smul]
    exact (fiber H Δ μ n X i).smul_mem r (hf i)

/-- Restriction is a linear equivalence from relative cochains to ordinary cochains in the chosen weight. -/
def ordinaryEquiv (n : ℕ) (X : W) : (term H Δ μ n ⟶ X) ≃ₗ[K] weighted H Δ μ n X := by
  let F : (term H Δ μ n ⟶ X) →ₗ[K] weighted H Δ μ n X :=
    { toFun := fun f => ⟨ordinary H Δ μ n X f,fun i => by
        rw [ordinary_basis]
        exact (evaluate H Δ μ n X f i).property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply (positiveBasis H Δ n).ext
        intro i
        let e := RelativeBorelDual.positiveScalars H Δ X.obj
        apply e.injective
        change e (ordinary H Δ μ n X (f+g) (positiveBasis H Δ n i)) =
          e ((ordinary H Δ μ n X f + ordinary H Δ μ n X g) (positiveBasis H Δ n i))
        rw [ordinary_basis,LinearMap.add_apply,map_add,ordinary_basis,ordinary_basis]
        rfl
      map_smul' := by
        intro a f
        apply Subtype.ext
        apply (positiveBasis H Δ n).ext
        intro i
        let e := RelativeBorelDual.positiveScalars H Δ X.obj
        apply e.injective
        change e (ordinary H Δ μ n X (a • f) (positiveBasis H Δ n i)) =
          e ((a • ordinary H Δ μ n X f) (positiveBasis H Δ n i))
        rw [ordinary_basis,LinearMap.smul_apply,map_smul,ordinary_basis]
        rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    apply hom_ext_of_generators H Δ μ n X
    intro i
    have he := congrArg
      (fun x : weighted H Δ μ n X => RelativeBorelDual.positiveScalars H Δ X.obj (x.val (positiveBasis H Δ n i))) h
    change RelativeBorelDual.positiveScalars H Δ X.obj (ordinary H Δ μ n X f (positiveBasis H Δ n i)) =
      RelativeBorelDual.positiveScalars H Δ X.obj (ordinary H Δ μ n X g (positiveBasis H Δ n i)) at he
    rwa [ordinary_basis,ordinary_basis] at he
  · intro f
    let v (i : Idx n) : fiber H Δ μ n X i :=
      ⟨RelativeBorelDual.positiveScalars H Δ X.obj (f.val (positiveBasis H Δ n i)),f.property i⟩
    refine ⟨fromFiber H Δ μ n X v,?_⟩
    apply Subtype.ext
    apply (positiveBasis H Δ n).ext
    intro i
    let e := RelativeBorelDual.positiveScalars H Δ X.obj
    apply e.injective
    change e (ordinary H Δ μ n X (fromFiber H Δ μ n X v) (positiveBasis H Δ n i)) =
      e (f.val (positiveBasis H Δ n i))
    rw [ordinary_basis,fromFiber_generator]

end BGG.RelativeBorelPositiveCochains
