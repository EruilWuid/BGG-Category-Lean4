import BGG.Lie.CartanWeightProjectiveCoordinates
import BGG.Lie.CartanRelativeBoundaryFormula

/-! Root PBW coefficient coordinates of the actual relative projective chain. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct DirectSum Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "I[" n "]" => ProjectiveTermIndex H n
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "C[" n "]" => projectiveTerm H Δ n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- Regard a pure root coefficient as acting on the universal relative exterior vector. -/
def fromRootCoordinates (n : ℕ) : (T ⊗[K] Q[n]) →ₗ[K] (C[n]).obj :=
  TensorProduct.lift {
    toFun := fun c => (Algebra.lsmul K K (C[n]).obj (rootMultiplication H Δ c)).comp
      (universalCochain H Δ n).toLinearMap
    map_add' a b := by
      apply LinearMap.ext
      intro v
      change rootMultiplication H Δ (a+b) • universalCochain H Δ n v =
        rootMultiplication H Δ a • universalCochain H Δ n v + rootMultiplication H Δ b • universalCochain H Δ n v
      rw [map_add,add_smul]
    map_smul' a c := by
      apply LinearMap.ext
      intro v
      change rootMultiplication H Δ (a • c) • universalCochain H Δ n v =
        a • (rootMultiplication H Δ c • universalCochain H Δ n v)
      rw [map_smul,smul_assoc] }

theorem fromRootCoordinates_tmul (n : ℕ) (c : T) (v : Q[n]) :
    fromRootCoordinates H Δ n (c ⊗ₜ[K] v) =
      rootMultiplication H Δ c • universalCochain H Δ n v := rfl

/-- Read each actual weight-projective coordinate and put it at the corresponding exterior basis vector. -/
def toRootCoordinates (n : ℕ) : (C[n]).obj →ₗ[K] T ⊗[K] Q[n] :=
  DirectSum.toModule K I[n] (T ⊗[K] Q[n]) (fun i : I[n] =>
    ((TensorProduct.mk K T Q[n]).flip (exteriorBasis H Δ n i.down)).comp
      (weightCoordinates H Δ (exteriorWeight H Δ n i.down)).toLinearMap)

theorem toRootCoordinates_lof (n : ℕ) (i : I[n])
    (v : (weightProjective H Δ (exteriorWeight H Δ n i.down)).obj) :
    toRootCoordinates H Δ n
      ((directSumι H (fun j : I[n] => weightProjective H Δ (exteriorWeight H Δ n j.down)) i).hom.hom v) =
      weightCoordinates H Δ (exteriorWeight H Δ n i.down) v ⊗ₜ[K] exteriorBasis H Δ n i.down := by
  letI : DecidableEq I[n] := Classical.decEq _
  let F (j : I[n]) : (weightProjective H Δ (exteriorWeight H Δ n j.down)).obj →ₗ[K] T ⊗[K] Q[n] :=
    ((TensorProduct.mk K T Q[n]).flip (exteriorBasis H Δ n j.down)).comp
      (weightCoordinates H Δ (exteriorWeight H Δ n j.down)).toLinearMap
  change (DirectSum.toModule K I[n] (T ⊗[K] Q[n]) F)
    (DirectSum.lof K I[n] (fun j => ↥(weightProjective H Δ (exteriorWeight H Δ n j.down)).obj) i v) = F i v
  exact DirectSum.toModule_lof K
    (M := fun j : I[n] => ↥(weightProjective H Δ (exteriorWeight H Δ n j.down)).obj) (φ := F) i v

/-- On each exterior basis element, the root action is reconstructed inside its own summand. -/
theorem fromRootCoordinates_basis (n : ℕ) (c : T) (i : Fin (finrank K Q[n])) :
    fromRootCoordinates H Δ n (c ⊗ₜ[K] exteriorBasis H Δ n i) =
      (directSumι H (fun j : I[n] => weightProjective H Δ (exteriorWeight H Δ n j.down)) (ULift.up i)).hom.hom
        ((weightCoordinates H Δ (exteriorWeight H Δ n i)).symm c) := by
  rw [fromRootCoordinates_tmul,universalCochain_on_basis]
  let X (j : I[n]) := weightProjective H Δ (exteriorWeight H Δ n j.down)
  let e := weightCoordinates H Δ (exteriorWeight H Δ n i)
  let k := (directSumι H X (ULift.up i)).hom.hom
  change rootMultiplication H Δ c • k (weightGenerator H Δ (exteriorWeight H Δ n i)) = k (e.symm c)
  rw [← k.map_smul]
  apply congrArg k
  apply e.injective
  exact (weightCoordinates_root_generator H Δ (exteriorWeight H Δ n i) c).trans (e.apply_symm_apply c).symm

/-- The actual chain term is linearly the root coefficient tensored with the ordinary exterior quotient. -/
def chainRootCoordinates (n : ℕ) : (C[n]).obj ≃ₗ[K] T ⊗[K] Q[n] := by
  let X (i : I[n]) := weightProjective H Δ (exteriorWeight H Δ n i.down)
  refine LinearEquiv.ofLinearMap (toRootCoordinates H Δ n) (fromRootCoordinates H Δ n) ?_ ?_
  · apply TensorProduct.ext'
    intro c v
    let V := TensorProduct.mk K T Q[n] c
    have h : ((toRootCoordinates H Δ n).comp (fromRootCoordinates H Δ n)).comp V = V := by
      apply (exteriorBasis H Δ n).ext
      intro i
      change toRootCoordinates H Δ n (fromRootCoordinates H Δ n (c ⊗ₜ[K] exteriorBasis H Δ n i)) =
        c ⊗ₜ[K] exteriorBasis H Δ n i
      rw [fromRootCoordinates_basis,toRootCoordinates_lof,LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun h v
  · letI : DecidableEq I[n] := Classical.decEq _
    apply DirectSum.linearMap_ext
    rintro ⟨i⟩
    apply LinearMap.ext
    intro z
    change fromRootCoordinates H Δ n (toRootCoordinates H Δ n
      ((directSumι H X (ULift.up i)).hom.hom z)) = (directSumι H X (ULift.up i)).hom.hom z
    rw [toRootCoordinates_lof,fromRootCoordinates_basis,LinearEquiv.symm_apply_apply]

end BGG.Lie.CartanQuotient

