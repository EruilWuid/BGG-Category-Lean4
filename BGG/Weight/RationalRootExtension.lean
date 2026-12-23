import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Tactic

/-! An explicit scalar extension of rational root pairings to real coordinates. -/
noncomputable section
namespace BGG.Weight.RationalRootExtension
open Module
open scoped BigOperators
variable {ι I M N : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  (b : Basis I ℚ M)
local notation "E" => I → ℝ

/-- Rational basis coordinates, faithfully embedded in real coordinate space. -/
def coordinates : M →ₗ[ℚ] E where
  toFun x i := (b.repr x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' q x := by ext i; simp [Algebra.smul_def]

/-- Coordinate realization does not identify distinct rational vectors. -/
theorem coordinates_injective : Function.Injective (coordinates b) := by
  intro x y h
  apply b.repr.injective
  ext i
  have he := congrFun h i
  change (b.repr x i : ℝ) = (b.repr y i : ℝ) at he
  exact_mod_cast he

/-- Extend a rational functional by its values on the chosen basis. -/
def functional (f : Module.Dual ℚ M) : Module.Dual ℝ E :=
  (Pi.basisFun ℝ I).constr ℝ (fun i => (f (b i) : ℝ))

@[simp] theorem functional_basis (f : Module.Dual ℚ M) (i : I) :
    functional b f (Pi.basisFun ℝ I i) = (f (b i) : ℝ) := by
  exact (Pi.basisFun ℝ I).constr_basis ℝ _ i

/-- Extension of functionals is rational-linear. -/
def functionalMap : Module.Dual ℚ M →ₗ[ℚ] Module.Dual ℝ E where
  toFun := functional b
  map_add' f g := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    simp only [LinearMap.add_apply,functional_basis,Rat.cast_add]
  map_smul' q f := by
    apply (Pi.basisFun ℝ I).ext
    intro i
    simp only [LinearMap.smul_apply,functional_basis]
    simp [Algebra.smul_def]

/-- Extended functionals take their original rational values on rational vectors. -/
theorem functional_coordinates (f : Module.Dual ℚ M) (x : M) :
    functional b f (coordinates b x) = (f x : ℝ) := by
  have hx := b.sum_repr x
  have he := congrArg f hx
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [functional,Basis.constr_apply_fintype]
  simpa [coordinates,Basis.equivFun_apply,smul_eq_mul,map_sum] using
    congrArg (fun q : ℚ => (q : ℝ)) he

/-- Distinct rational functionals remain distinct after extension. -/
theorem functionalMap_injective : Function.Injective (functionalMap b) := by
  intro f g h
  ext x
  have he := congrArg (fun l : Module.Dual ℝ E => l (coordinates b x)) h
  change functional b f (coordinates b x) = functional b g (coordinates b x) at he
  rw [functional_coordinates,functional_coordinates] at he
  exact_mod_cast he

/-- The real pairing uses the standard perfect evaluation pairing with the dual coordinate space. -/
def extend (P : RootPairing ι ℚ M N) : RootPairing ι ℝ E (Module.Dual ℝ E) where
  toLinearMap := Module.Dual.eval ℝ E
  root := ⟨fun i => coordinates b (P.root i), (coordinates_injective b).comp P.root.injective⟩
  coroot := ⟨fun i => functionalMap b (P.toLinearMap.flip (P.coroot i)),
    (functionalMap_injective b).comp (P.flip.toPerfPair.injective.comp P.coroot.injective)⟩
  root_coroot_two i := by
    change functional b (P.toLinearMap.flip (P.coroot i)) (coordinates b (P.root i)) = 2
    rw [functional_coordinates]
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (P.root_coroot_two i)
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    change coordinates b (P.root j) -
      functional b (P.toLinearMap.flip (P.coroot i)) (coordinates b (P.root j)) •
        coordinates b (P.root i) = coordinates b (P.root (P.reflectionPerm i j))
    rw [functional_coordinates]
    ext k
    have he := congrArg (fun x : M => b.repr x k) (P.reflectionPerm_root i j)
    simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at he
    change (b.repr (P.root j) k : ℝ) -
      (P.toLinearMap (P.root j) (P.coroot i) : ℝ) * (b.repr (P.root i) k : ℝ) =
        (b.repr (P.root (P.reflectionPerm i j)) k : ℝ)
    exact_mod_cast he
  reflectionPerm_coroot i j := by
    apply (Pi.basisFun ℝ I).ext
    intro k
    change functional b (P.toLinearMap.flip (P.coroot j)) (Pi.basisFun ℝ I k) -
      functional b (P.toLinearMap.flip (P.coroot j)) (coordinates b (P.root i)) *
        functional b (P.toLinearMap.flip (P.coroot i)) (Pi.basisFun ℝ I k) =
      functional b (P.toLinearMap.flip (P.coroot (P.reflectionPerm i j))) (Pi.basisFun ℝ I k)
    rw [functional_basis,functional_coordinates,functional_basis,functional_basis]
    have he := congrArg (fun y : N => P.toLinearMap (b k) y) (P.reflectionPerm_coroot i j)
    simp only [map_sub,map_smul,smul_eq_mul] at he
    exact_mod_cast he

/-- The Cartan entries are exactly the rational Cartan entries viewed in the reals. -/
theorem extend_pairing (P : RootPairing ι ℚ M N) (i j : ι) :
    (extend b P).pairing i j = (P.pairing i j : ℝ) :=
  functional_coordinates b (P.toLinearMap.flip (P.coroot j)) (P.root i)

end BGG.Weight.RationalRootExtension
