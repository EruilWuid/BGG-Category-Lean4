import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

/-! Faithful transfer of rational affine reflection words between characteristic-zero fields. -/
noncomputable section
namespace BGG.Weight.RationalAffine
open Module
open scoped BigOperators
variable {I A V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Apply a rational linear map to each actual coordinate. -/
def mapVector (f : V →ₗ[ℚ] W) (x : I → V) : I → W := fun i => f (x i)

theorem mapVector_injective (f : V →ₗ[ℚ] W) (hf : Function.Injective f) :
    Function.Injective (mapVector (I:=I) f) := by
  intro x y h
  funext i
  exact hf (congrFun h i)

/-- A rational affine rank-one operation on a finite parameter space. -/
def parameterReflection (v₀ : V) (r c : I → ℚ) (n : ℤ) (x : I → V) : I → V :=
  fun i => x i - r i • (∑ j, c j • x j) + ((n : ℚ)*r i) • v₀

/-- Rational linear maps intertwine these actual parameter operations. -/
theorem map_parameterReflection (f : V →ₗ[ℚ] W) (v₀ : V) (r c : I → ℚ)
    (n : ℤ) (x : I → V) :
    mapVector f (parameterReflection v₀ r c n x) =
      parameterReflection (f v₀) r c n (mapVector f x) := by
  ext i
  simp [mapVector,parameterReflection,map_sum]

section Field
variable (K : Type*) [Field K] [CharZero K]

/-- The actual rational coroot row over a characteristic-zero field. -/
def row (c : I → ℚ) : (I → K) →ₗ[K] K :=
  ∑ i, (c i : K) • LinearMap.proj i

@[simp] theorem row_apply (c : I → ℚ) (x : I → K) :
    row K c x = ∑ i, (c i : K)*x i := by
  simp [row,smul_eq_mul]

/-- The rational rank-one reflection formula is a genuine affine map over the field. -/
def scalarReflection (r c : I → ℚ) (n : ℤ) : (I → K) →ᵃ[K] (I → K) :=
  (LinearMap.id - (row K c).smulRight (fun i => (r i : K))).toAffineMap +
    AffineMap.const K (I → K) (fun i => (n : K)*(r i : K))

@[simp] theorem scalarReflection_apply (r c : I → ℚ) (n : ℤ) (x : I → K) (i : I) :
    scalarReflection K r c n x i =
      x i - (∑ j, (c j : K)*x j)*(r i : K) + (n : K)*(r i : K) := by
  simp [scalarReflection,LinearMap.smulRight_apply,smul_eq_mul]

/-- A parameter realization normalized at one intertwines actual field formulas. -/
theorem parameterReflection_intertwine (f : V →ₗ[ℚ] K) (v₀ : V) (hf₀ : f v₀ = 1)
    (r c : I → ℚ) (n : ℤ) (x : I → V) :
    mapVector f (parameterReflection v₀ r c n x) =
      scalarReflection K r c n (mapVector f x) := by
  rw [map_parameterReflection,hf₀]
  ext i
  simp [parameterReflection,mapVector,Algebra.smul_def,mul_comm]

/-- The actual affine map associated to any word of rational coordinate operations. -/
def scalarWord (r c : A → I → ℚ) : List (A × ℤ) → (I → K) →ᵃ[K] (I → K)
  | [] => AffineMap.id K (I → K)
  | a::w => (scalarReflection K (r a.1) (c a.1) a.2).comp (scalarWord r c w)

end Field

/-- The same word evaluated in the actual finite rational parameter module. -/
def parameterWord (v₀ : V) (r c : A → I → ℚ) : List (A × ℤ) → (I → V) → (I → V)
  | [],x => x
  | a::w,x => parameterReflection v₀ (r a.1) (c a.1) a.2 (parameterWord v₀ r c w x)

/-- Normalized rational linear realizations intertwine whole actual affine words. -/
theorem parameterWord_intertwine (K : Type*) [Field K] [CharZero K]
    (f : V →ₗ[ℚ] K) (v₀ : V) (hf₀ : f v₀ = 1) (r c : A → I → ℚ)
    (w : List (A × ℤ)) (x : I → V) :
    mapVector f (parameterWord v₀ r c w x) = scalarWord K r c w (mapVector f x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change mapVector f (parameterReflection v₀ (r a.1) (c a.1) a.2 (parameterWord v₀ r c w x)) =
      scalarReflection K (r a.1) (c a.1) a.2 (scalarWord K r c w (mapVector f x))
    rw [parameterReflection_intertwine K f v₀ hf₀,ih]

/-- Zero and the actual standard basis detect an affine map on a finite coordinate space. -/
theorem affineMap_ext_zero_basis (K : Type*) [Field K] [CharZero K]
    (f g : (I → K) →ᵃ[K] (I → K)) (h₀ : f 0 = g 0)
    (hb : ∀ i, f (Pi.basisFun K I i) = g (Pi.basisFun K I i)) : f=g := by
  apply AffineMap.ext_linear ?_ h₀
  apply (Pi.basisFun K I).ext
  intro i
  have hf := f.linearMap_vsub (Pi.basisFun K I i) 0
  have hg := g.linearMap_vsub (Pi.basisFun K I i) 0
  simp only [vsub_eq_sub,sub_zero] at hf hg
  rw [hf,hg,hb,h₀]

/-- Equality of rational affine words over the reals is faithful over every characteristic-zero field. -/
theorem scalarWord_eq_of_real (K : Type*) [Field K] [CharZero K]
    (r c : A → I → ℚ) (w u : List (A × ℤ))
    (hreal : scalarWord ℝ r c w = scalarWord ℝ r c u) :
    scalarWord K r c w = scalarWord K r c u := by
  classical
  let fr : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  let fk : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hfr : Function.Injective fr := FaithfulSMul.algebraMap_injective ℚ ℝ
  have hp (x : I → ℚ) : parameterWord (1:ℚ) r c w x = parameterWord (1:ℚ) r c u x := by
    apply mapVector_injective fr hfr
    rw [parameterWord_intertwine ℝ fr 1 (by simp [fr]),
      parameterWord_intertwine ℝ fr 1 (by simp [fr])]
    exact congrArg (fun f : (I → ℝ) →ᵃ[ℝ] (I → ℝ) => f (mapVector fr x)) hreal
  have hk (x : I → ℚ) : scalarWord K r c w (mapVector fk x) =
      scalarWord K r c u (mapVector fk x) := by
    calc
      _ = mapVector fk (parameterWord (1:ℚ) r c w x) :=
        (parameterWord_intertwine K fk 1 (by simp [fk]) r c w x).symm
      _ = mapVector fk (parameterWord (1:ℚ) r c u x) := congrArg (mapVector fk) (hp x)
      _ = _ := parameterWord_intertwine K fk 1 (by simp [fk]) r c u x
  apply affineMap_ext_zero_basis K
  · have hm : mapVector fk (0 : I → ℚ) = 0 := by
      funext i
      change fk 0 = 0
      exact fk.map_zero
    simpa only [hm] using hk 0
  · intro i
    have hm : mapVector fk (Pi.basisFun ℚ I i) = Pi.basisFun K I i := by
      funext j
      change fk (Pi.basisFun ℚ I i j) = Pi.basisFun K I i j
      simp [fk,Pi.basisFun_apply,Pi.single_apply]
    simpa only [hm] using hk (Pi.basisFun ℚ I i)

end BGG.Weight.RationalAffine
