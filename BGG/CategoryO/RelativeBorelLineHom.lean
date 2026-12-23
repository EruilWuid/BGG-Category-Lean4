import BGG.CategoryO.RelativeBorelLine
import BGG.CategoryO.RelativeBorelCEGenerators
import BGG.CategoryO.VermaExtZeroInvariants

/-! Ordinary Hom comparison for the Verma generator and the relative Borel line. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "O" => BGG.CategoryO K L H (nPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "V" => NativeVermaExtensions.vermaObj H Δ μ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

/-- The unit vector of the bundled one-dimensional line. -/
def lineUnit : lineModule H Δ μ := (lineScalars H Δ μ).symm (1 : K)

/-- A Borel-linear map out of the weight line is determined by the image of its unit. -/
theorem line_hom_ext (X : W) {f g : line H Δ μ ⟶ X}
    (h : f.hom.hom (lineUnit H Δ μ) = g.hom.hom (lineUnit H Δ μ)) : f = g := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let e := lineScalars H Δ μ
  have he : a = e a • lineUnit H Δ μ := by
    apply e.injective
    rw [e.map_smul]
    change e a = e a • e (e.symm 1)
    rw [e.apply_symm_apply,smul_eq_mul,mul_one]
  rw [he,show f.hom.hom (e a • lineUnit H Δ μ) = e a • f.hom.hom (lineUnit H Δ μ)
      from (f.hom.hom.restrictScalars K).map_smul _ _,
    show g.hom.hom (e a • lineUnit H Δ μ) = e a • g.hom.hom (lineUnit H Δ μ)
      from (g.hom.hom.restrictScalars K).map_smul _ _,h]

/-- Include the Borel line at the actual Verma generator. -/
def generatorMap : line H Δ μ ⟶ (fromO H Δ).obj V := by
  let X := (fromO H Δ).obj V
  let v : X.obj := Verma.generator H Δ μ
  let f : lineModule H Δ μ →ₗ[K] X.obj :=
    (LinearMap.toSpanSingleton K X.obj v).comp (lineScalars H Δ μ).toLinearMap
  let g := envelopingMapOfIota f (by
    intro x a
    let e := restrictionScalars H Δ (V).obj
    have hv : UniversalEnvelopingAlgebra.ι K x • v = Verma.borelCharacter H Δ μ x • v := by
      apply e.injective
      rw [e.map_smul]
      change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K x) •
        Verma.generator H Δ μ = Verma.borelCharacter H Δ μ x • Verma.generator H Δ μ
      rw [PBW.envelopingMap_iota]
      exact Verma.borel_generator_relation H Δ μ x
    let r := lineScalars H Δ μ a
    change lineScalars H Δ μ (UniversalEnvelopingAlgebra.ι K x • a) • v =
      UniversalEnvelopingAlgebra.ι K x • (r • v)
    rw [smul_comm (UniversalEnvelopingAlgebra.ι K x),hv]
    have he : lineScalars H Δ μ (UniversalEnvelopingAlgebra.ι K x • a) =
        Verma.borelCharacter H Δ μ x * r := line_iota H Δ μ x a
    rw [he,smul_smul,mul_comm])
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := lineModule H Δ μ) (Y := X.obj) g)

theorem generatorMap_unit :
    (generatorMap H Δ μ).hom.hom (lineUnit H Δ μ) =
      (show ((fromO H Δ).obj V).obj from Verma.generator H Δ μ) := by
  let v : ((fromO H Δ).obj V).obj := Verma.generator H Δ μ
  change lineScalars H Δ μ ((lineScalars H Δ μ).symm 1) • v = v
  rw [LinearEquiv.apply_symm_apply,one_smul]

/-- The value of a relative Borel line map is an actual highest-weight vector. -/
theorem highest_of_line_map (N : CategoryO.{u,u,u} K L H (nPos H Δ))
    (f : line H Δ μ ⟶ (fromO H Δ).obj N) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ
      (restrictionScalars H Δ N.obj (f.hom.hom (lineUnit H Δ μ))) := by
  let s := lineScalars H Δ μ
  let e := restrictionScalars H Δ N.obj
  let c := lineUnit H Δ μ
  let v := f.hom.hom c
  constructor
  · intro x
    let a := UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x)
    have hc : a • c = 0 := by
      apply s.injective
      change s (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x) • c) = 0
      rw [line_iota]
      change Lie.Triangular.borelCharacter (generatorBasis H Δ) μ
        (Lie.Triangular.positiveToBorel (generatorBasis H Δ) x) * (show K from c) = 0
      rw [Lie.Triangular.borelCharacter_positive,zero_mul]
    have h := f.hom.hom.map_smul a c
    rw [hc,map_zero] at h
    have he := congrArg e h.symm
    change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K (BorelFlag.positiveInclusion H Δ x)) • e v = 0 at he
    rw [PBW.envelopingMap_iota] at he
    exact he
  · intro x
    let a := UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ x)
    have hc : a • c = μ x • c := by
      apply s.injective
      rw [s.map_smul]
      change s (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ x) • c) = _
      rw [line_iota]
      change Lie.Triangular.borelCharacter (generatorBasis H Δ) μ
        (Lie.Triangular.cartanToBorel (generatorBasis H Δ) x) * (show K from c) = μ x • s c
      rw [Lie.Triangular.borelCharacter_cartan]
      rfl
    have h := f.hom.hom.map_smul a c
    rw [hc,show f.hom.hom (μ x • c) = μ x • f.hom.hom c from
      (f.hom.hom.restrictScalars K).map_smul _ _] at h
    have he := congrArg e h.symm
    rw [e.map_smul] at he
    change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ x)) • e v = μ x • e v at he
    rw [PBW.envelopingMap_iota] at he
    exact he

/-- Restriction followed by the highest line is the ordinary Verma Hom bijection. -/
theorem hom_comparison (N : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    Function.Bijective (fun f : V ⟶ N => generatorMap H Δ μ ≫ (fromO H Δ).map f) := by
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply HighestWeightQuotient.hom_ext H (nPos H Δ) μ
    have hh := congrArg (fun b : line H Δ μ ⟶ (fromO H Δ).obj N => b.hom.hom (lineUnit H Δ μ)) h
    change f.hom.hom ((generatorMap H Δ μ).hom.hom (lineUnit H Δ μ)) =
      g.hom.hom ((generatorMap H Δ μ).hom.hom (lineUnit H Δ μ)) at hh
    rw [generatorMap_unit] at hh
    exact hh
  · intro g
    let f : V ⟶ N := ObjectProperty.homMk
      (ModuleCat.ofHom (HighestWeightQuotient.lift H (nPos H Δ) μ (highest_of_line_map H Δ μ N g)))
    refine ⟨f,line_hom_ext H Δ μ _ ?_⟩
    change f.hom.hom ((generatorMap H Δ μ).hom.hom (lineUnit H Δ μ)) = g.hom.hom (lineUnit H Δ μ)
    rw [generatorMap_unit]
    exact HighestWeightQuotient.lift_generator H (nPos H Δ) μ (highest_of_line_map H Δ μ N g)

/-- The exact relative restriction functor is linear over the original field. -/
instance fromO_linear : Functor.Linear K (fromO H Δ) where
  map_smul := by
    intro X Y f r
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change algebraMap K U r • f.hom.hom x =
      PBW.envelopingMap (bPos H Δ).incl (algebraMap K Uᵇ r) • f.hom.hom x
    rw [AlgHom.commutes]

end BGG.RelativeBorel