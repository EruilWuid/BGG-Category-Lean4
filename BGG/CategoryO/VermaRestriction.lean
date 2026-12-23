import BGG.CategoryO.VermaFlagFree
import BGG.CategoryO.ProjectiveCoverFlags
import BGG.Enveloping.Domain

/-! A map from a Verma to a standard-filtered object is determined by its
restriction to any nonzero submodule. This applies in particular to the socle. -/
set_option Elab.async false
noncomputable section
namespace BGG.SocleCount
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO ProjectiveClassification
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "R" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ
local notation "dot" => Center.dotAction H Δ
local notation "V" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "P₀" => ProjectiveClassification.P H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Torsion freeness for maps from the regular left module. -/
theorem regular_zero {A : Type*} [Ring A] [IsDomain A] {I : Type*}
    (f : A →ₗ[A] (I → A)) {x : A} (hx : x ≠ 0) (hz : f x = 0) : f = 0 := by
  have h (y : A) (i : I) : f y i = y * f 1 i := by
    have e := f.map_smul y (1:A)
    rw [smul_eq_mul,mul_one] at e
    exact congrFun e i
  apply LinearMap.ext
  intro y
  funext i
  have he : x * f 1 i = 0 := (h x i).symm.trans (congrFun hz i)
  rw [h, (mul_eq_zero.mp he).resolve_left hx, mul_zero]
  rfl

variable (d : H →ₗ[K] K)
omit [IsAlgClosed K] in
theorem map_zero_of_kernel {M : Type u} [AddCommGroup M] [Module U M]
    (F : VermaFiltration (M:=M) H Δ)
    (f : Verma.Space H Δ d →ₗ[U] M) {x : Verma.Space H Δ d}
    (hx : x ≠ 0) (hz : f x = 0) : f = 0 := by
  let : IsDomain R := enveloping_isDomain
  let := negativeEnvelopingModule H Δ M
  let := negativeEnvelopingModule H Δ (Verma.Space H Δ d)
  let a := Verma.negativePBWEquiv H Δ d
  let b := F.negativeCoordinates H Δ
  let g := b.toLinearMap.comp ((negativeEnvelopingMap H Δ f).comp a.symm.toLinearMap)
  have he (v : Verma.Space H Δ d) : g (a v) = b (f v) := by
    change b (f (a.symm (a v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hg := regular_zero g (a.map_ne_zero_iff.mpr hx) (by rw [he,hz,map_zero])
  apply LinearMap.ext
  intro v
  apply b.injective
  change b (f v) = b 0
  rw [← he,hg,map_zero]
  rfl

variable {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)} (i : X ⟶ CategoryO.vermaObject H Δ d)

def restrict (Y : O) : (V d ⟶ Y) →ₗ[K] (X ⟶ Y) where
  toFun f := i ≫ f
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

omit [IsAlgClosed K] in
theorem restrict_injective (hi : i ≠ 0) (F : VermaFiltration (M:=Y.obj) H Δ) :
    Function.Injective (restrict H Δ d i Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  have hx : ∃ v, i.hom.hom v ≠ 0 := by
    by_contra! h
    exact hi (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h)))
  obtain ⟨v,hv⟩ := hx
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact map_zero_of_kernel H Δ d F g.hom.hom (x:=i.hom.hom v) hv
    (congrArg (fun h : X ⟶ Y => h.hom.hom v) hg)

end BGG.SocleCount
