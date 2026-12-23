import BGG.CategoryO.VermaRestriction

/-! A restriction to a submodule of a Verma extends across the Verma if
the target admits an injective embedding with standard-filtered quotient.
The extension property descends to retracts. -/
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


variable {X Y I Z : CategoryO.{u,u,u} K L H (nPos H Δ)}
omit [IsAlgClosed K]

theorem through_kernel (j : Y ⟶ I) (q : I ⟶ Z) (hj : Function.Injective j.hom.hom)
    (he : Function.Exact j.hom.hom q.hom.hom)
    (f : X ⟶ I) (hf : f ≫ q = 0) : ∃ g : X ⟶ Y, g ≫ j = f := by
  let e := LinearEquiv.ofInjective j.hom.hom hj
  let h := f.hom.hom.codRestrict j.hom.hom.range (fun x =>
    (he _).mp (congrArg (fun r : X ⟶ Z => r.hom.hom x) hf))
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom (e.symm.toLinearMap.comp h)),?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply (h x))

variable (d : H →ₗ[K] K) (i : X ⟶ CategoryO.vermaObject H Δ d)

theorem extend_in_kernel [Mono i] (hi : i ≠ 0) [Injective I]
    (j : Y ⟶ I) (q : I ⟶ Z) (hj : Function.Injective j.hom.hom)
    (he : Function.Exact j.hom.hom q.hom.hom)
    (F : VermaFiltration (M:=Z.obj) H Δ) :
    Function.Surjective (restrict H Δ d i Y) := by
  intro f
  obtain ⟨a,ha⟩ := Injective.factors (f ≫ j) i
  have hjq : j ≫ q = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => he.apply_apply_eq_zero x)
  have hz : a ≫ q = 0 := by
    apply restrict_injective H Δ d i hi F
    change i ≫ a ≫ q = i ≫ 0
    rw [← Category.assoc,ha,Category.assoc,hjq,comp_zero,comp_zero]
  obtain ⟨b,hb⟩ := through_kernel H Δ j q hj he a hz
  let : Mono j := (categoryO_mono_iff_injective H (nPos H Δ) j).mpr hj
  refine ⟨b,(cancel_mono j).mp ?_⟩
  change (i ≫ b) ≫ j = f ≫ j
  rw [Category.assoc,hb,ha]

theorem extend_retract (r : Retract Y I) (h : Function.Surjective (restrict H Δ d i I)) :
    Function.Surjective (restrict H Δ d i Y) := by
  intro f
  obtain ⟨g,hg⟩ := h (f ≫ r.i)
  change i ≫ g = f ≫ r.i at hg
  refine ⟨g ≫ r.r,?_⟩
  change i ≫ g ≫ r.r = f
  rw [← Category.assoc,hg,Category.assoc,r.retract,Category.comp_id]

end BGG.SocleCount
