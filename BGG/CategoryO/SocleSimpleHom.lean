import BGG.CategoryO.ProjectiveSocleSum
import BGG.Verma.SimpleSchur
import BGG.CategoryO.ProjectiveMultiplicity
import BGG.Weight.LongestWeylRho

/-! Counting copies of a fixed simple in an isotypic socle using Hom. -/
set_option Elab.async false
noncomputable section
namespace BGG.SocleCount
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO ProjectiveClassification Weight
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
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "dot" => Center.dotAction H Δ
local notation "V" => vermaObject H Δ
local notation "P₀" => P H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000


open LoewySocleSeries
variable (a : H →ₗ[K] K) (Y : CategoryO.{u,u,u} K L H (nPos H Δ))
local notation "A" => Verma.SimpleQuotient H Δ a
local notation "B" => socle U Y.obj
omit [IsAlgClosed K]

theorem maps_to_socle (f : A →ₗ[U] Y.obj) (x : A) : f x ∈ B := by
  let := Verma.simpleQuotient_isSimple H Δ a
  by_cases hf : f = 0
  · rw [hf,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  let e := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
  exact (simple_le_socle (IsSimpleModule.congr e.symm)) (LinearMap.mem_range_self f x)

def into_socle : (A →ₗ[U] Y.obj) ≃ₗ[K] (A →ₗ[U] B) where
  toFun f := f.codRestrict B (maps_to_socle H Δ a Y f)
  invFun f := (B).subtype.comp f
  left_inv f := rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ}

def hom_coordinates (e : B ≃ₗ[U] (Fin n → A)) :
    (A →ₗ[U] B) ≃ₗ[K] (Fin n → (A →ₗ[U] A)) where
  toFun f i := (LinearMap.proj i).comp (e.toLinearMap.comp f)
  invFun g := e.symm.toLinearMap.comp (LinearMap.pi g)
  left_inv f := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply (f x)
  right_inv g := by
    funext i
    apply LinearMap.ext
    intro x
    exact congrFun (e.apply_symm_apply (fun j => g j x)) i
  map_add' f g := by
    funext i
    apply LinearMap.ext
    intro x
    exact congrFun (map_add e (f x) (g x)) i
  map_smul' c f := by
    funext i
    apply LinearMap.ext
    intro x
    exact congrFun ((e.restrictScalars K).map_smul c (f x)) i

theorem socle_rank (e : B ≃ₗ[U] (Fin n → A)) : finrank K (NativeVermaExtensions.simpleObj H Δ a ⟶ Y) = n := by
  let r : (NativeVermaExtensions.simpleObj H Δ a ⟶ Y) ≃ₗ[K] (A →ₗ[U] Y.obj) :=
    (InducedCategory.homLinearEquiv (R:=K)).trans (ModuleCat.homLinearEquiv (S:=K))
  let := IsInCategoryO.hom_finite H Δ (Verma.simpleQuotient_isInCategoryO H Δ a)
    (Verma.simpleQuotient_isInCategoryO H Δ a)
  rw [r.finrank_eq, (into_socle H Δ a Y).finrank_eq, (hom_coordinates H Δ a Y e).finrank_eq,
    Module.finrank_pi_fintype]
  simp [Verma.finrank_simple_end H Δ a]

end BGG.SocleCount
