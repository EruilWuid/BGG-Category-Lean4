import BGG.CategoryO.Idempotents
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
namespace BGG
universe u v
variable {A : Type u} [Ring A]

/-- A natural idempotent on a full collection of modules: a projection compatible
with every module morphism, as required by a direct-product decomposition. -/
structure NaturalModuleProjection (P : ModuleCat.{v} A → Prop) where
  value : ∀ M, P M → Module.End A M
  idempotent : ∀ M hM, IsIdempotentElem (value M hM)
  naturality : ∀ (M N : ModuleCat.{v} A) (hM : P M) (hN : P N) (f : M →ₗ[A] N),
    (value N hN).comp f = f.comp (value M hM)

namespace NaturalModuleProjection
variable {P : ModuleCat.{v} A → Prop} (e : NaturalModuleProjection P)

/-- An indecomposable object cannot straddle the two summands of a natural projection. -/
theorem value_zero_or_one (M : ModuleCat.{v} A) (hM : P M)
    (hi : ModuleIndecomposable A M) : e.value M hM = 0 ∨ e.value M hM = 1 :=
  hi.idempotent_eq_zero_or_one _ (e.idempotent M hM)

/-- A vanishing natural projection remains zero on every admitted submodule. -/
theorem zero_on_submodule (M : ModuleCat.{v} A) (hM : P M)
    (S : Submodule A M) (hS : P (ModuleCat.of A S)) (he : e.value M hM = 0) :
    e.value (ModuleCat.of A S) hS = 0 := by
  ext v
  have h := LinearMap.congr_fun (e.naturality _ _ hS hM S.subtype) v
  simpa only [LinearMap.comp_apply, he, LinearMap.zero_apply, map_zero, Submodule.subtype_apply, Submodule.coe_zero] using h.symm

/-- A vanishing natural projection remains zero on an admitted quotient. -/
theorem zero_on_surjective (M N : ModuleCat.{v} A) (hM : P M) (hN : P N)
    (f : M →ₗ[A] N) (hf : Function.Surjective f) (he : e.value M hM = 0) :
    e.value N hN = 0 := by
  ext n
  obtain ⟨m,rfl⟩ := hf n
  have h := LinearMap.congr_fun (e.naturality _ _ hM hN f) m
  simpa only [LinearMap.comp_apply, he, LinearMap.zero_apply, map_zero, Submodule.subtype_apply, Submodule.coe_zero] using h

/-- Simple submodules detect a natural projection on any Artinian object. -/
theorem zero_of_zero_on_simples (M : ModuleCat.{v} A) (hM : P M) [IsArtinian A M]
    (hsub : ∀ S : Submodule A M, P (ModuleCat.of A S))
    (hs : ∀ (S : Submodule A M), IsSimpleModule A S →
      e.value (ModuleCat.of A S) (hsub S) = 0) : e.value M hM = 0 := by
  apply idempotent_eq_zero_of_zero_on_simples _ (e.idempotent M hM)
  intro S hS v
  have h := LinearMap.congr_fun (e.naturality _ _ (hsub S) hM S.subtype) v
  simpa only [LinearMap.comp_apply, hs S hS, LinearMap.zero_apply, map_zero, Submodule.subtype_apply, Submodule.coe_zero] using h

/-- The complementary summand of the same natural decomposition. -/
def complement : NaturalModuleProjection P where
  value M hM := 1 - e.value M hM
  idempotent M hM := (e.idempotent M hM).one_sub
  naturality M N hM hN f := by
    ext m
    have h := LinearMap.congr_fun (e.naturality M N hM hN f) m
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
      map_sub] using congrArg (fun x => f m - x) h

/-- A nonzero map between indecomposable objects forces the same projection choice. -/
theorem zero_iff_of_nonzero (M N : ModuleCat.{v} A) (hM : P M) (hN : P N)
    (hiM : ModuleIndecomposable A M) (hiN : ModuleIndecomposable A N)
    (f : M →ₗ[A] N) (hf : f ≠ 0) : e.value M hM = 0 ↔ e.value N hN = 0 := by
  constructor
  · intro hm
    rcases e.value_zero_or_one N hN hiN with hn | hn
    · exact hn
    · exfalso
      apply hf
      ext m
      have h := LinearMap.congr_fun (e.naturality M N hM hN f) m
      simpa only [LinearMap.comp_apply, hm, hn, LinearMap.zero_apply,
        Module.End.one_apply, map_zero, Submodule.subtype_apply, Submodule.coe_zero] using h
  · intro hn
    rcases e.value_zero_or_one M hM hiM with hm | hm
    · exact hm
    · exfalso
      apply hf
      ext m
      have h := LinearMap.congr_fun (e.naturality M N hM hN f) m
      simpa only [LinearMap.comp_apply, hm, hn, LinearMap.zero_apply,
        Module.End.one_apply] using h.symm

/-- Identity on simple submodules forces identity on an Artinian object. -/
theorem one_of_one_on_simples (M : ModuleCat.{v} A) (hM : P M) [IsArtinian A M]
    (hsub : ∀ S : Submodule A M, P (ModuleCat.of A S))
    (hs : ∀ (S : Submodule A M), IsSimpleModule A S →
      e.value (ModuleCat.of A S) (hsub S) = 1) : e.value M hM = 1 := by
  have h := e.complement.zero_of_zero_on_simples M hM hsub (by
    intro S hS
    change 1 - e.value (ModuleCat.of A S) (hsub S) = 0
    rw [hs S hS, sub_self])
  exact (sub_eq_zero.mp h).symm

/-- Identity descends along any surjective morphism in the collection. -/
theorem one_on_surjective (M N : ModuleCat.{v} A) (hM : P M) (hN : P N)
    (f : M →ₗ[A] N) (hf : Function.Surjective f) (he : e.value M hM = 1) :
    e.value N hN = 1 := by
  have h := e.complement.zero_on_surjective M N hM hN f hf (by
    change 1 - e.value M hM = 0
    rw [he, sub_self])
  exact (sub_eq_zero.mp h).symm

/-- Identity restricts to every admitted submodule. -/
theorem one_on_submodule (M : ModuleCat.{v} A) (hM : P M)
    (S : Submodule A M) (hS : P (ModuleCat.of A S)) (he : e.value M hM = 1) :
    e.value (ModuleCat.of A S) hS = 1 := by
  have h := e.complement.zero_on_submodule M hM S hS (by
    change 1 - e.value M hM = 0
    rw [he, sub_self])
  exact (sub_eq_zero.mp h).symm

end NaturalModuleProjection
end BGG





