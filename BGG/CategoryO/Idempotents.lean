import BGG.Verma.Indecomposable
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module

noncomputable section
namespace BGG
variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- A projection on an indecomposable module is zero or the identity. -/
theorem ModuleIndecomposable.idempotent_eq_zero_or_one
    (hM : ModuleIndecomposable A M) (f : Module.End A M) (hf : IsIdempotentElem f) :
    f = 0 ∨ f = 1 := by
  rcases hM.2 f.range f.ker (LinearMap.IsIdempotentElem.isCompl hf) with hr | hk
  · exact Or.inl (LinearMap.range_eq_bot.mp hr)
  · right
    have hi := LinearMap.ker_eq_bot.mp hk
    ext m
    apply hi
    exact LinearMap.congr_fun hf m

/-- On an Artinian module, an idempotent is determined by its restrictions to simple submodules. -/
theorem idempotent_eq_zero_of_zero_on_simples [IsArtinian A M]
    (f : Module.End A M) (hf : IsIdempotentElem f)
    (hs : ∀ S : Submodule A M, IsSimpleModule A S → ∀ v : S, f v = 0) : f = 0 := by
  apply LinearMap.range_eq_bot.mp
  rcases eq_bot_or_exists_atom_le f.range with h | ⟨S,hS,hSr⟩
  · exact h
  · exfalso
    letI : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
    letI : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨v,hv⟩ := exists_ne (0 : S)
    have hr : (v : M) ∈ f.range := hSr v.property
    have he : f (v : M) = v := (LinearMap.IsIdempotentElem.mem_range_iff hf).mp hr
    have hz := hs S inferInstance v
    exact hv (Subtype.ext (he.symm.trans hz))

end BGG

