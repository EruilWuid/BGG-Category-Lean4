import BGG.CategoryO.VermaHigherExtBounds
import BGG.CategoryO.SimpleExtHom

noncomputable section
namespace BGG.VermaSimpleHigherExtBounds
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance linkage_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local instance linkage_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance linkage_hasExt : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Higher Verma-to-simple Ext satisfies Bruhat support and the length-difference bound. -/
theorem simple_ext_support (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
    (x w : (rootSystem H).weylGroup) (n : ℕ)
    (hn : ¬ Subsingleton (Ext
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam))
      (NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ x.val lam)) n)) :
    Weight.WeylBruhatLE H Δ x w ∧
      Weight.weylLength H Δ x + n ≤ Weight.weylLength H Δ w := by
  classical
  obtain ⟨v, hv, hlen, hzero⟩ := VermaHigherExtBounds.exists_hom_support H Δ lam hl w _ n hn
  have hvx : v = x := by
    apply Weight.dominant_weylDot_injective H Δ hl
    by_contra hne
    apply hzero
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
    rw [SimpleExtHom.verma_simple_hom_eq_zero H Δ _ _ hne g, Ext.mk₀_zero]
  subst v
  exact ⟨hv, hlen⟩
end BGG.VermaSimpleHigherExtBounds
