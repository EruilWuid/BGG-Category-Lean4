import BGG.CategoryO.StandardFiltrationHom

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

@[reducible] def flagStepObj (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M:=M.obj) H Δ) (n : ℕ) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (F.step n),
    CategoryODuality.property_of_membership H _ (M.property.submodule (F.step n))⟩

@[reducible] def flagStepSequence (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M:=M.obj) H Δ) (i : Fin F.length) :
    ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ)) := by
  let P := (F.step i.val).comap (F.step (i.val+1)).subtype
  let f : flagStepObj H Δ M F i.val ⟶ flagStepObj H Δ M F (i.val+1) :=
    ObjectProperty.homMk (ModuleCat.ofHom (Submodule.inclusion (F.step_le_successor i.val)))
  let q : flagStepObj H Δ M F (i.val+1) ⟶ NativeVermaExtensions.vermaObj H Δ (F.label i) :=
    ObjectProperty.homMk (ModuleCat.ofHom ((F.factor i).toLinearMap.comp P.mkQ))
  exact ShortComplex.mk f q (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change F.factor i (P.mkQ ⟨x.val,(F.step_le_successor i.val) x.property⟩) = 0
    have hz : P.mkQ ⟨x.val,(F.step_le_successor i.val) x.property⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr x.property
    rw [hz,map_zero])

theorem flagStepSequence_shortExact (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M:=M.obj) H Δ) (i : Fin F.length) :
    (flagStepSequence H Δ M F i).ShortExact := by
  let P := (F.step i.val).comap (F.step (i.val+1)).subtype
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (categoryOInclusion K L H (nPos H Δ))
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change F.factor i (P.mkQ x) = 0 ↔ ∃ y, Submodule.inclusion (F.step_le_successor i.val) y = x
    constructor
    · intro hx
      have hz : P.mkQ x = 0 := (F.factor i).injective (hx.trans (map_zero (F.factor i)).symm)
      exact ⟨⟨x.val,(Submodule.Quotient.mk_eq_zero P).mp hz⟩,Subtype.ext rfl⟩
    · rintro ⟨y,rfl⟩
      have hz : P.mkQ (Submodule.inclusion (F.step_le_successor i.val) y) = 0 :=
        (Submodule.Quotient.mk_eq_zero P).mpr y.property
      rw [hz,map_zero]
  · exact Submodule.inclusion_injective (F.step_le_successor i.val)
  · exact (F.factor i).surjective.comp P.mkQ_surjective
end BGG.StandardFiltration


