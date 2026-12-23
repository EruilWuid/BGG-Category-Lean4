import BGG.CategoryO.LoewyNaturality
import Mathlib.Algebra.Exact.Basic

/-! A three-layer calculation for an extension whose head is simple
and whose kernel has a unique maximal submodule, itself simple. -/
set_option Elab.async false
noncomputable section
namespace BGG.LoewyRadicalSeries
variable {R A N S : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup N] [Module R N] [AddCommGroup S] [Module R S]
set_option maxHeartbeats 950000

theorem radicalWithin_range [IsArtinian R A] [IsArtinian R N] (f : A →ₗ[R] N)
    (hf : Function.Injective f) :
    radicalWithin f.range = (Module.jacobson R A).map f := by
  let e := LinearEquiv.ofInjective f hf
  have he : (Module.jacobson R A).map e.toLinearMap = Module.jacobson R f.range := by
    refine le_antisymm (jacobson_map_le _) ?_
    intro y hy
    exact ⟨e.symm y,jacobson_map_le e.symm.toLinearMap ⟨y,hy,rfl⟩,e.apply_symm_apply y⟩
  rw [radicalWithin,← he,← Submodule.map_comp]
  rfl

theorem series_one (R N : Type*) [Ring R] [AddCommGroup N] [Module R N] [IsArtinian R N] :
    series R N 1 = Module.jacobson R N := by
  have he := radicalWithin_range (LinearMap.id : N →ₗ[R] N) Function.injective_id
  rw [LinearMap.range_id,Submodule.map_id] at he
  exact he

theorem radical_of_unique_max (D : Submodule R A) (hD : IsCoatom D)
    (h : ∀ P : Submodule R A, P ≠ ⊤ → P ≤ D) : Module.jacobson R A = D := by
  refine le_antisymm ?_ ?_
  · exact sInf_le hD
  refine le_sInf fun P hp => ?_
  have hc : IsCoatom P := hp
  exact (isCoatom_iff_ge_of_le.mp hc).2 D hD.ne_top (h P hc.ne_top)

theorem series_three [IsArtinian R A] [IsArtinian R N] [IsNoetherian R N]
    [IsSimpleModule R S] (a : A →ₗ[R] N) (p : N →ₗ[R] S)
    (ha : Function.Injective a) (hp : Function.Surjective p) (he : Function.Exact a p)
    (hh : IsSimpleModule R (N ⧸ Module.jacobson R N))
    (D : Submodule R A) (hd : IsCoatom D) (hd' : IsAtom D)
    (hu : ∀ P : Submodule R A, P ≠ ⊤ → P ≤ D) :
    series R N 1 = a.range ∧ series R N 2 = D.map a ∧
      IsAtom (series R N 2) ∧ series R N 3 = ⊥ := by
  have hc : IsCoatom p.ker :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr (p.quotKerEquivOfSurjective hp))
  have ht : IsCoatom (Module.jacobson R N) := isSimpleModule_iff_isCoatom.mp hh
  have h₁ : series R N 1 = a.range := by
    rw [series_one,← LinearMap.exact_iff.mp he]
    have hp' : Module.jacobson R N ≤ p.ker := sInf_le hc
    exact ((ht.le_iff.mp hp').resolve_left hc.ne_top).symm
  have h₂ : series R N 2 = D.map a := by
    rw [series,h₁,radicalWithin_range a ha,radical_of_unique_max D hd hu]
  have hs : IsAtom (series R N 2) := by
    rw [h₂]
    let f := a.comp D.subtype
    have hi : Function.Injective f := ha.comp D.subtype_injective
    let e := LinearEquiv.ofInjective f hi
    have he' : f.range = D.map a := by
      rw [show f = a.comp D.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
    rw [← he']
    let := isSimpleModule_iff_isAtom.mpr hd'
    exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  exact ⟨h₁,h₂,hs,hs.2 _ (radicalWithin_lt _ hs.ne_bot)⟩

end BGG.LoewyRadicalSeries
