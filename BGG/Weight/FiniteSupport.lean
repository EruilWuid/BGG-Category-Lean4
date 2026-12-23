import BGG.CategoryO.Predicates

/-! Finite ordinary weight support and finite weight spaces imply finite dimension. -/
namespace BGG
variable {K H M : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

/-- A spanning weight decomposition with finitely many finite-dimensional nonzero
summands is finite dimensional. -/
theorem WeightSemisimple.finite_of_finite_support
    (hM : WeightSemisimple K H M)
    (hs : {χ : H →ₗ[K] K | LieModule.weightSpace M χ ≠ ⊥}.Finite)
    (hfin : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)) :
    Module.Finite K M := by
  classical
  let S := {χ : H →ₗ[K] K | LieModule.weightSpace M χ ≠ ⊥}
  letI : Finite S := hs.to_subtype
  have htop : (⨆ χ : S, (LieModule.weightSpace M χ.1).toSubmodule) = ⊤ := by
    have hall : (⨆ χ : H →ₗ[K] K, (LieModule.weightSpace M χ).toSubmodule) = ⊤ := by
      rwa [LieSubmodule.iSup_toSubmodule_eq_top]
    rw [← hall]
    apply le_antisymm
    · exact iSup_le fun χ => le_iSup (fun ψ : H →ₗ[K] K => (LieModule.weightSpace M ψ).toSubmodule) χ.1
    · refine iSup_le fun χ => ?_
      by_cases hχ : LieModule.weightSpace M χ = ⊥
      · simp [hχ]
      · exact le_iSup (fun χ : S => (LieModule.weightSpace M χ.1).toSubmodule) ⟨χ,hχ⟩
  rw [Module.finite_def, ← htop]
  apply Submodule.fg_iSup
  intro χ
  exact Module.Finite.iff_fg.mp (hfin χ.1)

end BGG

