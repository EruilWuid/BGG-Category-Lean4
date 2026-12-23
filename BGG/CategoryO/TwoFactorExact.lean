import BGG.CategoryO.TranslationWallVermaSequence

/-! A two-term standard flag gives the actual short exact sequence of its two factors. -/

noncomputable section

namespace BGG.StandardFiltration

universe u v w

variable {A : Type u} [Ring A] {Λ : Type v} {D : Λ → Type w}
  [∀ i, AddCommGroup (D i)] [∀ i, Module A (D i)]
  {M : Type w} [AddCommGroup M] [Module A M]

/-- Extract the actual extension from a flag of length two, with its order unchanged. -/
theorem twoFactor_exact (F : StandardFiltration (A := A) D M) (h : F.length = 2) :
    let i : Fin F.length := ⟨0,by omega⟩
    let j : Fin F.length := ⟨1,by omega⟩
    ∃ f : D (F.label i) →ₗ[A] M, ∃ g : M →ₗ[A] D (F.label j),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let i : Fin F.length := ⟨0,by omega⟩
  let j : Fin F.length := ⟨1,by omega⟩
  change ∃ f : D (F.label i) →ₗ[A] M, ∃ g : M →ₗ[A] D (F.label j),
    Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g
  have he : (F.step 0).comap (F.step 1).subtype = ⊥ := by
    rw [F.zero,Submodule.comap_bot,Submodule.ker_subtype]
  let e₀ : F.step 1 ≃ₗ[A] D (F.label i) :=
    (Submodule.quotEquivOfEqBot _ he).symm.trans (F.factor i)
  exact TranslationWallVermaSequence.exact_from_subquotient
    (F.step 1) (F.step 2) (F.step_eq_top (by omega)) e₀ (F.factor j)

end BGG.StandardFiltration
