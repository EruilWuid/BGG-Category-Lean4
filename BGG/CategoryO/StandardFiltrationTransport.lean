import BGG.CategoryO.StandardFiltration

/-! Transport of actual standard filtrations through actual module equivalences. -/
noncomputable section
namespace BGG
variable {A : Type*} [Ring A] {M N : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- An actual module equivalence identifies each pair of successive subquotients. -/
def subquotientMapEquiv (e : M ≃ₗ[A] N) (P Q : Submodule A M) (hPQ : P ≤ Q) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[A]
      ((Q.map e.toLinearMap) ⧸ (P.map e.toLinearMap).comap (Q.map e.toLinearMap).subtype) := by
  let E := e.submoduleMap Q
  apply Submodule.Quotient.equiv _ _ E
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val,hy,rfl⟩
  · intro hx
    obtain ⟨m,hm,he⟩ := hx
    refine ⟨⟨m,hPQ hm⟩,hm,?_⟩
    exact Subtype.ext he

namespace StandardFiltration
variable {Λ Ω : Type*} {Δ : Λ → Type*} {Γ : Ω → Type*}
  [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]
  [∀ wt, AddCommGroup (Γ wt)] [∀ wt, Module A (Γ wt)]

/-- Transport keeps an actual submodule chain and all of its actual quotient factors. -/
def transport (F : StandardFiltration (A := A) Δ M) (e : M ≃ₗ[A] N) :
    StandardFiltration (A := A) Δ N where
  length := F.length
  step n := (F.step n).map e.toLinearMap
  monotone := fun _ _ h => Submodule.map_mono (F.monotone h)
  zero := by rw [F.zero, Submodule.map_bot]
  exhaustive := by
    rw [F.exhaustive, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  label := F.label
  factor i := (subquotientMapEquiv e (F.step i.val) (F.step (i.val + 1))
    (F.step_le_successor i.val)).symm.trans (F.factor i)

@[simp] theorem transport_length (F : StandardFiltration (A := A) Δ M) (e : M ≃ₗ[A] N) :
    (F.transport e).length = F.length := rfl

@[simp] theorem transport_multiplicity (F : StandardFiltration (A := A) Δ M)
    (e : M ≃ₗ[A] N) (wt : Λ) : (F.transport e).multiplicity wt = F.multiplicity wt := rfl

/-- Replace each standard factor by an actual equivalent member of another family. -/
def relabel (F : StandardFiltration (A := A) Δ M) (σ : Λ → Ω)
    (e : ∀ wt, Δ wt ≃ₗ[A] Γ (σ wt)) : StandardFiltration (A := A) Γ M where
  length := F.length
  step := F.step
  monotone := F.monotone
  zero := F.zero
  exhaustive := F.exhaustive
  label := σ ∘ F.label
  factor i := (F.factor i).trans (e (F.label i))

@[simp] theorem relabel_length (F : StandardFiltration (A := A) Δ M) (σ : Λ → Ω)
    (e : ∀ wt, Δ wt ≃ₗ[A] Γ (σ wt)) : (F.relabel σ e).length = F.length := rfl

/-- Relabeling along the identity and replacing factors preserves their counts. -/
@[simp] theorem relabel_id_multiplicity {Γ : Λ → Type*}
    [∀ wt, AddCommGroup (Γ wt)] [∀ wt, Module A (Γ wt)]
    (F : StandardFiltration (A := A) Δ M) (e : ∀ wt, Δ wt ≃ₗ[A] Γ wt) (wt : Λ) :
    (F.relabel id e).multiplicity wt = F.multiplicity wt := rfl

end StandardFiltration
end BGG
