import BGG.CategoryO.StandardFiltrationExtension
import Mathlib.Algebra.Exact.Basic

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
variable {A M N E Λ : Type*} [Ring A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup E] [Module A E] {Δ : Λ → Type*}
  [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]

/-- Actual standard flags are closed under actual short exact extensions. -/
def ofExact (F : StandardFiltration (A:=A) Δ M) (G : StandardFiltration (A:=A) Δ N)
    (f : M →ₗ[A] E) (q : E →ₗ[A] N) (hf : Function.Injective f)
    (hq : Function.Surjective q) (hex : Function.Exact f q) : StandardFiltration (A:=A) Δ E := by
  have hk : f.range = q.ker := by
    ext x
    exact (hex x).symm
  let e : (E ⧸ f.range) ≃ₗ[A] N :=
    (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)
  exact append f.range (F.transport (LinearEquiv.ofInjective f hf)) (G.transport e.symm)

@[simp] theorem ofExact_length (F : StandardFiltration (A:=A) Δ M)
    (G : StandardFiltration (A:=A) Δ N) (f : M →ₗ[A] E) (q : E →ₗ[A] N)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hex : Function.Exact f q) :
    (ofExact F G f q hf hq hex).length = F.length + G.length := rfl

/-- The initial segment of an actual standard flag, as a flag on its kth submodule. -/
def initialSegment (F : StandardFiltration (A:=A) Δ M) (k : ℕ) (hk : k ≤ F.length) :
    StandardFiltration (A:=A) Δ (F.step k) where
  length := k
  step n := (F.step (min n k)).comap (F.step k).subtype
  monotone := fun _ _ h => Submodule.comap_mono (F.monotone (min_le_min_right k h))
  zero := by simp [F.zero, Submodule.ker_subtype]
  exhaustive := by simp
  label i := F.label ⟨i.val,by omega⟩
  factor := by
    intro i
    change (((F.step (min (i.val+1) k)).comap (F.step k).subtype) ⧸
      ((F.step (min i.val k)).comap (F.step k).subtype).comap
        ((F.step (min (i.val+1) k)).comap (F.step k).subtype).subtype) ≃ₗ[A] _
    rw [Nat.min_eq_left (by omega : i.val+1 ≤ k), Nat.min_eq_left (by omega : i.val ≤ k)]
    let e := subquotientInjectiveMapEquiv (F.step k).subtype (F.step k).subtype_injective
      ((F.step i.val).comap (F.step k).subtype)
      ((F.step (i.val+1)).comap (F.step k).subtype)
      (Submodule.comap_mono (F.step_le_successor i.val))
    have hlo : ((F.step i.val).comap (F.step k).subtype).map (F.step k).subtype = F.step i.val := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (F.monotone (by omega))]
    have hhi : ((F.step (i.val+1)).comap (F.step k).subtype).map (F.step k).subtype = F.step (i.val+1) := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr (F.monotone (by omega))]
    rw [hlo,hhi] at e
    exact e.trans (F.factor ⟨i.val,by omega⟩)

@[simp] theorem initialSegment_length (F : StandardFiltration (A:=A) Δ M)
    (k : ℕ) (hk : k ≤ F.length) : (initialSegment F k hk).length = k := rfl

/-- The terminal segment of an actual standard flag, as a flag on M/F_k. -/
def suffix (F : StandardFiltration (A:=A) Δ M) (k : ℕ) (hk : k ≤ F.length) :
    StandardFiltration (A:=A) Δ (M ⧸ F.step k) where
  length := F.length-k
  step n := (F.step (n+k)).map (F.step k).mkQ
  monotone := fun _ _ h => Submodule.map_mono (F.monotone (Nat.add_le_add_right h k))
  zero := by simp
  exhaustive := by
    rw [Nat.sub_add_cancel hk, F.exhaustive, Submodule.map_top, (F.step k).range_mkQ]
  label i := F.label ⟨i.val+k,by omega⟩
  factor := by
    intro i
    change (((F.step ((i.val+1)+k)).map (F.step k).mkQ) ⧸
      ((F.step (i.val+k)).map (F.step k).mkQ).comap
        ((F.step ((i.val+1)+k)).map (F.step k).mkQ).subtype) ≃ₗ[A] _
    have hidx : (i.val+1)+k = (i.val+k)+1 := by omega
    rw [hidx]
    let e := subquotientSurjectiveComapEquiv (F.step k).mkQ (F.step k).mkQ_surjective
      ((F.step (i.val+k)).map (F.step k).mkQ)
      ((F.step (i.val+k+1)).map (F.step k).mkQ)
    have hlo : ((F.step (i.val+k)).map (F.step k).mkQ).comap (F.step k).mkQ = F.step (i.val+k) := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (F.monotone (by omega))]
    have hhi : ((F.step (i.val+k+1)).map (F.step k).mkQ).comap (F.step k).mkQ = F.step (i.val+k+1) := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (F.monotone (by omega))]
    rw [hlo,hhi] at e
    exact e.symm.trans (F.factor ⟨i.val+k,by omega⟩)

@[simp] theorem suffix_length (F : StandardFiltration (A:=A) Δ M)
    (k : ℕ) (hk : k ≤ F.length) : (suffix F k hk).length = F.length-k := rfl
end BGG.StandardFiltration


