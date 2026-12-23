import BGG.CategoryO.StandardFiltrationTransport
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG
variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- An injective map preserves actual successive subquotients. -/
def subquotientInjectiveMapEquiv (f : M →ₗ[A] N) (hf : Function.Injective f)
    (P Q : Submodule A M) (hPQ : P ≤ Q) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[A]
      ((Q.map f) ⧸ (P.map f).comap (Q.map f).subtype) := by
  let E := Submodule.equivMapOfInjective f hf Q
  apply Submodule.Quotient.equiv _ _ E
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val,hy,rfl⟩
  · intro hx
    obtain ⟨m,hm,he⟩ := hx
    refine ⟨⟨m,hPQ hm⟩,hm,?_⟩
    exact Subtype.ext he

/-- Pullback along a surjection preserves actual successive subquotients. -/
def subquotientSurjectiveComapEquiv (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (P Q : Submodule A N) :
    ((Q.comap f) ⧸ (P.comap f).comap (Q.comap f).subtype) ≃ₗ[A]
      (Q ⧸ P.comap Q.subtype) := by
  let fQ : Q.comap f →ₗ[A] Q := {
    toFun := fun x => ⟨f x,x.property⟩
    map_add' := fun _ _ => Subtype.ext (map_add f _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul f _ _) }
  have hfQ : Function.Surjective fQ := by
    intro y
    obtain ⟨x,hx⟩ := hf y.val
    exact ⟨⟨x,by change f x ∈ Q; rw [hx]; exact y.property⟩,Subtype.ext hx⟩
  let q := (P.comap Q.subtype).mkQ.comp fQ
  have hq := (P.comap Q.subtype).mkQ_surjective.comp hfQ
  have hk : q.ker = (P.comap f).comap (Q.comap f).subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero (P.comap Q.subtype)
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hq)

namespace StandardFiltration
variable {Λ : Type*} {Δ : Λ → Type*}
  [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]

/-- The empty actual standard flag on a zero module. -/
def ofSubsingleton [Subsingleton M] : StandardFiltration (A:=A) Δ M where
  length := 0
  step := fun _ => ⊥
  monotone := fun _ _ _ => le_rfl
  zero := rfl
  exhaustive := Submodule.eq_top_iff'.mpr (fun _ => by simp [Subsingleton.elim _ (0 : M)])
  label := Fin.elim0
  factor := fun i => i.elim0

/-- A module equivalent to one standard object has an actual one-step flag. -/
def single (wt : Λ) (e : M ≃ₗ[A] Δ wt) : StandardFiltration (A:=A) Δ M where
  length := 1
  step n := if n = 0 then ⊥ else ⊤
  monotone := by
    intro m n hmn
    by_cases hm : m = 0
    · simp [hm]
    · have hn : n ≠ 0 := by omega
      simp [hm,hn]
  zero := by simp
  exhaustive := by simp
  label := fun _ => wt
  factor := by
    intro i
    have hi : i.val = 0 := by omega
    rcases i with ⟨i,hi'⟩
    dsimp only at hi
    subst i
    change ((⊤ : Submodule A M) ⧸ (⊥ : Submodule A M).comap (⊤ : Submodule A M).subtype) ≃ₗ[A] Δ wt
    rw [Submodule.comap_bot]
    exact (Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype _)).trans
      (Submodule.topEquiv.trans e)

/-- The concatenated underlying chain: the first flag lies in P and the second
is the inverse image of a flag in M/P. -/
def appendStep (P : Submodule A M) (F : StandardFiltration (A:=A) Δ P)
    (G : StandardFiltration (A:=A) Δ (M ⧸ P)) (n : ℕ) : Submodule A M :=
  if n ≤ F.length then (F.step n).map P.subtype else (G.step (n-F.length)).comap P.mkQ

 theorem appendStep_lower (P : Submodule A M) (F : StandardFiltration (A:=A) Δ P)
    (G : StandardFiltration (A:=A) Δ (M ⧸ P)) {n : ℕ} (hn : n ≤ F.length) :
    appendStep P F G n = (F.step n).map P.subtype := if_pos hn

 theorem appendStep_upper (P : Submodule A M) (F : StandardFiltration (A:=A) Δ P)
    (G : StandardFiltration (A:=A) Δ (M ⧸ P)) {n : ℕ} (hn : F.length ≤ n) :
    appendStep P F G n = (G.step (n-F.length)).comap P.mkQ := by
  by_cases he : n = F.length
  · subst n
    simp [appendStep, F.exhaustive, G.zero]
  · exact if_neg (by omega)

/-- Concatenation of an actual flag in a submodule and an actual flag in its quotient. -/
def append (P : Submodule A M) (F : StandardFiltration (A:=A) Δ P)
    (G : StandardFiltration (A:=A) Δ (M ⧸ P)) : StandardFiltration (A:=A) Δ M where
  length := F.length + G.length
  step := appendStep P F G
  monotone := by
    intro m n hmn
    by_cases hn : n ≤ F.length
    · rw [appendStep_lower P F G hn, appendStep_lower P F G (hmn.trans hn)]
      exact Submodule.map_mono (F.monotone hmn)
    · by_cases hm : m ≤ F.length
      · rw [appendStep_lower P F G hm, appendStep_upper P F G (by omega)]
        intro x hx
        obtain ⟨y,hy,rfl⟩ := hx
        change P.mkQ (y : M) ∈ G.step (n-F.length)
        have hz : P.mkQ (y : M) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr y.property
        rw [hz]
        exact (G.step _).zero_mem
      · rw [appendStep_upper P F G (by omega), appendStep_upper P F G (by omega)]
        exact Submodule.comap_mono (f := P.mkQ) (G.monotone (by omega))
  zero := by simp [appendStep, F.zero]
  exhaustive := by rw [appendStep_upper P F G (by omega), Nat.add_sub_cancel_left, G.exhaustive, Submodule.comap_top]
  label i := if hi : i.val < F.length then F.label ⟨i.val,hi⟩ else G.label ⟨i.val-F.length,by omega⟩
  factor := by
    intro i
    change ((appendStep P F G (i.val+1)) ⧸
      (appendStep P F G i.val).comap (appendStep P F G (i.val+1)).subtype) ≃ₗ[A]
        Δ (if hi : i.val < F.length then F.label ⟨i.val,hi⟩ else G.label ⟨i.val-F.length,by omega⟩)
    by_cases hi : i.val < F.length
    · rw [dif_pos hi]
      rw [appendStep_lower P F G (by omega), appendStep_lower P F G (by omega)]
      exact (subquotientInjectiveMapEquiv P.subtype P.subtype_injective
        (F.step i.val) (F.step (i.val+1)) (F.step_le_successor _)).symm.trans (F.factor ⟨i.val,hi⟩)
    · rw [dif_neg hi]
      rw [appendStep_upper P F G (by omega), appendStep_upper P F G (by omega)]
      have he : i.val + 1 - F.length = (i.val-F.length) + 1 := by omega
      rw [he]
      exact (subquotientSurjectiveComapEquiv P.mkQ P.mkQ_surjective
        (G.step (i.val-F.length)) (G.step (i.val-F.length+1))).trans
          (G.factor ⟨i.val-F.length,by omega⟩)

@[simp] theorem append_length (P : Submodule A M) (F : StandardFiltration (A:=A) Δ P)
    (G : StandardFiltration (A:=A) Δ (M ⧸ P)) : (append P F G).length = F.length + G.length := rfl
end StandardFiltration
end BGG





