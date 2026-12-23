import BGG.CategoryO.NegativeFinite
import BGG.CategoryO.StandardFiltrationCharacter
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi

/-! Finite free bases over the actual negative enveloping algebra for Verma flags (§3.7(c)). -/
set_option Elab.async false
noncomputable section
namespace BGG.StandardFiltration
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {M : Type*} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
variable (F : VermaFiltration (M := M) H Δ)

private def splitCoordinates {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (q : N →ₗ[R] R)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (n : ℕ) (e : M ≃ₗ[R] (Fin n → R)) : N ≃ₗ[R] (Fin (n+1) → R) := by
  let h := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let f := (he.splitSurjectiveEquiv hi ⟨h.choose,h.choose_spec⟩).val
  let σ : (Fin (n+1) → R) ≃ₗ[R] R × (Fin n → R) :=
    (LinearEquiv.piCongrLeft R (fun _ : Option (Fin n) => R) (finSuccEquiv n)).trans
      (LinearEquiv.piOptionEquivProd R)
  exact ((f.trans (LinearEquiv.prodComm R _ _)).trans ((LinearEquiv.refl R R).prodCongr e)).trans σ.symm

/-- A prefix of length n is isomorphic to n copies of U(n-). -/
theorem prefix_free_coordinates (n : ℕ) (hn : n ≤ F.length) :
    letI := negativeEnvelopingModule H Δ (F.step n)
    Nonempty (F.step n ≃ₗ[U₋] (Fin n → U₋)) := by
  induction n with
  | zero =>
    let := negativeEnvelopingModule H Δ (F.step 0)
    let : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
    let f : F.step 0 →ₗ[U₋] (Fin 0 → U₋) := 0
    exact ⟨LinearEquiv.ofBijective f
      ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩
  | succ n ih =>
    let j : Fin F.length := ⟨n,hn⟩
    let A := F.step n
    let B := F.step (n+1)
    let C := A.comap B.subtype
    let i : A →ₗ[U] B := Submodule.inclusion (F.step_le_successor n)
    let p := (F.factor j).toLinearMap.comp C.mkQ
    let := negativeEnvelopingModule H Δ A
    let := negativeEnvelopingModule H Δ B
    let := negativeEnvelopingModule H Δ (Verma.Space H Δ (F.label j))
    let l := negativeEnvelopingMap H Δ i
    let a := Verma.negativePBWEquiv H Δ (F.label j)
    let q := a.toLinearMap.comp (negativeEnvelopingMap H Δ p)
    have hi : Function.Injective l := Submodule.inclusion_injective (F.step_le_successor n)
    have hq : Function.Surjective q :=
      a.surjective.comp ((F.factor j).surjective.comp C.mkQ_surjective)
    have he : Function.Exact l q := by
      intro x
      change a ((F.factor j) (C.mkQ x)) = 0 ↔ ∃ y : A, i y = x
      rw [a.map_eq_zero_iff,(F.factor j).map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
    obtain ⟨e⟩ := ih (Nat.le_of_succ_le hn)
    exact ⟨splitCoordinates l q hi hq he n e⟩

def negativeCoordinates :
    letI := negativeEnvelopingModule H Δ M
    M ≃ₗ[U₋] (Fin F.length → U₋) := by
  let := negativeEnvelopingModule H Δ M
  let := negativeEnvelopingModule H Δ (F.step F.length)
  let i := negativeEnvelopingMap H Δ (LinearEquiv.ofTop _ F.exhaustive).symm.toLinearMap
  let a := LinearEquiv.ofBijective i (LinearEquiv.ofTop _ F.exhaustive).symm.bijective
  exact a.trans (F.prefix_free_coordinates H Δ F.length le_rfl).some

def negativeBasis :
    letI := negativeEnvelopingModule H Δ M
    Basis (Fin F.length) U₋ M := by
  let := negativeEnvelopingModule H Δ M
  exact (Pi.basisFun U₋ (Fin F.length)).map (F.negativeCoordinates H Δ).symm

include F in
theorem free_negative :
    letI := negativeEnvelopingModule H Δ M
    Module.Free U₋ M := by
  let := negativeEnvelopingModule H Δ M
  exact Module.Free.of_basis (F.negativeBasis H Δ)

end BGG.StandardFiltration
