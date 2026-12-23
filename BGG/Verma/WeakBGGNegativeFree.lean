import BGG.Verma.WeakBGGRegularSplitting
import BGG.Verma.WeakBGGPrincipalResolution
import BGG.CategoryO.VermaFlagFree

/-! Exercise §6.6. The Verma flags alone give freeness of the actual
projected terms after restriction to U(n⁻). We also compute a basis index
without using any splitting of the terms in category O. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.WeakBGGNegativeFree
open BGG.Center Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
attribute [local instance] WeakBGGRegularResolution.termSMul WeakBGGRegularResolution.termModule
  WeakBGGRegularResolution.termTower WeakBGGRegularResolution.termComm
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "T" => WeakBGGRegularResolution.Term H Δ
local notation "D" => WeakBGGPrincipalResolution.Term H Δ
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

omit [IsAlgClosed K] in
theorem flag_basis {M : Type*} [AddCommGroup M] [Module U M] (F : VermaFiltration (M:=M) H Δ)
    (lam : Wt) (hlam : DominantIntegral H Δ lam) (n : ℕ)
    (hm : ∀ w : W, F.multiplicity (dotAction H Δ w.val lam) = if n = len w then 1 else 0)
    (hs : ∀ μ, 0 < F.multiplicity μ → ∃ w : W, dotAction H Δ w.val lam = μ ∧ len w = n) :
    letI := negativeEnvelopingModule H Δ M
    Nonempty (Basis {w : W // len w = n} U₋ M) := by
  let := negativeEnvelopingModule H Δ M
  let J := {w : W // len w = n}
  have hx (w : J) : ∃! i : Fin F.length, F.label i = dotAction H Δ w.val.val lam := by
    have hc : Nat.card {i : Fin F.length // F.label i = dotAction H Δ w.val.val lam} = 1 := by
      change F.multiplicity _ = 1
      rw [hm,ite_eq_left w.property.symm]
    obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
    exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩
  let f (w : J) := (hx w).exists.choose
  have hf (w : J) := (hx w).exists.choose_spec
  have hu (w : J) (i : Fin F.length) (hi : F.label i = dotAction H Δ w.val.val lam) : i = f w :=
    (hx w).unique hi (hf w)
  have hb : Function.Bijective f := by
    constructor
    · intro w v he
      apply Subtype.ext
      exact Weight.dominant_weylDot_injective H Δ hlam
        ((hf w).symm.trans ((congrArg F.label he).trans (hf v)))
    · intro i
      have hi : 0 < F.multiplicity (F.label i) := by
        change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
        rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
        exact ⟨⟨i,rfl⟩⟩
      obtain ⟨w,hw,hn⟩ := hs _ hi
      exact ⟨⟨w,hn⟩,(hu ⟨w,hn⟩ i hw.symm).symm⟩
  exact ⟨(F.negativeBasis H Δ).reindex (Equiv.ofBijective f hb).symm⟩

theorem regular_basis (lam : Wt) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    letI := negativeEnvelopingModule H Δ (T lam n)
    Nonempty (Basis {w : W // len w = n} U₋ (T lam n)) := by
  obtain ⟨F,hm,hs⟩ := WeakBGGRegularSplitting.exists_regularFlag H Δ lam hlam n
  exact flag_basis H Δ F lam hlam n hm hs

omit [IsAlgClosed K] in
theorem principal_basis (n : ℕ) :
    letI := negativeEnvelopingModule H Δ (D n)
    Nonempty (Basis {w : W // len w = n} U₋ (D n)) := by
  obtain ⟨F,hm,hs⟩ := WeakBGGPrincipalResolution.exists_principalFlag H Δ n
  exact flag_basis H Δ F 0 (fun _ => ⟨0,by simp⟩) n hm hs

theorem regular_free (lam : Wt) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    letI := negativeEnvelopingModule H Δ (T lam n)
    Module.Free U₋ (T lam n) := by
  let := negativeEnvelopingModule H Δ (T lam n)
  obtain ⟨F,_⟩ := WeakBGGRegularSplitting.exists_regularFlag H Δ lam hlam n
  exact F.free_negative H Δ

omit [IsAlgClosed K] in
theorem principal_free (n : ℕ) :
    letI := negativeEnvelopingModule H Δ (D n)
    Module.Free U₋ (D n) := by
  let := negativeEnvelopingModule H Δ (D n)
  obtain ⟨F,_⟩ := WeakBGGPrincipalResolution.exists_principalFlag H Δ n
  exact F.free_negative H Δ

end BGG.Verma.WeakBGGNegativeFree
