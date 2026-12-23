import BGG.Verma.WeakBGGCanonicalBiproduct
import BGG.Verma.WeakBGGTermBounds
import BGG.Verma.CharacterTranslation

noncomputable section
namespace BGG.BGGCharacterEuler
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

theorem telescope (c b : ℕ → ℤ) (h : ∀ n, c n = b n + b (n+1)) (m : ℕ) :
    ∑ n ∈ Finset.range m, (-1 : ℤ)^n * c n = b 0 - (-1 : ℤ)^m * b m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, h, pow_succ]; ring

universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- Use the actual enveloping modules throughout.

section Exact
variable {M N P : Type*} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P] [IsScalarTower K (UniversalEnvelopingAlgebra K L) P] [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]

theorem range_character (hN : IsInCategoryO K L H (nPos H Δ) N) (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (g : N →ₗ[(UniversalEnvelopingAlgebra K L)] P)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    formalCharacter H N = formalCharacter H f.range + formalCharacter H P := by
  apply hN.formalCharacter_add_of_exact H Δ f.range.subtype g Subtype.val_injective hg
  intro x
  exact (he x).trans ⟨fun ⟨m,hm⟩ => ⟨⟨x,⟨m,hm⟩⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
end Exact

open Verma.WeakBGGRegularResolution Verma.WeakBGGCanonicalBiproduct
attribute [local instance] Verma.WeakBGGTerms.borelModule Verma.WeakBGGTerms.borelTower Verma.WeakBGGTerms.borelComm
attribute [local instance] Verma.WeakBGGRegularResolution.termSMul Verma.WeakBGGRegularResolution.termModule
  Verma.WeakBGGRegularResolution.termTower Verma.WeakBGGRegularResolution.termComm
variable [IsAlgClosed K] (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
local notation "m" => RootWords.length (rootSystem H) Δ (RootWords.longest (rootSystem H) Δ)
local notation "T" => Verma.WeakBGGRegularResolution.Term H Δ lam
local notation "d" => Verma.WeakBGGRegularResolution.differential H Δ lam

include hlam
set_option maxHeartbeats 3200000
theorem term_character (n : ℕ) :
    letI := Fintype.ofFinite (Layer H Δ n)
    formalCharacter H (T n) = ∑ w : Layer H Δ n, Verma.formalCharacter H Δ (Center.dotAction H Δ w.val.val lam) := by
  letI := Fintype.ofFinite (Layer H Δ n)
  obtain ⟨F,e,hw,_⟩ := Verma.WeakBGGRegularSplitting.exists_orderedSum H Δ lam hlam n
  have ho : IsInCategoryO K L H (nPos H Δ) (T n) := (term_mem H Δ lam hlam n).submodule _
  let F' : VermaFiltration (M := T n) H Δ := F
  refine (F'.verma_character H Δ ho).trans ?_
  exact Fintype.sum_equiv e _ _ (fun i => congrArg (Verma.formalCharacter H Δ) (hw i))


theorem weight_euler (μ : H →ₗ[K] K) :
    formalCharacter H (Verma.SimpleQuotient H Δ lam) μ =
      ∑ j ∈ Finset.range (m+1), (-1 : ℤ)^j * formalCharacter H (T j) μ := by
  let b : ℕ → ℤ
    | 0 => formalCharacter H (Verma.SimpleQuotient H Δ lam) μ
    | n+1 => formalCharacter H (LinearMap.range (d n)) μ
  let c (n : ℕ) := formalCharacter H (T n) μ
  have stepCount (n : ℕ) : c n = b n + b (n+1) := by
    cases n with
    | zero =>
      have hh := range_character H Δ ((term_mem H Δ lam hlam 0).submodule _) (d 0)
        (augmentation H Δ lam) (exact_zero H Δ lam hlam) (augmentation_surjective H Δ lam hlam)
      have hμ := congrFun hh μ
      rw [Pi.add_apply] at hμ
      exact hμ.trans (add_comm _ _)
    | succ n =>
      have he : Function.Exact (d (n+1)) (d n).rangeRestrict := by
        intro x
        have h := exact_succ H Δ lam hlam n x
        exact ⟨fun hx => h.mp (congrArg Subtype.val hx), fun hx => Subtype.ext (h.mpr hx)⟩
      have hh := range_character H Δ ((term_mem H Δ lam hlam (n+1)).submodule _) (d (n+1))
        (d n).rangeRestrict he (by rintro ⟨x,y,hy⟩; exact ⟨y,Subtype.ext hy⟩)
      have hμ := congrFun hh μ
      rw [Pi.add_apply] at hμ
      exact hμ.trans (add_comm _ _)
  have hz : b (m+1) = 0 := by
    haveI : Subsingleton (Verma.WeakBGGTerms.Term H Δ (m+1)) :=
      Verma.WeakBGGTerms.term_subsingleton_above H Δ _ (by omega)
    haveI ht : Subsingleton (T (m+1)) := inferInstance
    haveI hs : Subsingleton (LinearMap.range (d m)) :=
      ⟨fun ⟨_,x,hx⟩ ⟨_,y,hy⟩ =>
        Subtype.ext (hx.symm.trans ((congrArg (d m) (ht.elim x y)).trans hy))⟩
    have hc := ((term_mem H Δ lam hlam m).submodule _).submodule (LinearMap.range (d m))
    exact congrFun ((hc.formalCharacter_eq_zero_iff H Δ).mpr hs) μ
  calc
    _ = b 0 := rfl
    _ = b 0 - (-1 : ℤ)^(m+1) * b (m+1) := by rw [hz,mul_zero,sub_zero]
    _ = _ := (telescope c b stepCount (m+1)).symm

theorem kostant_weight (μ : H →ₗ[K] K) :
    letI (n : ℕ) := Fintype.ofFinite (Layer H Δ n)
    formalCharacter H (Verma.SimpleQuotient H Δ lam) μ =
      ∑ n ∈ Finset.range (m+1), (-1 : ℤ)^n *
        ∑ w : Layer H Δ n, Verma.partitionCharacter H Δ (μ - Center.dotAction H Δ w.val.val lam) := by
  letI (n : ℕ) := Fintype.ofFinite (Layer H Δ n)
  refine (weight_euler H Δ lam hlam μ).trans (Finset.sum_congr rfl ?_)
  intro n _
  apply congrArg (fun a : ℤ => (-1 : ℤ) ^ n * a)
  have hn := congrFun (term_character H Δ lam hlam n) μ
  rw [Finset.sum_apply] at hn
  exact hn.trans (Finset.sum_congr rfl (fun w _ =>
    Verma.formalCharacter_translation H Δ (Center.dotAction H Δ w.val.val lam) μ))

end BGG.BGGCharacterEuler
