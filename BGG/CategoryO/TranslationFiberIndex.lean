import BGG.Weight.StabilizerFiberIndex
import BGG.CategoryO.TranslationCharacterTest
import BGG.CategoryO.TranslationRootCosetFlag

/-! §7.12. The length of the reverse-translated Verma flag is the relative
index of the dot stabilizers, allowing a singular source and arbitrary
compatible, possibly nonintegral, weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationFiber
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "X" => characterLattice H Δ
local notation "J" => centralCategoryToO H Δ
local notation "ch" => objCharacter H Δ
open TranslationRootCosetFaceSign TranslationExercises
local notation "st" => MulAction.stabilizer (RootPairing.weylGroup (rootSystem H))
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
variable (lam mu : H →ₗ[K] K)


def index : ℕ := (st (lam+ρ)).relIndex (st (mu+ρ))

theorem stabilizer_le (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) :
    st (lam+ρ) ≤ st (mu+ρ) := by
  intro w hw
  have h : dot w.val lam = dot (1:W).val lam := by
    rw [show (1:W).val = 1 from rfl,Center.dotAction_one,Center.dotAction,sub_eq_iff_eq_add]
    exact hw
  have ht := dot_eq_target_of_source H Δ lam mu C hf w 1 h
  rw [show (1:W).val = 1 from rfl,Center.dotAction_one,Center.dotAction,sub_eq_iff_eq_add] at ht
  exact ht

omit [IsAlgClosed K] in
theorem dot_eq_iff (w v : W) (x : Wt) :
    dot w.val x = dot v.val x ↔ w • (x+ρ) = v • (x+ρ) := sub_left_inj

theorem reverse_labels (h : Center.IntegralWeight H Δ (mu-lam))
    (hr : Center.IntegralWeight H Δ (lam-mu))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    let A := (translation H Δ mu lam hr).obj (V mu w)
    ∃ (F : VermaFiltration (M:=A.obj) H Δ) (f : Fin F.length → W),
      (∀ i, F.label i = dot (f i).val lam) ∧
      (∀ i, dot (f i).val mu = dot w.val mu) ∧
      Function.Injective F.label ∧
      (∀ v : W, dot v.val mu = dot w.val mu → ∃ i, F.label i = dot v.val lam) ∧
      F.length = index H Δ lam mu := by
  obtain ⟨F,hF,hs⟩ := TranslationRootCosetFlag.reverse_flag H Δ (B₀) lam mu h hr C hf w
  have hall (i : Fin F.length) : ∃ v : W,
      F.label i = dot v.val lam ∧ dot v.val mu = dot w.val mu := by
    have hp : 0 < F.multiplicity (F.label i) := by
      change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
      rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
      exact ⟨⟨i,rfl⟩⟩
    obtain ⟨v,hv⟩ := hs _ hp.ne'
    refine ⟨v,hv.symm,?_⟩
    by_contra hn
    rw [← hv,hF,ite_eq_right (Ne.symm hn)] at hp
    omega
  choose f hl ht using hall
  have hu (v : W) (hv : dot v.val mu = dot w.val mu) :
      ∃! i, F.label i = dot v.val lam := by
    have hc : Nat.card {i : Fin F.length // F.label i = dot v.val lam} = 1 := by
      change F.multiplicity _ = 1
      rw [hF,ite_eq_left hv.symm]
    obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
    exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩
  have hin : Function.Injective F.label := by
    intro i j hij
    exact (hu (f j) (ht j)).unique (hij.trans (hl j)) (hl j)
  refine ⟨F,f,hl,ht,hin,fun v hv => (hu v hv).exists,?_⟩
  let := Center.rootAutomorphism_finite (rootSystem H)
  rw [← Nat.card_fin F.length]
  refine stabilizer_fiber_card (lam+ρ) (mu+ρ) w f (stabilizer_le H Δ lam mu C hf)
    (fun i => (dot_eq_iff H Δ _ _ _).mp (ht i)) ?_ ?_
  · intro i j hij
    exact hin ((hl i).trans (((dot_eq_iff H Δ _ _ _).mpr hij).trans (hl j).symm))
  · intro v hv
    obtain ⟨i,hi⟩ := (hu v ((dot_eq_iff H Δ _ _ _).mpr hv)).exists
    exact ⟨i,(dot_eq_iff H Δ _ _ _).mp ((hl i).symm.trans hi)⟩

end BGG.TranslationFiber
