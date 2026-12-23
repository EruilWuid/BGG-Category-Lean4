import BGG.Verma.WeakBGGRegularResolution
import BGG.Verma.WeakBGGTensorVermaFlags
import BGG.CategoryO.CentralProjectionFullFlag
import BGG.CategoryO.SameLengthVermaFlags

noncomputable section
namespace BGG.Verma.WeakBGGRegularSplitting
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
open WeakBGGRegularResolution
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
attribute [local instance] WeakBGGRegularResolution.termSMul WeakBGGRegularResolution.termModule
  WeakBGGRegularResolution.termTower WeakBGGRegularResolution.termComm
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
set_option maxHeartbeats 1600000
/-- The projected term as an actual object of category O. -/
def termObj (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Term H Δ lam n),
    CategoryODuality.property_of_membership H _ ((term_mem H Δ lam hlam n).submodule _)⟩

/-- The projection retains exactly the dot-orbit labels of the given Weyl length. -/
theorem exists_regularFlag (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    ∃ F : VermaFiltration (M := Term H Δ lam n) H Δ,
      (∀ w : (rootSystem H).weylGroup, F.multiplicity (dotAction H Δ w.val lam) =
        if n = RootWords.length (rootSystem H) Δ w then 1 else 0) ∧
      ∀ μ, 0 < F.multiplicity μ → ∃ w : (rootSystem H).weylGroup,
        dotAction H Δ w.val lam = μ ∧ RootWords.length (rootSystem H) Δ w = n := by
  obtain ⟨G,_,_,hg⟩ := WeakBGGTensorVermaFlags.exists_flag H Δ lam hlam n
  obtain ⟨F,hF⟩ := CentralProjectionFullFlag.exists_projectedFlag H Δ (character H Δ lam)
    (term_mem H Δ lam hlam n) G
  have hw (w : (rootSystem H).weylGroup) : F.multiplicity (dotAction H Δ w.val lam) =
      if n = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
    rw [hF, if_pos (funext fun z => (centralCharacter_weyl_dotAction H Δ w lam z).symm)]
    exact hg w
  refine ⟨F,hw,?_⟩
  intro μ hp
  have hc : character H Δ lam = (centralCharacter H Δ μ : _ → K) := by
    by_contra hn
    rw [hF,if_neg hn] at hp
    omega
  obtain ⟨w,hwμ⟩ := (centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp
    (AlgHom.ext fun z => (congrFun hc z).symm)
  refine ⟨w,hwμ,?_⟩
  rw [← hwμ,hw] at hp
  split at hp <;> omega

/-- The actual term splits into its ordered Verma factors. The displayed equivalence indexes
them bijectively by all Weyl elements of length n, also when that layer is empty. -/
theorem exists_orderedSum (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam) (n : ℕ) :
    ∃ F : VermaFiltration (M := (termObj H Δ lam hlam n).obj) H Δ,
      ∃ e : Fin F.length ≃ {w : (rootSystem H).weylGroup // RootWords.length (rootSystem H) Δ w = n},
      (∀ i, F.label i = dotAction H Δ (e i).val.val lam) ∧
      Nonempty (termObj H Δ lam hlam n ≅
        SameLengthVermaFlags.factorSum H Δ (termObj H Δ lam hlam n) F F.length le_rfl) := by
  classical
  obtain ⟨F,hF,hs⟩ := exists_regularFlag H Δ lam hlam n
  let Wn := {w : (rootSystem H).weylGroup // RootWords.length (rootSystem H) Δ w = n}
  have h (i : Fin F.length) : ∃ w : Wn, dotAction H Δ w.val.val lam = F.label i := by
    obtain ⟨w,hw,hlen⟩ := hs (F.label i) (by
      change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
      rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
      exact ⟨⟨i,rfl⟩⟩)
    exact ⟨⟨w,hlen⟩,hw⟩
  choose f hf using h
  have hu (w : Wn) : ∃! i : Fin F.length, F.label i = dotAction H Δ w.val.val lam := by
    have hc : Nat.card {i : Fin F.length // F.label i = dotAction H Δ w.val.val lam} = 1 := by
      change F.multiplicity _ = 1
      rw [hF,if_pos w.property.symm]
    obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
    exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j hij
      have hi := (hf i).symm
      have hj : F.label j = dotAction H Δ (f i).val.val lam := by rw [hij]; exact (hf j).symm
      exact (hu (f i)).unique hi hj
    · intro w
      obtain ⟨i,hi,_⟩ := hu w
      refine ⟨i,Subtype.ext ?_⟩
      exact Weight.dominant_weylDot_injective H Δ hlam ((hf i).trans hi)
  let e : Fin F.length ≃ Wn := Equiv.ofBijective f hb
  refine ⟨F,e,fun i => (hf i).symm,?_⟩
  refine ⟨SameLengthVermaFlags.isoFactorSum H Δ (termObj H Δ lam hlam n) F lam hlam
    (fun i => (f i).val) (fun i => (hf i).symm) ?_⟩
  intro i j
  rw [Weight.weylLength_eq_card_inversions,Weight.weylLength_eq_card_inversions]
  change (RootWords.inversions (rootSystem H) Δ (f i).val).card =
    (RootWords.inversions (rootSystem H) Δ (f j).val).card
  rw [← RootWords.length_eq_card_inversions,← RootWords.length_eq_card_inversions,
    (f i).property,(f j).property]
end BGG.Verma.WeakBGGRegularSplitting
