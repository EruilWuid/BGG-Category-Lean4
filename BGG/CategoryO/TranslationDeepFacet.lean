import BGG.CategoryO.TranslationLargeShift
import BGG.CategoryO.CentralCosetGlue
import BGG.CategoryO.JointFiberLinkage

/-! Each coset has an antidominant label. Pulling a large negative
rho shift back from that label does not change the regular relative
facet of the source. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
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

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

local notation "Φ" => rootSystem H
local notation "cr" => RootPairing.coroot (rootSystem H)
local notation "dom" => DominantIntegral H Δ
local notation "rep" => TranslationFunctors.representative H Δ
local notation "B" => Weight.RationalIntegralSubsystem.base H Δ
local notation "G" => generatorBasis H Δ

open TranslationRootCosetSingleWall Jantzen.Deformation
local notation "anti" => ShiftedAntidominant H Δ
local notation "reg" => ShiftedRegularAntidominant H Δ
local notation "Λ" => FiniteCharacter.integralLattice H Δ
local notation "idx" => RootPairing.weylGroupToPerm (rootSystem H)


theorem choose_bottom (lam : Wt) (r : Cosets H Δ lam) :
    ∃ v : W, q (dot v.val lam) = r.val ∧ anti (dot v.val lam) := by
  obtain ⟨w,hw⟩ := r.property
  obtain ⟨z,⟨hz,ha⟩,_⟩ := CategoryO.existsUnique_antidominant_linked H Δ (dot w.val lam)
  obtain ⟨hc,hq⟩ := (CategoryO.indecomposableLinkage_iff_central_and_coset H Δ z _).mp hz
  have he : χ z = χ lam := hc.trans (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  obtain ⟨v,hv⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ z lam).mp he
  rw [← hv] at ha hq
  exact ⟨v,hq.trans hw,ha⟩

omit [IsAlgClosed K] in
theorem shifted_pairing (v : W) (lam : Wt) (a : H.root) :
    (dot v.val lam + ρ) (cr (idx v a)) = (lam+ρ) (cr a) := by
  rw [Center.dotAction,sub_add_cancel]
  exact v.val.coroot'_weightEquiv a _

omit [IsAlgClosed K] in
theorem deep_positive (lam : Wt) (v : W) (hv : anti (dot v.val lam)) (n : ℕ)
    (a : H.root) (m : ℕ) (hm : 0 < m) (ha : (lam+ρ) (cr a) = (m:K)) :
    ∃ k : ℕ, 0 < k ∧ (deep H Δ lam v n + ρ) (cr a) = (k:K) := by
  have hn : ¬ Δ.IsPos (idx v a) :=
    fun hp => hv (idx v a) hp m hm ((shifted_pairing H Δ v lam a).trans ha)
  obtain ⟨k,_,he⟩ := rho_neg H Δ _ hn
  have ht := shifted_pairing H Δ v (deep H Δ lam v n) a
  rw [deep_dot,sub_add_eq_add_sub,LinearMap.sub_apply,shifted_pairing,ha,
    LinearMap.smul_apply,nsmul_eq_mul,he] at ht
  refine ⟨m+n*k,by omega,?_⟩
  rw [← ht,Nat.cast_add,Nat.cast_mul]
  ring

theorem positive_at_negative (lam : Wt) (hr : reg lam) (a : H.root)
    (hi : IntegralRoot H (lam+ρ) a) (ha : ¬ Δ.IsPos a) :
    ∃ k : ℕ, 0 < k ∧ (lam+ρ) (cr a) = (k:K) := by
  apply (shiftedRegularAntidominant_positive_value_iff H Δ lam hr ⟨a,hi⟩).mpr
  exact fun hp => ha ((integralAmbientBase_isPos_iff H Δ _ ⟨a,hi⟩).mp hp)

theorem deep_faces (lam : Wt) (hr : reg lam) (v : W) (hv : anti (dot v.val lam)) (n : ℕ) :
    let t := deep H Δ lam v n
    (∃ B₁ : (system H (lam+ρ)).Base, InFace H Δ lam t B₁) ∧
      ∃ B₂ : (system H (t+ρ)).Base, InFace H Δ t lam B₂ := by
  let t := deep H Δ lam v n
  have hI : ∀ a : H.root, IntegralRoot H (t+ρ) a → IntegralRoot H (lam+ρ) a := by
    intro a hi
    obtain ⟨z,hz⟩ := hi
    obtain ⟨k,hk⟩ := Verma.integralWeight_coroot H Δ (lam-t) (deep_integral H Δ lam v n) a
    refine ⟨z+k,?_⟩
    rw [show lam+ρ = (t+ρ)+(lam-t) by abel,LinearMap.add_apply,hz,hk,Int.cast_add]
  have hp (a : H.root) (hi : IntegralRoot H (lam+ρ) a) (ha : ¬ Δ.IsPos a) :
      (∃ m : ℕ, 0 < m ∧ (lam+ρ) (cr a) = (m:K)) ∧
      (∃ m : ℕ, 0 < m ∧ (t+ρ) (cr a) = (m:K)) := by
    obtain ⟨m,hm,he⟩ := positive_at_negative H Δ lam hr a hi ha
    exact ⟨⟨m,hm,he⟩,deep_positive H Δ lam v hv n a m hm he⟩
  obtain ⟨B₁,h₁⟩ := exists_opposite_base H Δ lam
  obtain ⟨B₂,h₂⟩ := exists_opposite_base H Δ t
  have h₃ (i : B₁.support) := hp i.val.val i.val.property (h₁ _ (B₁.isPos_of_mem_support i.property))
  have h₄ (i : B₂.support) := hp i.val.val (hI _ i.val.property) (h₂ _ (B₂.isPos_of_mem_support i.property))
  refine ⟨⟨B₁,?_,?_,?_⟩,⟨B₂,?_,?_,?_⟩⟩
  · exact fun i => ⟨(h₃ i).1.choose,(h₃ i).1.choose_spec.2⟩
  · exact fun i => ⟨(h₃ i).2.choose,(h₃ i).2.choose_spec.2⟩
  · intro i hi
    obtain ⟨m,hm,he⟩ := (h₃ i).1
    exact (Nat.cast_ne_zero.mpr hm.ne' (he.symm.trans hi)).elim
  · exact fun i => ⟨(h₄ i).2.choose,(h₄ i).2.choose_spec.2⟩
  · exact fun i => ⟨(h₄ i).1.choose,(h₄ i).1.choose_spec.2⟩
  · intro i hi
    obtain ⟨m,hm,he⟩ := (h₄ i).2
    exact (Nat.cast_ne_zero.mpr hm.ne' (he.symm.trans hi)).elim

end BGG.TranslationComposition
