import BGG.Verma.RootCosetSocle
import BGG.Verma.FiniteSimpleRationalNorm
import BGG.Verma.SimplicityCriterion
import BGG.Weight.RationalWeylFaceSign
import BGG.Weight.RationalRootBaseTransport
import BGG.Weight.LongestWeyl
import BGG.Weight.DominantDotBruhat

/-! Reduced-word Verma embeddings for shifted dominant integral weights. -/

noncomputable section

namespace BGG.Verma.ShiftedDominantEmbeddings

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight.RationalRootBaseTransport Weight.RationalWeylDistance Weight.RationalWeylInvariantForm
open Verma.FiniteSimpleRationalNorm BGG.RootWords

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "Φ" => rootSystem H
local notation "P" => rationalPairing H
local notation "B" => Weight.RationalRootBaseTransport.base (rootSystem H) Δ
local notation "ρ" => Center.rho H Δ
local notation "Word" => List Δ.support
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "dot[" w "]" => Center.dotAction H Δ (Subtype.val w) lam

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- A shifted dominant integral weight has a natural value on each positive coroot. -/
theorem positive_coroot_nat (h : DominantIntegral H Δ (lam+ρ)) (a : H.root) (ha : Δ.IsPos a) :
    ∃ n : ℕ, (lam+ρ) ((Φ).coroot a) = (n : K) := by
  let hint := Center.integralWeight_of_dominantIntegral H Δ h
  let x := rationalWeight H Δ (lam+ρ) hint
  have hx : Closed (P) (B) x := by
    intro i
    obtain ⟨n,hn⟩ := h i
    have hc : (Φ).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    have he : (P).coroot' i x = (n : ℚ) := FaithfulSMul.algebraMap_injective ℚ K
      (by rw [cast_coroot,map_natCast]; exact hc ▸ hn)
    rw [he]
    positivity
  have hnonneg := nonneg_on_positive (P) (B) hx
    ((Weight.RationalRootBaseTransport.isPos_iff (Φ) Δ a).mpr ha)
  obtain ⟨z,hz⟩ := integralWeight_coroot H Δ (lam+ρ) hint a
  have he : (P).coroot' a x = (z : ℚ) := FaithfulSMul.algebraMap_injective ℚ K
    (by rw [cast_coroot,map_intCast]; exact hz)
  rw [he] at hnonneg
  have hz0 : 0 ≤ z := by exact_mod_cast hnonneg
  refine ⟨z.toNat,hz.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hz0).symm

/-- The next reflection in a reduced expression has a nonnegative integral shifted coroot value. -/
theorem reduced_step_coroot (h : DominantIntegral H Δ (lam+ρ)) (i : Δ.support) (a : Word)
    (ha : ∀ b : Word, word (Φ) Δ b = word (Φ) Δ (i::a) → (i::a).length ≤ b.length) :
    ∃ n : ℕ, (dot[word (Φ) Δ a]+ρ) ((Φ).coroot i) = (n : K) := by
  let g := word (Φ) Δ a
  have hp := minimal_head_positive (Φ) Δ i a ha
  obtain ⟨n,hn⟩ := positive_coroot_nat H Δ lam h ((Φ).weylGroupToPerm g⁻¹ i) hp
  refine ⟨n,?_⟩
  have hc := coroot_smul (Φ) g (lam+ρ) i
  have hc' : (g.val.weightEquiv (lam+ρ)) ((Φ).coroot i) = (n : K) := hc.trans hn
  simpa only [Center.dotAction,sub_add_cancel] using hc'

/-- The adjacent terms of every reduced expression are related by genuine Verma embeddings. -/
theorem reduced_step_embeds (h : DominantIntegral H Δ (lam+ρ)) (i : Δ.support) (a : Word)
    (ha : ∀ b : Word, word (Φ) Δ b = word (Φ) Δ (i::a) → (i::a).length ≤ b.length) :
    Embeds H Δ (dot[word (Φ) Δ (i::a)]) (dot[word (Φ) Δ a]) := by
  let v := word (Φ) Δ a
  obtain ⟨n,hn⟩ := reduced_step_coroot H Δ lam h i a ha
  have he : dot[word (Φ) Δ (i::a)] = dot[v] - (n : K) • (Φ).root i := by
    change Center.dotAction H Δ _ lam = _
    rw [word_cons]
    change Center.dotAction H Δ (RootPairing.Equiv.reflection (Φ) i * v.val) lam = _
    rw [Center.dotAction_mul,rootDotWeight_eq,hn]
  rw [he]
  exact embeds_positive_root H Δ (dot[v]) i (Δ.isPos_of_mem_support i.property) n hn

/-- The whole reduced word gives a composite actual embedding into the starting Verma. -/
theorem reduced_word_embeds (h : DominantIntegral H Δ (lam+ρ)) (a : Word)
    (ha : ∀ b : Word, word (Φ) Δ b = word (Φ) Δ a → a.length ≤ b.length) :
    Embeds H Δ (dot[word (Φ) Δ a]) lam := by
  induction a with
  | nil =>
    simpa only [word_nil,Subgroup.coe_one,Center.dotAction_one] using Embeds.refl H Δ lam
  | cons i a ih =>
    exact Embeds.trans H Δ (reduced_step_embeds H Δ lam h i a ha)
      (ih (minimal_tail (Φ) Δ i a ha))

/-- Every orbit label of a shifted dominant integral weight embeds by any reduced word. -/
theorem orbit_embeds (h : DominantIntegral H Δ (lam+ρ)) (w : W) :
    Embeds H Δ (dot[w]) lam := by
  obtain ⟨a,ha,hmin⟩ := exists_minimal_word (Φ) Δ w
  rw [← ha]
  exact reduced_word_embeds H Δ lam h a (by simpa only [ha] using hmin)

/-- For an ordinary dominant integral source, each adjacent reduced-word embedding is proper. -/
theorem reduced_step_proper (h : DominantIntegral H Δ lam) (hshift : DominantIntegral H Δ (lam+ρ))
    (i : Δ.support) (a : Word)
    (ha : ∀ b : Word, word (Φ) Δ b = word (Φ) Δ (i::a) → (i::a).length ≤ b.length) :
    ∃ f : Space H Δ (dot[word (Φ) Δ (i::a)]) →ₗ[U] Space H Δ (dot[word (Φ) Δ a]),
      Function.Injective f ∧ ¬ Function.Surjective f := by
  obtain ⟨f,hf⟩ := reduced_step_embeds H Δ lam hshift i a ha
  refine ⟨f,hf,fun hs => ?_⟩
  have he := highestWeight_eq_of_equiv H Δ (LinearEquiv.ofBijective f ⟨hf,hs⟩)
  have hw := Weight.dominant_weylDot_injective H Δ h he
  have hb := ha a hw.symm
  simp only [List.length_cons] at hb
  omega

/-- The longest translate of a shifted dominant integral weight is antidominant. -/
theorem longest_antidominant (h : DominantIntegral H Δ (lam+ρ)) :
    ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (dot[RootWords.longest (Φ) Δ]+ρ) ((Φ).coroot a) ≠ (n : K) := by
  intro a ha n hn hval
  let w := RootWords.longest (Φ) Δ
  let b := (Φ).weylGroupToPerm w⁻¹ a
  have hmax (v : W) : RootWords.length (Φ) Δ v ≤ RootWords.length (Φ) Δ w⁻¹ := by
    rw [RootWords.length_inv]
    exact RootWords.length_longest (Φ) Δ v
  have hb : ¬ Δ.IsPos b := by
    apply fun hp => (RootWords.sign_of_max_length (Φ) Δ w⁻¹ hmax a).mp hp ha
  letI := (Φ).indexNeg
  have hbn := (RootPairing.Base.IsPos.neg_iff_not Δ b).mpr hb
  obtain ⟨m,hm⟩ := positive_coroot_nat H Δ lam h (-b) hbn
  have hc := RootWords.coroot_smul (Φ) w (lam+ρ) a
  change ((w.val.weightEquiv (lam+ρ)) ((Φ).coroot a)) = (lam+ρ) ((Φ).coroot b) at hc
  have hval' : ((w.val.weightEquiv (lam+ρ)) ((Φ).coroot a)) = (n:K) := by
    simpa only [Center.dotAction,sub_add_cancel] using hval
  change (lam+ρ) ((Φ).coroot ((Φ).reflectionPerm b b)) = (m:K) at hm
  rw [RootPairing.coroot_reflectionPerm,(Φ).coreflection_apply_self,map_neg,← hc,hval'] at hm
  have he : ((m+n:ℕ):K) = 0 := by
    rw [Nat.cast_add,← hm,neg_add_cancel]
  exact (Nat.cast_ne_zero.mpr (by omega : m+n≠0)) he

/-- The longest translate is simple and any actual simple submodule is its Verma module. -/
theorem longest_socle (h : DominantIntegral H Δ (lam+ρ))
    (T : Submodule U (Space H Δ lam)) (hT : IsAtom T) :
    Nonempty (Space H Δ (dot[RootWords.longest (Φ) Δ]) ≃ₗ[U] T) := by
  let ν := dot[RootWords.longest (Φ) Δ]
  letI := (simple_iff_no_positive_wall H Δ ν).mpr (longest_antidominant H Δ lam h)
  obtain ⟨f,hf⟩ := orbit_embeds H Δ lam h (RootWords.longest (Φ) Δ)
  let e := LinearEquiv.ofInjective f hf
  have hF : IsAtom f.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  obtain ⟨S,hS,hLeast⟩ := exists_least_simple_submodule H Δ lam
  have hSF : S = f.range := (hF.le_iff_eq hS.ne_bot).mp (hLeast f.range hF.ne_bot)
  have hST : S = T := (hT.le_iff_eq hS.ne_bot).mp (hLeast T hT.ne_bot)
  exact ⟨e.trans (LinearEquiv.ofEq _ _ (hSF.symm.trans hST))⟩

end BGG.Verma.ShiftedDominantEmbeddings

