import BGG.Weight.WeylBruhat
import BGG.Verma.StrongLinkage

/-! Actual Weyl dot orbits of regular antidominant integral weights and Bruhat direction. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local instance dotBruhatRootNeg : InvolutiveNeg H.root := (rootSystem H).indexNeg

/-- Root and coroot positivity agree for the same actual root-system base. -/
theorem isPos_iff_coroot_isPos (a : H.root) : Δ.IsPos a ↔ Δ.flip.IsPos a := by
  have hflip (i : H.root) : Δ.flip.IsPos (-i) ↔ ¬ Δ.flip.IsPos i := by
    have hf := RootPairing.Base.IsPos.neg_iff_not Δ.flip i
    change Δ.flip.IsPos ((rootSystem H).reflectionPerm i i) ↔ ¬ Δ.flip.IsPos i at hf
    exact hf
  apply Δ.induction_reflect a
  · intro i hi
    change Δ.IsPos (-i) ↔ Δ.flip.IsPos (-i)
    rw [RootPairing.Base.IsPos.neg_iff_not Δ i, hflip i]
    exact not_congr hi
  · intro i hi
    exact iff_of_true (Δ.isPos_of_mem_support hi) (Δ.flip.isPos_of_mem_support hi)
  · intro i j hi hj
    by_cases hij : i = j
    · subst i
      change Δ.IsPos (-j) ↔ Δ.flip.IsPos (-j)
      rw [RootPairing.Base.IsPos.neg_iff_not Δ j, hflip j]
      exact not_congr hi
    by_cases hp : Δ.IsPos i
    · exact iff_of_true (hp.reflectionPerm hj hij) ((hi.mp hp).reflectionPerm hj hij)
    by_cases he : (rootSystem H).reflectionPerm j i = j
    · rw [he]
      exact iff_of_true (Δ.isPos_of_mem_support hj) (Δ.flip.isPos_of_mem_support hj)
    have hn : ¬ Δ.IsPos ((rootSystem H).reflectionPerm j i) := by
      intro ht
      exact hp (by simpa using ht.reflectionPerm hj he)
    have hn' : ¬ Δ.flip.IsPos ((rootSystem H).reflectionPerm j i) := by
      intro ht
      apply hp
      apply hi.mpr
      simpa using ht.reflectionPerm hj he
    exact iff_of_false hn hn'

/-- Minimal input: all shifted simple-coroot values are strictly negative integers. -/
def RegularAntidominantIntegral (lam : H →ₗ[K] K) : Prop :=
  ∀ j : Δ.support, ∃ n : ℕ, 0 < n ∧
    (lam + Center.rho H Δ) ((rootSystem H).coroot j) = -(n : K)

/-- Strict negative integrality propagates from simple coroots to all positive coroots. -/
theorem RegularAntidominantIntegral.positive_coroot {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (a : H.root) (ha : Δ.IsPos a) :
    ∃ n : ℕ, 0 < n ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot a) = -(n : K) := by
  have hp := (isPos_iff_coroot_isPos H Δ a).mp ha
  apply hp.induction_on_add
  · intro j hj
    exact h ⟨j, hj⟩
  · intro i j k hk hi hj
    obtain ⟨n, hn, he⟩ := hi
    obtain ⟨m, hm, hf⟩ := h ⟨j, hj⟩
    refine ⟨n + m, by omega, ?_⟩
    change (rootSystem H).coroot k = (rootSystem H).coroot i + (rootSystem H).coroot j at hk
    rw [hk, map_add, he, hf, Nat.cast_add]
    ring

/-- Every negative coroot has strictly positive integral shifted evaluation. -/
theorem RegularAntidominantIntegral.negative_coroot {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (a : H.root) (ha : ¬ Δ.IsPos a) :
    ∃ n : ℕ, 0 < n ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K) := by
  obtain ⟨n, hn, he⟩ := h.positive_coroot H Δ (-a)
    ((RootPairing.Base.IsPos.neg_iff_not Δ a).mpr ha)
  refine ⟨n, hn, ?_⟩
  change (lam + Center.rho H Δ) ((rootSystem H).coroot ((rootSystem H).reflectionPerm a a)) = _ at he
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, map_neg] at he
  exact neg_injective he

/-- The sign of any coroot is detected by strict positive integral evaluation. -/
theorem RegularAntidominantIntegral.positive_value_iff {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (a : H.root) :
    (∃ n : ℕ, 0 < n ∧ (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) ↔
      ¬ Δ.IsPos a := by
  constructor
  · rintro ⟨n, hn, he⟩ hp
    obtain ⟨m, hm, hf⟩ := h.positive_coroot H Δ a hp
    have hz : (n : ℤ) = -(m : ℤ) := by exact_mod_cast he.symm.trans hf
    omega
  · exact h.negative_coroot H Δ a

/-- The simple-coroot input gives an actual integral highest weight. -/
theorem RegularAntidominantIntegral.integral {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) : Center.IntegralWeight H Δ lam := by
  intro j
  obtain ⟨n, hn, he⟩ := h j
  have hc : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
    (Subtype.ext (generatorBasis_h H Δ j)).symm
  rw [hc, LinearMap.add_apply, Center.rho_coroot] at he
  refine ⟨-(n : ℤ) - 1, ?_⟩
  push_cast
  linear_combination he

/-- Shifted evaluation on a coroot is transported by the inverse actual root permutation. -/
theorem weylDot_coroot (w : W) (lam : H →ₗ[K] K) (a : H.root) :
    (Center.dotAction H Δ w.val lam + Center.rho H Δ) ((rootSystem H).coroot a) =
      (lam + Center.rho H Δ) ((rootSystem H).coroot (σ w⁻¹ a)) := by
  have he := LinearMap.congr_fun₂ w.val.toHom.weight_coweight_transpose
    ((rootSystem H).coroot a) (lam + Center.rho H Δ)
  change (w.val.weightEquiv (lam + Center.rho H Δ)) ((rootSystem H).coroot a) =
    (lam + Center.rho H Δ) (w.val.coweightEquiv ((rootSystem H).coroot a)) at he
  have hc := RootPairing.Hom.coroot_coweightMap_apply (rootSystem H) (rootSystem H) a w.val.toHom
  change w.val.coweightEquiv ((rootSystem H).coroot a) = (rootSystem H).coroot (σ w⁻¹ a) at hc
  rw [hc] at he
  simpa only [Center.dotAction, sub_add_cancel] using he

/-- A positive integral reflection coefficient on the orbit detects an inverse-root inversion. -/
theorem weylDot_positive_coroot_iff {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (w : W) (a : H.root) :
    (∃ n : ℕ, 0 < n ∧
      (Center.dotAction H Δ w.val lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) ↔
        ¬ Δ.IsPos (σ w⁻¹ a) := by
  simp only [weylDot_coroot]
  exact h.positive_value_iff H Δ _

/-- No nonidentity actual Weyl element fixes a strictly antidominant shifted weight. -/
theorem weylDot_stabilizer_eq_one {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (w : W)
    (hw : Center.dotAction H Δ w.val lam = lam) : w = 1 := by
  have he : weylInversions H Δ w⁻¹ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hp, hn⟩ := (mem_weylInversions H Δ w⁻¹ a).mp ha
    obtain ⟨n, hnpos, hval⟩ := (weylDot_positive_coroot_iff H Δ h w a).mpr hn
    rw [hw] at hval
    exact ((h.positive_value_iff H Δ a).mp ⟨n, hnpos, hval⟩) hp
  have hinv := (weylInversions_eq_empty_iff H Δ w⁻¹).mp he
  simpa using congrArg Inv.inv hinv

/-- The actual Weyl dot orbit is freely parametrized by the Weyl group. -/
theorem weylDot_injective {lam : H →ₗ[K] K} (h : RegularAntidominantIntegral H Δ lam) :
    Function.Injective (fun w : W => Center.dotAction H Δ w.val lam) := by
  intro u v huv
  change Center.dotAction H Δ u.val lam = Center.dotAction H Δ v.val lam at huv
  have he : Center.dotAction H Δ (u⁻¹ * v).val lam = lam := by
    change Center.dotAction H Δ (u.val⁻¹ * v.val) lam = lam
    rw [Center.dotAction_mul, ← huv, ← Center.dotAction_mul, inv_mul_cancel, Center.dotAction_one]
  have hg := weylDot_stabilizer_eq_one H Δ h (u⁻¹ * v) he
  exact inv_mul_eq_one.mp hg



/-- Every root reflection is equal to its inverse in the actual Weyl group. -/
@[simp] theorem weylReflection_inv (a : H.root) :
    (RootPairing.weylGroup.ofIdx (rootSystem H) a)⁻¹ =
      RootPairing.weylGroup.ofIdx (rootSystem H) a := by
  apply Subtype.ext
  exact RootPairing.Equiv.reflection_inv (rootSystem H) a

/-- Left reflection descents are detected by the inverse permutation of the root. -/
theorem weylLength_reflection_mul_lt_iff (w : W) (a : H.root) (ha : Δ.IsPos a) :
    weylLength H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) a * w) < weylLength H Δ w ↔
      ¬ Δ.IsPos (σ w⁻¹ a) := by
  rw [← weylLength_inv H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) a * w), mul_inv_rev,
    weylReflection_inv, ← weylLength_inv H Δ w]
  exact weylLength_mul_reflection_lt_iff H Δ w⁻¹ a ha

/-- Any left positive-root reflection ascent is one of the actual Bruhat steps. -/
theorem weylBruhatStep_reflection_mul (w : W) (a : H.root) (ha : Δ.IsPos a)
    (hl : weylLength H Δ w < weylLength H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) a * w)) :
    WeylBruhatStep H Δ w (RootPairing.weylGroup.ofIdx (rootSystem H) a * w) := by
  have hp : Δ.IsPos (σ w⁻¹ a) := by
    by_contra hn
    exact Nat.lt_asymm hl ((weylLength_reflection_mul_lt_iff H Δ w a ha).mpr hn)
  refine ⟨σ w⁻¹ a, hp, ?_, hl⟩
  rw [weyl_reflection_conjugate]
  group

/-- A left root descent produces the correctly directed positive-integral strong-linkage step. -/
theorem strongLinkageStep_of_weyl_reflection_descent {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (w : W) (a : H.root) (ha : Δ.IsPos a)
    (hl : weylLength H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) a * w) < weylLength H Δ w) :
    Verma.StrongLinkageStep H Δ
      (Center.dotAction H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) a * w).val lam)
      (Center.dotAction H Δ w.val lam) := by
  obtain ⟨n, hn, hv⟩ := (weylDot_positive_coroot_iff H Δ h w a).mpr
    ((weylLength_reflection_mul_lt_iff H Δ w a ha).mp hl)
  refine ⟨a, ha, n, hn, hv, ?_⟩
  change Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a * w.val) lam = _
  rw [Center.dotAction_mul, Verma.rootDotWeight_eq, hv]

/-- Each Bruhat step maps to a directed strong-linkage step on the actual dot orbit. -/
theorem weylBruhatStep_strongLinkageStep {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) {u v : W} (huv : WeylBruhatStep H Δ u v) :
    Verma.StrongLinkageStep H Δ (Center.dotAction H Δ u.val lam) (Center.dotAction H Δ v.val lam) := by
  obtain ⟨b, hb, rfl, hl⟩ := huv
  have hp : Δ.IsPos (σ u b) := by
    by_contra hn
    exact Nat.lt_asymm hl (weylLength_mul_reflection_lt_of_not_isPos H Δ u b hb hn)
  have he : RootPairing.weylGroup.ofIdx (rootSystem H) (σ u b) *
      (u * RootPairing.weylGroup.ofIdx (rootSystem H) b) = u := by
    rw [weyl_reflection_conjugate]
    calc
      _ = u * (RootPairing.weylGroup.ofIdx (rootSystem H) b *
        RootPairing.weylGroup.ofIdx (rootSystem H) b) := by group
      _ = u := by rw [weylReflection_mul_self, mul_one]
  have hs := strongLinkageStep_of_weyl_reflection_descent H Δ h
    (u * RootPairing.weylGroup.ofIdx (rootSystem H) b) (σ u b) hp (by rw [he]; exact hl)
  simpa only [he] using hs

/-- A directed step ending on the dot orbit lifts to an actual Bruhat step. -/
theorem strongLinkageStep_weylDot_lift {lam μ : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (w : W)
    (hs : Verma.StrongLinkageStep H Δ μ (Center.dotAction H Δ w.val lam)) :
    ∃ u : W, WeylBruhatStep H Δ u w ∧ μ = Center.dotAction H Δ u.val lam := by
  obtain ⟨a, ha, n, hn, hv, hμ⟩ := hs
  have hl := (weylLength_reflection_mul_lt_iff H Δ w a ha).mpr
    ((weylDot_positive_coroot_iff H Δ h w a).mp ⟨n, hn, hv⟩)
  refine ⟨RootPairing.weylGroup.ofIdx (rootSystem H) a * w, ?_, ?_⟩
  · have hd := weylBruhatStep_reflection_mul H Δ
      (RootPairing.weylGroup.ofIdx (rootSystem H) a * w) a ha
      (by simpa only [← mul_assoc, weylReflection_mul_self, one_mul] using hl)
    simpa only [← mul_assoc, weylReflection_mul_self, one_mul] using hd
  · change μ = Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a * w.val) lam
    rw [Center.dotAction_mul, Verma.rootDotWeight_eq, hv]
    exact hμ

/-- Bruhat comparison implies actual directed strong linkage on this dot orbit. -/
theorem strongLinkage_of_weylBruhatLE {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) {u v : W} (huv : WeylBruhatLE H Δ u v) :
    Verma.StrongLinkage H Δ (Center.dotAction H Δ u.val lam) (Center.dotAction H Δ v.val lam) := by
  induction huv with
  | refl => exact .refl
  | tail hstep hs ih => exact ih.tail (weylBruhatStep_strongLinkageStep H Δ h hs)

/-- Every directed chain ending on the orbit lifts to a Bruhat chain in the actual Weyl group. -/
theorem strongLinkage_weylDot_lift {lam μ ν : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (hs : Verma.StrongLinkage H Δ μ ν)
    (w : W) (hν : ν = Center.dotAction H Δ w.val lam) :
    ∃ u : W, WeylBruhatLE H Δ u w ∧ μ = Center.dotAction H Δ u.val lam := by
  induction hs generalizing w with
  | refl => exact ⟨w, .refl, hν⟩
  | @tail ν η hchain hstep ih =>
    rw [hν] at hstep
    obtain ⟨v, hv, he⟩ := strongLinkageStep_weylDot_lift H Δ h w hstep
    obtain ⟨u, hu, hμ⟩ := ih v he
    exact ⟨u, hu.tail hv, hμ⟩

/-- Humphreys §5.2: for a regular antidominant integral basepoint, Bruhat order is strong linkage. -/
theorem weylBruhatLE_iff_strongLinkage {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (u v : W) :
    WeylBruhatLE H Δ u v ↔
      Verma.StrongLinkage H Δ (Center.dotAction H Δ u.val lam) (Center.dotAction H Δ v.val lam) := by
  constructor
  · exact strongLinkage_of_weylBruhatLE H Δ h
  · intro hs
    obtain ⟨w, hw, he⟩ := strongLinkage_weylDot_lift H Δ h hs v rfl
    have huw := weylDot_injective H Δ h he
    rwa [huw]

/-- A regular antidominant dot orbit is genuinely in bijection with the actual Weyl group. -/
def regularAntidominantDotOrbitEquiv {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) :
    W ≃ Set.range (fun w : W => Center.dotAction H Δ w.val lam) :=
  Equiv.ofInjective _ (weylDot_injective H Δ h)




/-- The minimal simple-coroot hypothesis implies actual dot regularity on every root hyperplane. -/
theorem RegularAntidominantIntegral.shifted_coroot_ne_zero {lam : H →ₗ[K] K}
    (h : RegularAntidominantIntegral H Δ lam) (a : H.root) :
    (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ 0 := by
  by_cases hp : Δ.IsPos a
  · obtain ⟨n, hn, he⟩ := h.positive_coroot H Δ a hp
    rw [he]
    exact neg_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hn))
  · obtain ⟨n, hn, he⟩ := h.negative_coroot H Δ a hp
    rw [he]
    exact_mod_cast (Nat.ne_of_gt hn)

end BGG.Weight
