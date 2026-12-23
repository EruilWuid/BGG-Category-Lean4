import BGG.Jantzen.ActualCharacterSum
import BGG.Verma.SubmoduleMultiplicity
import BGG.CategoryO.MultiplicitySums
import BGG.Weight.DotBruhat

/-! The exact Jantzen filtration length on any regular integral antidominant Weyl orbit. -/
noncomputable section
namespace BGG.Jantzen.Deformation
open LieAlgebra.IsKilling BGG.Weight
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := BGG.enveloping_isNoetherianRing
local notation "W" => RootPairing.weylGroup (rootSystem H)

/-- Positive walls of an orbit weight are exactly the inverse Weyl inversions. -/
def positiveWallInversionEquiv {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W) :
    PositiveWall H Δ (Center.dotAction H Δ w.val lam) ≃
      {a : H.root // a ∈ weylInversions H Δ w⁻¹} where
  toFun a := ⟨a.val.val, (mem_weylInversions H Δ w⁻¹ a.val.val).mpr
    ⟨a.val.property, (weylDot_positive_coroot_iff H Δ hlam w a.val.val).mp a.property⟩⟩
  invFun a := ⟨⟨a.val, ((mem_weylInversions H Δ w⁻¹ a.val).mp a.property).1⟩,
    (weylDot_positive_coroot_iff H Δ hlam w a.val).mpr
      ((mem_weylInversions H Δ w⁻¹ a.val).mp a.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of actual positive walls is the actual Weyl length. -/
theorem card_positiveWall_eq_length {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W) :
    Fintype.card (PositiveWall H Δ (Center.dotAction H Δ w.val lam)) = weylLength H Δ w := by
  rw [Fintype.card_congr (positiveWallInversionEquiv H Δ hlam w), Fintype.card_coe,
    ← weylLength_eq_card_inversions, weylLength_inv]

/-- Actual composition multiplicity in the nth Jantzen submodule of a displayed Verma module. -/
def jantzenMultiplicity (lam : H →ₗ[K] K) (w : W) (n : ℕ)
    (ν : H →ₗ[K] K) : ℤ :=
  BGG.characterMultiplicity H Δ
    ((BGG.Verma.isInCategoryO H Δ (Center.dotAction H Δ w.val lam)).submodule
      (reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n)) ν

/-- A zero actual filtration submodule has zero composition multiplicities. -/
theorem jantzenMultiplicity_eq_zero_of_eq_bot (lam : H →ₗ[K] K) (w : W) (n : ℕ)
    (hn : reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n = ⊥)
    (ν : H →ₗ[K] K) : jantzenMultiplicity H Δ lam w n ν = 0 := by
  haveI : Subsingleton (reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n) := by
    rw [hn]; infer_instance
  have hc : BGG.formalCharacter H (reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n) = 0 := by
    funext χ
    simp [BGG.formalCharacter, BGG.weightCharacter, Module.finrank_zero_of_subsingleton]
  unfold jantzenMultiplicity BGG.characterMultiplicity
  have hz : (⟨BGG.formalCharacter H (reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n),
      ((BGG.Verma.isInCategoryO H Δ (Center.dotAction H Δ w.val lam)).submodule _).formalCharacter_mem_characterLattice H Δ⟩ : BGG.characterLattice H Δ) = 0 := Subtype.ext hc
  rw [hz, map_zero]
  rfl

/-- The antidominant multiplicity detects whether the actual filtration submodule is nonzero. -/
theorem jantzenMultiplicity_bottom {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W) (n : ℕ) :
    jantzenMultiplicity H Δ lam w n lam =
      if reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n = ⊥ then 0 else 1 := by
  split_ifs with hn
  · exact jantzenMultiplicity_eq_zero_of_eq_bot H Δ lam w n hn lam
  · exact BGG.Verma.regularAntidominant_submodule_multiplicity H Δ hlam
      w _ hn

/-- Taking the antidominant coefficient of the actual character sum counts all positive walls. -/
theorem actual_jantzen_bottom_sum {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W)
    (N : ℕ) (hN : ∀ n, N ≤ n → reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n = ⊥) :
    (∑ n ∈ Finset.range N, jantzenMultiplicity H Δ lam w (n+1) lam) = (weylLength H Δ w : ℤ) := by
  let μ := Center.dotAction H Δ w.val lam
  let M (n : Fin N) := reducedFiltration H Δ μ (n.val+1)
  let V (a : PositiveWall H Δ μ) := BGG.Verma.Space H Δ (wallReflectedWeight H Δ μ a)
  have hM (n : Fin N) := (BGG.Verma.isInCategoryO H Δ μ).submodule (M n)
  have hV (a : PositiveWall H Δ μ) := BGG.Verma.isInCategoryO H Δ (wallReflectedWeight H Δ μ a)
  have hs := BGG.characterMultiplicity_sum_eq_of_character_sum_eq H Δ
    (fun n : Fin N => ↥(M n)) V hM hV (by
      change (∑ n : Fin N, BGG.formalCharacter H (reducedFiltration H Δ μ (n.val+1))) =
        ∑ a : PositiveWall H Δ μ, BGG.Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a)
      rw [Fin.sum_univ_eq_sum_range (fun n => BGG.formalCharacter H (reducedFiltration H Δ μ (n+1))) N]
      exact actual_character_sum_of_bound H Δ μ N hN)
  have he := congrArg (fun c => c lam) hs
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at he
  have hb (a : PositiveWall H Δ μ) : BGG.characterMultiplicity H Δ (hV a) lam = 1 := by
    have hew : wallReflectedWeight H Δ μ a =
        Center.dotAction H Δ (RootPairing.weylGroup.ofIdx (rootSystem H) (wallRoot H Δ μ a) * w).val lam := by
      change Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) (wallRoot H Δ μ a))
        (Center.dotAction H Δ w.val lam) = _
      rw [show (RootPairing.weylGroup.ofIdx (rootSystem H) (wallRoot H Δ μ a) * w).val =
        RootPairing.Equiv.reflection (rootSystem H) (wallRoot H Δ μ a) * w.val from rfl,
        Center.dotAction_mul]
    change BGG.characterMultiplicity H Δ (BGG.Verma.isInCategoryO H Δ (wallReflectedWeight H Δ μ a)) lam = 1
    have hr := congrArg (fun χ => BGG.characterMultiplicity H Δ (BGG.Verma.isInCategoryO H Δ χ) lam) hew
    rw [hr]
    exact BGG.Verma.regularAntidominant_compositionMultiplicity_eq_one H Δ hlam _
  change (∑ n : Fin N, jantzenMultiplicity H Δ lam w (n.val+1) lam) = _ at he
  rw [Fin.sum_univ_eq_sum_range (fun n => jantzenMultiplicity H Δ lam w (n+1) lam) N] at he
  rw [he]
  simp_rw [hb]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact congrArg (fun n : ℕ => (n : ℤ)) (card_positiveWall_eq_length H Δ hlam w)

/-- Every regular integral orbit Verma filtration has exactly its Weyl length many positive nonzero terms. -/
theorem actual_jantzen_ne_bot_iff {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W) (n : ℕ) :
    reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n ≠ ⊥ ↔ n ≤ weylLength H Δ w := by
  let J := reducedFiltration H Δ (Center.dotAction H Δ w.val lam)
  obtain ⟨N,hN,hterm,_⟩ := actual_character_sum H Δ (Center.dotAction H Δ w.val lam)
  have hex : ∃ k, J k = ⊥ := ⟨N,hterm N le_rfl⟩
  let k := Nat.find hex
  have hk : J k = ⊥ := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex (hterm N le_rfl)
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hz : (⊤ : Submodule (UniversalEnvelopingAlgebra K L)
        (BGG.Verma.Space H Δ (Center.dotAction H Δ w.val lam))) = ⊥ := by
      simpa only [hk0,J,reducedFiltration_zero] using hk
    exact top_ne_bot hz
  have hiff (m : ℕ) : J m ≠ ⊥ ↔ m < k := by
    constructor
    · intro hm
      by_contra hmk
      have hmle := reducedFiltration_antitone H Δ (Center.dotAction H Δ w.val lam)
        (show k ≤ m by omega)
      exact hm (le_bot_iff.mp (hk ▸ hmle))
    · exact fun hm => Nat.find_min hex hm
  have he (m : ℕ) : jantzenMultiplicity H Δ lam w (m+1) lam = if m < k-1 then 1 else 0 := by
    rw [jantzenMultiplicity_bottom H Δ hlam]
    by_cases hm : m < k-1
    · have hne := (hiff (m+1)).mpr (by omega)
      change (if J (m+1) = ⊥ then 0 else 1) = _
      simp [hne,hm]
    · have hz : J (m+1) = ⊥ := by
        by_contra hz
        have := (hiff (m+1)).mp hz
        omega
      change (if J (m+1) = ⊥ then 0 else 1) = _
      simp [hz,hm]
  have hs := actual_jantzen_bottom_sum H Δ hlam w N hterm
  simp_rw [he] at hs
  rw [Finset.sum_boole] at hs
  have hf : (Finset.range N).filter (fun m => m < k-1) = Finset.range (k-1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf,Finset.card_range] at hs
  have hlen : k-1 = weylLength H Δ w := by exact_mod_cast hs
  change J n ≠ ⊥ ↔ _
  rw [hiff]
  omega

/-- The exact terminal index is one more than the actual Weyl length. -/
theorem actual_jantzen_eq_bot_iff {lam : H →ₗ[K] K}
    (hlam : RegularAntidominantIntegral H Δ lam) (w : W) (n : ℕ) :
    reducedFiltration H Δ (Center.dotAction H Δ w.val lam) n = ⊥ ↔ weylLength H Δ w < n := by
  have h := actual_jantzen_ne_bot_iff H Δ hlam w n
  constructor
  · intro he
    by_contra hle
    exact (h.mpr (by omega)) he
  · intro hlt
    by_contra hne
    have := h.mp hne
    omega
end BGG.Jantzen.Deformation


