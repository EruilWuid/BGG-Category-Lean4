import BGG.Jantzen.ArbitrarySocleMultiplicity
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Jantzen.LengthLayers

/-! Exact Jantzen lengths for all highest weights and the nonintegral regular case of §5.3. -/
set_option Elab.async false
noncomputable section
namespace BGG.Jantzen.Deformation
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open Weight Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
local notation "ρ" => Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "J" => reducedFiltration H Δ

local notation "walls" => PositiveWall H Δ

theorem nonzero_iff_wall_count (μ : Wt) (n : ℕ) :
    J μ n ≠ ⊥ ↔ n ≤ Fintype.card (walls μ) := by
  obtain ⟨N,hN⟩ := reducedFiltration_eventually_bot H Δ μ
  have hex : ∃ k, J μ k = ⊥ := ⟨N,hN N le_rfl⟩
  let k := Nat.find hex
  have hk : J μ k = ⊥ := Nat.find_spec hex
  have hp : 0 < k := by
    by_contra! h
    have hh : k = 0 := by omega
    rw [hh,reducedFiltration_zero] at hk
    exact top_ne_bot hk
  have hn : J μ (k-1) ≠ ⊥ := Nat.find_min hex (by change k-1 < k; omega)
  have ht : J μ (k-1+1) = ⊥ := by rw [Nat.sub_add_cancel hp]; exact hk
  have he := arbitrary_last_index H Δ μ _ hn ht
  rw [← he]
  constructor
  · intro hz
    by_contra! hl
    have hle := reducedFiltration_antitone H Δ μ (show k ≤ n by omega)
    exact hz (eq_bot_iff.mpr (hle.trans hk.le))
  · exact fun hl => Nat.find_min hex (show n < k by omega)

theorem layer_nonzero_iff_wall_count (μ : Wt) (n : ℕ) :
    Nontrivial (ActualLayer H Δ μ n) ↔ n ≤ Fintype.card (walls μ) := by
  rw [actualLayer_nontrivial_iff_ne_bot,nonzero_iff_wall_count]

theorem layer_card (μ : Wt) :
    Nat.card {n : ℕ // Nontrivial (ActualLayer H Δ μ n)} = Fintype.card (walls μ) + 1 := by
  let d := Fintype.card (walls μ)
  let e : {n : ℕ // Nontrivial (ActualLayer H Δ μ n)} ≃ Fin (d+1) :=
    { toFun := fun n => ⟨n.val,Nat.lt_succ_of_le
        ((layer_nonzero_iff_wall_count H Δ μ _).mp n.property)⟩
      invFun := fun i => ⟨i.val,(layer_nonzero_iff_wall_count H Δ μ _).mpr
        (Nat.le_of_lt_succ i.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_fin]

theorem layer_nonzero_iff_integral_length (lam : Wt)
    (ha : ShiftedRegularAntidominant H Δ lam) (g : rootCosetStabilizer H lam) (n : ℕ) :
    Nontrivial (ActualLayer H Δ (Center.dotAction H Δ g.val lam) n) ↔
      n ≤ rootCosetWeylLength H Δ lam g := by
  rw [layer_nonzero_iff_wall_count,card_positiveWall_eq_rootCosetWeylLength H Δ lam ha g]

theorem layer_card_integral_length (lam : Wt)
    (ha : ShiftedRegularAntidominant H Δ lam) (g : rootCosetStabilizer H lam) :
    Nat.card {n : ℕ // Nontrivial (ActualLayer H Δ (Center.dotAction H Δ g.val lam) n)} =
      rootCosetWeylLength H Δ lam g + 1 := by
  rw [layer_card,card_positiveWall_eq_rootCosetWeylLength H Δ lam ha g]

end BGG.Jantzen.Deformation
