import BGG.Jantzen.Length
import BGG.Jantzen.GlobalLayerForms
import BGG.Jantzen.NoGap

/-! Exact criteria for the actual consecutive Jantzen quotient layers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- An actual consecutive quotient is zero exactly at a repeated filtration term. -/
theorem actualLayer_subsingleton_iff_eq (μ : H →ₗ[K] K) (n : ℕ) :
    Subsingleton (ActualLayer H Δ μ n) ↔
      reducedFiltration H Δ μ n = reducedFiltration H Δ μ (n+1) := by
  change Subsingleton ((reducedFiltration H Δ μ n) ⧸
    (reducedFiltration H Δ μ (n+1)).comap (reducedFiltration H Δ μ n).subtype) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h => le_antisymm h (reducedFiltration_antitone H Δ μ (Nat.le_succ n)),
    fun h => h.le⟩

/-- Nonvanishing of the actual quotient is precisely strict descent of its two actual terms. -/
theorem actualLayer_nontrivial_iff_lt (μ : H →ₗ[K] K) (n : ℕ) :
    Nontrivial (ActualLayer H Δ μ n) ↔
      reducedFiltration H Δ μ (n+1) < reducedFiltration H Δ μ n := by
  change Nontrivial ((reducedFiltration H Δ μ n) ⧸
    (reducedFiltration H Δ μ (n+1)).comap (reducedFiltration H Δ μ n).subtype) ↔ _
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, Submodule.comap_subtype_eq_top,
    lt_iff_le_not_ge]
  exact ⟨fun h => ⟨reducedFiltration_antitone H Δ μ (Nat.le_succ n),h⟩,fun h => h.2⟩

/-- Quotient layers strictly beyond the exact regular-integral terminal index are zero. -/
theorem actualLayer_subsingleton_of_length_lt {lam : H →ₗ[K] K}
    (hlam : BGG.Weight.RegularAntidominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (n : ℕ) (hn : BGG.Weight.weylLength H Δ w < n) :
    Subsingleton (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n) := by
  apply (actualLayer_subsingleton_iff_eq H Δ _ n).mpr
  rw [(actual_jantzen_eq_bot_iff H Δ hlam w n).mpr hn,
    (actual_jantzen_eq_bot_iff H Δ hlam w (n+1)).mpr (by omega)]

/-- Every actual nonzero filtration term has a nonzero consecutive quotient. -/
theorem actualLayer_nontrivial_iff_ne_bot (μ : H →ₗ[K] K) (n : ℕ) :
    Nontrivial (ActualLayer H Δ μ n) ↔ reducedFiltration H Δ μ n≠⊥ := by
  rw [actualLayer_nontrivial_iff_lt]
  constructor
  · intro h he
    rw [he] at h
    exact not_lt_bot h
  · exact reducedFiltration_succ_lt H Δ μ n

/-- Exact nonzero quotient indices on every regular integral antidominant orbit. -/
theorem actualLayer_nontrivial_iff_le_length {lam : H →ₗ[K] K}
    (hlam : BGG.Weight.RegularAntidominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (n : ℕ) :
    Nontrivial (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n) ↔
      n≤BGG.Weight.weylLength H Δ w := by
  rw [actualLayer_nontrivial_iff_ne_bot,actual_jantzen_ne_bot_iff H Δ hlam]

/-- Exact vanishing indices of the actual consecutive quotients. -/
theorem actualLayer_subsingleton_iff_length_lt {lam : H →ₗ[K] K}
    (hlam : BGG.Weight.RegularAntidominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (n : ℕ) :
    Subsingleton (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n) ↔
      BGG.Weight.weylLength H Δ w<n := by
  constructor
  · intro hs
    by_contra h
    letI : Nontrivial (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n) :=
      (actualLayer_nontrivial_iff_le_length H Δ hlam w n).mpr (by omega)
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n)
    exact hxy (hs.elim x y)
  · exact actualLayer_subsingleton_of_length_lt H Δ hlam w n

/-- The number of nonzero actual quotient layers is exactly the true Weyl length plus one. -/
theorem nat_card_nonzero_actualLayers {lam : H →ₗ[K] K}
    (hlam : BGG.Weight.RegularAntidominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) :
    Nat.card {n : ℕ // Nontrivial (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n)} =
      BGG.Weight.weylLength H Δ w+1 := by
  let e : {n : ℕ // Nontrivial (ActualLayer H Δ (Center.dotAction H Δ w.val lam) n)} ≃
      Fin (BGG.Weight.weylLength H Δ w+1) :=
    { toFun := fun n => ⟨n.val,by
        have := (actualLayer_nontrivial_iff_le_length H Δ hlam w n.val).mp n.property
        omega⟩
      invFun := fun n => ⟨n.val,(actualLayer_nontrivial_iff_le_length H Δ hlam w n.val).mpr (by omega)⟩
      left_inv := fun n => by apply Subtype.ext; rfl
      right_inv := fun n => by apply Fin.ext; rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

end BGG.Jantzen.Deformation
