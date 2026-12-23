import BGG.Verma.AntidominantMultiplicity
import BGG.Verma.RootCosetSocle
import BGG.Verma.SimplicityCriterion
import BGG.CategoryO.BGGReciprocity

/-! Antidominant integral multiplicity one and projective Verma flags, including singular weights. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

/-- The negative shifted weight of an integral antidominant label is dominant integral. -/
theorem antidominant_tensor_weight_dominant (lam : H →ₗ[K] K)
    (hint : Center.IntegralWeight H Δ lam)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K)) :
    DominantIntegral H Δ (-lam - Center.rho H Δ) := by
  intro i
  obtain ⟨z,hz⟩ := hint i
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hshift : (lam + Center.rho H Δ) ((rootSystem H).coroot i) = ((z + 1 : ℤ) : K) := by
    rw [hc, LinearMap.add_apply, hz, Center.rho_coroot, Int.cast_add, Int.cast_one]
  have hnonpos : z + 1 ≤ 0 := by
    by_contra! hn
    have he : (((z+1).toNat : ℕ) : K) = ((z+1 : ℤ) : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    exact ha i (Δ.isPos_of_mem_support i.property) (z+1).toNat (by omega) (hshift.trans he.symm)
  refine ⟨(-(z+1)).toNat,?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, ← hshift, hc]
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.add_apply]
  ring

/-- For an integral highest weight the genuine root-coset stabilizer contains the full Weyl group. -/
theorem weylGroup_le_rootCosetStabilizer_of_integral (lam : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) : (rootSystem H).weylGroup ≤ rootCosetStabilizer H lam := by
  rw [← Center.simpleReflectionGroup_eq_weylGroup H Δ]
  apply (Subgroup.closure_le (K := rootCosetStabilizer H lam)).mpr
  rintro _ ⟨i,rfl⟩
  apply integralReflection_mem_rootCosetStabilizer H lam i
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  obtain ⟨z,hz⟩ := hl i
  exact ⟨z, by rwa [hc]⟩

/-- Humphreys 4.10. The antidominant simple has multiplicity one in every Verma in its integral orbit. -/
theorem antidominantIntegral_multiplicity_eq_one (lam : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (w : (rootSystem H).weylGroup) :
    characterMultiplicity H Δ (isInCategoryO H Δ (Center.dotAction H Δ w.val lam)) lam = 1 := by
  let ν := -lam - Center.rho H Δ
  have hν : DominantIntegral H Δ ν := antidominant_tensor_weight_dominant H Δ lam hl ha
  have hb := compositionMultiplicity_extremal_le_one H Δ ν hν w
  have hlam : -Center.rho H Δ - ν = lam := by dsimp [ν]; abel
  have hw : -(w • ν) - Center.rho H Δ = Center.dotAction H Δ w.val lam := by
    have hneg : ν = -(lam + Center.rho H Δ) := by dsimp [ν]; abel
    change -w.val.weightEquiv ν - Center.rho H Δ =
      w.val.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ
    rw [hneg,map_neg,neg_neg]
  rw [hlam,hw] at hb
  have hf := (central_and_coset_eq_iff_stabilizer_dot H Δ (Center.dotAction H Δ w.val lam) lam).mpr
    ⟨w.val,weylGroup_le_rootCosetStabilizer_of_integral H Δ lam hl w.property,rfl⟩
  have he := embeds_of_simple_of_central_and_coset H Δ _ lam
    ((simple_iff_no_positive_wall H Δ lam).mpr ha) hf.1 hf.2
  have hp := characterMultiplicity_pos_of_embeds H Δ he
  omega

/-- All actual standard flags of the integral antidominant projective have precisely one copy of each orbit Verma. -/
theorem antidominantIntegral_projective_flag (lam : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (F : VermaFiltration (M := (ProjectiveClassification.P H Δ lam).obj) H Δ)
    (μ : H →ₗ[K] K) : F.multiplicity μ =
      if Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam then 1 else 0 := by
  rw [Reciprocity.bgg_reciprocity_nat H Δ lam μ F]
  change (characterMultiplicity H Δ (isInCategoryO H Δ μ) lam).toNat = _
  by_cases he : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam
  · obtain ⟨w,rfl⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp he
    rw [antidominantIntegral_multiplicity_eq_one H Δ lam hl ha w, if_pos he] <;> rfl
  · have hn : characterMultiplicity H Δ (isInCategoryO H Δ μ) lam = 0 := by
      have hnn := characterMultiplicity_nonneg H Δ (isInCategoryO H Δ μ) lam
      by_contra hne
      obtain ⟨w,hw⟩ := exists_dotAction_of_characterMultiplicity_pos H Δ μ lam (by omega)
      exact he (((Center.centralCharacter_eq_iff_weylDotOrbit H Δ lam μ).mpr ⟨w,hw⟩).symm)
    rw [hn, if_neg he] <;> rfl

end BGG.Verma
