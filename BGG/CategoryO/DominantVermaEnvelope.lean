import BGG.Verma.AntidominantIntegralFlag
import BGG.Verma.ShiftedDominantEmbeddings
import BGG.CategoryO.StandardFiltrationSummandWeights
import BGG.CategoryO.AntidominantTensorInjective

/-! The dominant Verma embeds in the big projective with a Verma-filtered quotient. -/

noncomputable section

namespace BGG

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- In an integral regular block, the dominant Verma sits inside the antidominant
projective with a Verma-filtered quotient. -/
theorem exists_dominantVerma_embedding_antidominantProjective (lam : Wt)
    (hl : DominantIntegral H Δ lam) :
    let η := Center.dotAction H Δ (RootWords.longest (rootSystem H) Δ).val lam
    let P := ProjectiveClassification.P H Δ η
    ∃ f : Verma.Space H Δ lam →ₗ[U] P.obj,
      Function.Injective f ∧ Nonempty (VermaFiltration (M := P.obj ⧸ f.range) H Δ) := by
  let w := RootWords.longest (rootSystem H) Δ
  let η := Center.dotAction H Δ w.val lam
  let P := ProjectiveClassification.P H Δ η
  have hshift : DominantIntegral H Δ (lam+ρ) := by
    intro j
    obtain ⟨n,hn⟩ := hl j
    exact ⟨n+1,by simp only [LinearMap.add_apply,hn,Center.rho_coroot,Nat.cast_add,Nat.cast_one]⟩
  have hd := Verma.ShiftedDominantEmbeddings.longest_antidominant H Δ lam hshift
  let w' : Center.simpleReflectionGroup H Δ :=
    ⟨w.val,by rw [Center.simpleReflectionGroup_eq_weylGroup]; exact w.property⟩
  have hint : Center.IntegralWeight H Δ η :=
    CategoryO.integralWeight_dotAction H Δ w' lam (Center.integralWeight_of_dominantIntegral H Δ hl)
  have hχ : Center.centralCharacter H Δ η = Center.centralCharacter H Δ lam :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  obtain ⟨F⟩ := ProjectiveClassification.P_has_vermaFiltration H Δ η
  have hf (ν : Wt) := Verma.antidominantIntegral_projective_flag H Δ η hint hd F ν
  have hc : F.multiplicity lam = 1 := by rw [hf,if_pos hχ.symm]
  obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
  have hmax (j : Fin F.length)
      (hj : WeightLE (k := K) (fun a : Δ.support => (rootSystem H).root a) lam (F.label j)) :
      lam = F.label j := by
    have hpos : 0 < F.multiplicity (F.label j) := by
      letI : Nonempty {t : Fin F.length // F.label t = F.label j} := ⟨⟨j,rfl⟩⟩
      exact Nat.card_pos
    have hν : Center.centralCharacter H Δ (F.label j) = Center.centralCharacter H Δ lam := by
      rw [← hχ]
      by_contra hn
      rw [hf,if_neg hn] at hpos
      omega
    obtain ⟨u,hu⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ (F.label j) lam).mp hν
    obtain ⟨f,fh⟩ := Verma.ShiftedDominantEmbeddings.orbit_embeds H Δ lam hshift u
    have hfn : f ≠ 0 := by
      intro hzero
      exact Verma.generator_ne_zero H Δ _ (fh ((DFunLike.congr_fun hzero _).trans (f.map_zero).symm))
    have hle := Verma.highestWeight_le_of_hom_ne_zero H Δ f hfn
    rw [hu] at hle
    exact weightLE_antisymm Δ.linearIndepOn_root hj hle
  obtain ⟨x,hx,hw⟩ := F.label_occurs H Δ P.property i.val
  have hw' (h : H) : UniversalEnvelopingAlgebra.ι K (h:L) • x = lam h • x := by
    rw [← i.property]
    exact hw h
  let hh := F.highest_of_maximal_label H Δ lam hmax x hw'
  let f := HighestWeightQuotient.lift H (nPos H Δ) lam hh
  have hfn : f ≠ 0 := by
    intro hzero
    exact hx ((HighestWeightQuotient.lift_generator H (nPos H Δ) lam hh).symm.trans
      (DFunLike.congr_fun hzero _))
  obtain ⟨hin,G,_⟩ := F.maximal_verma_map_quotient H Δ lam hmax f hfn
  exact ⟨f,hin,⟨G⟩⟩

end BGG
