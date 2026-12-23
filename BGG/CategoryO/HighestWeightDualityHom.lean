import BGG.CategoryO.HighestWeightDualitySocle
import BGG.Verma.Hom
import BGG.Verma.Character

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

include hτ in
/-- Actual weights of a restricted dual Verma still lie below its highest weight. -/
theorem dual_weight_le_highest (μ χ : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    ∀ φ : τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H),
      φ ∈ LieModule.weightSpace _ χ → φ ≠ 0 →
        WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) χ μ := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  intro φ hφ hn
  let e := τ.weightDualWeightEquiv H hτ (weightSemisimple H Δ μ) (adjoint_weightSemisimple H) χ
  have hg : e ⟨φ,hφ⟩ ≠ 0 := by
    intro hz
    apply hn
    exact congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm))
  have hex : ∃ v, (e ⟨φ,hφ⟩) v ≠ 0 := by
    by_contra! hz
    apply hg
    ext v
    exact hz v
  obtain ⟨v,hv⟩ := hex
  exact weight_le_highest H Δ μ v.property (by
    intro hz
    have hz' : v = 0 := Subtype.ext hz
    exact hv (hz' ▸ map_zero (e ⟨φ,hφ⟩)))

include hτ in
/-- A nonzero Verma-to-dual-Verma map forces the usual highest-weight inequality. -/
theorem highestWeight_le_of_dual_hom_ne_zero (μ ν : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := Space H Δ ν)
    letI := τ.dualLieModule (M := Space H Δ ν)
    letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
    ∀ f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
        τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H),
      f ≠ 0 → WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ ν := by
  letI := τ.dualLieRingModule (M := Space H Δ ν)
  letI := τ.dualLieModule (M := Space H Δ ν)
  let W := τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  intro f hf
  apply dual_weight_le_highest H Δ τ hτ ν μ (f (generator H Δ μ))
  · rw [LieModule.mem_weightSpace]
    intro h
    change LieModule.toEnd K L W (h : L) (f (generator H Δ μ)) = _
    calc
      _ = UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ μ) := (envelopingModule_ι_smul (LieModule.toEnd K L W) _ _).symm
      _ = f (UniversalEnvelopingAlgebra.ι K (h : L) • generator H Δ μ) := (f.map_smul _ _).symm
      _ = μ h • f (generator H Δ μ) := by
        rw [HighestWeightQuotient.cartan_generator]
        exact (f.restrictScalars K).map_smul _ _
  · intro hz
    apply hf
    apply HighestWeightQuotient.hom_ext H (nPos H Δ) μ
    exact hz


include hτ in
/-- A nonzero Verma-to-dual-Verma map has equal highest weights. -/
theorem highestWeight_eq_of_dual_hom_ne_zero (μ ν : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := Space H Δ ν)
    letI := τ.dualLieModule (M := Space H Δ ν)
    letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
    ∀ f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
        τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H),
      f ≠ 0 → μ = ν := by
  letI := τ.dualLieRingModule (M := Space H Δ ν)
  letI := τ.dualLieModule (M := Space H Δ ν)
  let Wν := τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L Wν)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L Wν)).symm
  intro f hf
  have hμν := highestWeight_le_of_dual_hom_ne_zero H Δ τ hτ μ ν f hf
  let fL : Space H Δ μ →ₗ⁅K,L⁆ Wν := {
    toLinearMap := f.restrictScalars K
    map_lie' := by
      intro x m
      change f (UniversalEnvelopingAlgebra.ι K x • m) = LieModule.toEnd K L Wν x (f m)
      rw [← envelopingModule_ι_smul]
      exact f.map_smul _ _ }
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  let Wμ := τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L Wμ)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L Wμ)).symm
  letI := τ.dualLieRingModule (M := Wν)
  letI := τ.dualLieModule (M := Wν)
  let gL : Space H Δ ν →ₗ⁅K,L⁆ Wμ :=
    (τ.weightDualMap H (adjoint_weightSemisimple H) fL).comp
      (τ.weightDualEval H (adjoint_weightSemisimple H) (weightSemisimple H Δ ν))
  let g : Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Wμ := {
    gL.toLinearMap.toAddHom with
    map_smul' := by
      intro a m
      apply enveloping_induction (C := fun a => ∀ m, gL (a • m) = a • gL m) ?_ ?_ ?_ ?_ a m
      · intro r m; simp only [algebraMap_smul, map_smul]
      · intro x m
        change gL (⁅x,m⁆) = (envelopingModule _).smul _ _
        rw [envelopingModule_ι_smul]
        exact gL.map_lie x m
      · intro a b ha hb m; simp only [mul_smul, ha, hb]
      · intro a b ha hb m; simp only [add_smul, map_add, ha, hb] }
  have hg : g ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    apply LinearMap.ext
    intro n
    exact congrArg (fun v : Wμ => v.val m) (LinearMap.congr_fun hz n)
  exact weightLE_antisymm Δ.linearIndepOn_root hμν
    (highestWeight_le_of_dual_hom_ne_zero H Δ τ hτ ν μ g hg)


include hτ in
/-- The diagonal Verma-to-dual-Verma Hom space contains the map through L(μ). -/
theorem exists_nonzero_dual_hom (μ : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := Space H Δ μ)
    letI := τ.dualLieModule (M := Space H Δ μ)
    letI := τ.weightDualEnvelopingModule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
    ∃ f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
        τ.weightDualSubmodule (M := Space H Δ μ) H (adjoint_weightSemisimple H), f ≠ 0 := by
  letI := τ.dualLieRingModule (M := Space H Δ μ)
  letI := τ.dualLieModule (M := Space H Δ μ)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ μ) H (adjoint_weightSemisimple H)
  letI := simpleLieRingModule H Δ μ
  letI := simpleLieModule H Δ μ
  letI := τ.dualLieRingModule (M := SimpleQuotient H Δ μ)
  letI := τ.dualLieModule (M := SimpleQuotient H Δ μ)
  letI := τ.weightDualEnvelopingModule (M := SimpleQuotient H Δ μ) H (adjoint_weightSemisimple H)
  obtain ⟨e⟩ := simpleQuotient_dual_equiv H Δ τ hτ μ
  let q := (maximalSubmodule H Δ μ).mkQ
  let d := τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H) (envelopingLinearMapToLie q)
  have hd : Function.Injective d := τ.weightDualMap_injective H (adjoint_weightSemisimple H)
    (envelopingLinearMapToLie q) (maximalSubmodule H Δ μ).mkQ_surjective
  refine ⟨d.comp (e.symm.toLinearMap.comp q), ?_⟩
  intro hz
  have he := LinearMap.congr_fun hz (generator H Δ μ)
  have he' : d (e.symm (simpleGenerator H Δ μ)) = 0 := he
  have hd0 : e.symm (simpleGenerator H Δ μ) = 0 := hd (he'.trans (map_zero d).symm)
  have hz' := e.symm.injective (hd0.trans (map_zero e.symm).symm)
  exact simpleGenerator_ne_zero H Δ μ (by simpa only [map_zero] using hz')

include hτ in
/-- The classical Kronecker-delta dimension formula for actual Verma / dual Verma maps. -/
theorem finrank_hom_dualVerma (μ ν : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := Space H Δ ν)
    letI := τ.dualLieModule (M := Space H Δ ν)
    let W := τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
    letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
    letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
    letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
    Module.finrank K (Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] W) = @ite ℕ (μ = ν) (Classical.propDecidable _) 1 0 := by
  classical
  letI := τ.dualLieRingModule (M := Space H Δ ν)
  letI := τ.dualLieModule (M := Space H Δ ν)
  let W := τ.weightDualSubmodule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := Space H Δ ν) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  by_cases he : μ = ν
  · subst μ
    rw [if_pos rfl]
    let E : (Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] W) →ₗ[K] LieModule.weightSpace W ν := {
      toFun := fun f => ⟨f (generator H Δ ν), by
        rw [LieModule.mem_weightSpace]
        intro h
        change LieModule.toEnd K L W (h : L) (f (generator H Δ ν)) = _
        calc
          _ = UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ ν) := (envelopingModule_ι_smul (LieModule.toEnd K L W) _ _).symm
          _ = f (UniversalEnvelopingAlgebra.ι K (h : L) • generator H Δ ν) := (f.map_smul _ _).symm
          _ = ν h • f (generator H Δ ν) := by
            rw [HighestWeightQuotient.cartan_generator]
            exact (f.restrictScalars K).map_smul _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hE : Function.Injective E := by
      intro f g he
      apply HighestWeightQuotient.hom_ext H (nPos H Δ) ν
      exact congrArg Subtype.val he
    letI := (isInCategoryO H Δ ν).weightSpace_finite H Δ ν
    letI := τ.weightDualWeight_finite H hτ (weightSemisimple H Δ ν) (adjoint_weightSemisimple H) ν
    letI := Module.Finite.of_injective E hE
    have hw : Module.finrank K (LieModule.weightSpace W ν) = 1 :=
      (τ.weightDualWeight_character H hτ (weightSemisimple H Δ ν) (adjoint_weightSemisimple H) ν).trans
        (character_highest H Δ ν)
    have hle := LinearMap.finrank_le_finrank_of_injective hE
    rw [hw] at hle
    obtain ⟨f,hf⟩ := exists_nonzero_dual_hom H Δ τ hτ ν
    letI : Nontrivial (Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] W) := ⟨⟨f,0,hf⟩⟩
    exact Nat.le_antisymm hle (Module.finrank_pos (R := K) (M := (Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] W)))
  · rw [if_neg he]
    have hz : ∀ f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] W, f = 0 := by
      intro f
      by_contra hf
      exact he (highestWeight_eq_of_dual_hom_ne_zero H Δ τ hτ μ ν f hf)
    letI : Subsingleton (Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] W) :=
      ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact Module.finrank_zero_of_subsingleton
end BGG.Verma



