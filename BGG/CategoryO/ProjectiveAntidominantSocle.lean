import BGG.CategoryO.ProjectiveCoverFlagConstraints
import BGG.CategoryO.ProjectiveCentralBlock
import BGG.CategoryO.CentralBlockClosure
import BGG.Verma.RootCosetSocle
import BGG.Verma.SimplicityCriterion

/-! The simple submodules of projective covers in a joint central and root-coset fiber. -/
noncomputable section
namespace BGG.ProjectiveAntidominantSocle
open Module LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical ModuleCat.Algebra

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 3400000

private theorem embeds_in_a_factor {S M : Type u} [AddCommGroup S] [Module U S] [IsSimpleModule U S]
    [AddCommGroup M] [Module U M] (F : VermaFiltration (M := M) H Δ)
    (f : S →ₗ[U] M) (hf : Function.Injective f) :
    ∃ i : Fin F.length, ∃ g : S →ₗ[U] Verma.Space H Δ (F.label i), Function.Injective g := by
  have hex : ∃ n, f.range ≤ F.step n := ⟨F.length, by rw [F.exhaustive]; exact le_top⟩
  let k := Nat.find hex
  have hk : k ≤ F.length := Nat.find_min' hex (by rw [F.exhaustive]; exact le_top)
  have hmem : f.range ≤ F.step k := Nat.find_spec hex
  cases he : k with
  | zero =>
    rw [he,F.zero] at hmem
    letI := IsSimpleModule.nontrivial U S
    obtain ⟨v,hv⟩ := exists_ne (0 : S)
    have hz : f v = 0 := by simpa only [Submodule.mem_bot] using hmem (LinearMap.mem_range_self f v)
    exact (hv (hf (hz.trans f.map_zero.symm))).elim
  | succ j =>
    have hj : j < F.length := by omega
    have hprev : ¬ f.range ≤ F.step j := Nat.find_min hex (by change j < k; omega)
    let i : Fin F.length := ⟨j,hj⟩
    let P := (F.step j).comap (F.step (j+1)).subtype
    let a := f.codRestrict (F.step (j+1)) (fun v => (he ▸ hmem) (LinearMap.mem_range_self f v))
    let g := (F.factor i).toLinearMap.comp (P.mkQ.comp a)
    have hgn : g ≠ 0 := by
      intro hzero
      apply hprev
      rintro _ ⟨v,rfl⟩
      have hgv : (F.factor i) (P.mkQ (a v)) = 0 := DFunLike.congr_fun hzero v
      have hz : P.mkQ (a v) = 0 := (F.factor i).injective (hgv.trans (map_zero _).symm)
      exact (Submodule.Quotient.mk_eq_zero P).mp hz
    exact ⟨i,g,LinearMap.injective_of_ne_zero hgn⟩

private theorem simple_equiv_of_embeddings {S T : Type u} [AddCommGroup S] [Module U S] [IsSimpleModule U S]
    [AddCommGroup T] [Module U T] [IsSimpleModule U T] (η : H →ₗ[K] K)
    (f : S →ₗ[U] Verma.Space H Δ η) (hf : Function.Injective f)
    (g : T →ₗ[U] Verma.Space H Δ η) (hg : Function.Injective g) : Nonempty (S ≃ₗ[U] T) := by
  obtain ⟨A,ha,hA⟩ := Verma.exists_least_simple_submodule H Δ η
  let e := LinearEquiv.ofInjective f hf
  let d := LinearEquiv.ofInjective g hg
  have h₁ : IsAtom f.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  have h₂ : IsAtom g.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr d.symm)
  have eq₁ := (h₁.le_iff_eq ha.ne_bot).mp (hA _ h₁.ne_bot)
  have eq₂ := (h₂.le_iff_eq ha.ne_bot).mp (hA _ h₂.ne_bot)
  exact ⟨e.trans ((LinearEquiv.ofEq _ _ (eq₁.symm.trans eq₂)).trans d.symm)⟩

/-- Every simple submodule of an actual Verma-filtered module whose factors all
belong to one antidominant central and root-coset fiber is the antidominant simple. -/
theorem simple_submodule_equiv_of_flag {M : Type u} [AddCommGroup M] [Module U M]
    (lam : H →ₗ[K] K)
    (hlam : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (F : VermaFiltration (M := M) H Δ)
    (hχ : ∀ i, Center.centralCharacter H Δ (F.label i) = Center.centralCharacter H Δ lam)
    (hcoset : ∀ i, rootCosetOf H (F.label i) = rootCosetOf H lam)
    (Q : Submodule U M) (hQ : IsAtom Q) :
    Nonempty (Q ≃ₗ[U] Verma.SimpleQuotient H Δ lam) := by
  letI : IsSimpleModule U Q := isSimpleModule_iff_isAtom.mpr hQ
  obtain ⟨i,f,hf⟩ := embeds_in_a_factor H Δ F Q.subtype Q.subtype_injective
  letI : IsSimpleModule U (Verma.Space H Δ lam) := (Verma.simple_iff_no_positive_wall H Δ lam).mpr hlam
  obtain ⟨g,hg⟩ := Verma.embeds_of_simple_of_central_and_coset H Δ (F.label i) lam inferInstance
    (hχ i) (hcoset i)
  obtain ⟨e⟩ := simple_equiv_of_embeddings H Δ (F.label i) f hf g hg
  let p := (Verma.maximalSubmodule H Δ lam).mkQ
  have hp : Function.Surjective p := (Verma.maximalSubmodule H Δ lam).mkQ_surjective
  have hi : Function.Injective p := LinearMap.injective_of_ne_zero (by
    intro h
    exact Verma.simpleGenerator_ne_zero H Δ lam (DFunLike.congr_fun h (Verma.generator H Δ lam)))
  exact ⟨e.trans (LinearEquiv.ofBijective p ⟨hi,hp⟩)⟩

/-- Humphreys 4.8. Every simple submodule of an actual projective cover in the
joint fiber of an antidominant weight is the antidominant simple. -/
theorem simple_submodule_equiv (lam μ : H →ₗ[K] K)
    (hlam : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (hχ : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam)
    (hcoset : rootCosetOf H μ = rootCosetOf H lam)
    (Q : Submodule U (ProjectiveClassification.P H Δ μ).obj) (hQ : IsAtom Q) :
    Nonempty (Q ≃ₗ[U] Verma.SimpleQuotient H Δ lam) := by
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  obtain ⟨F,hF,_⟩ := ProjectiveClassification.P_has_constrained_vermaFiltration H Δ τ hτ μ
  apply simple_submodule_equiv_of_flag H Δ lam hlam F ?_ ?_ Q hQ
  · intro i
    let η := F.label i
    let A := F.step (i.val+1)
    let B := (F.step i.val).comap A.subtype
    let χ := Center.centralCharacter H Δ μ
    have hP := ProjectiveClassification.P_hasGeneralizedCentralCharacter H Δ μ
    have hA := CategoryO.HasGeneralizedCentralCharacter.submodule χ hP A
    have hB := CategoryO.HasGeneralizedCentralCharacter.quotient χ hA B
    have hV := CategoryO.HasGeneralizedCentralCharacter.of_surjective χ (F.factor i).toLinearMap
      (F.factor i).surjective hB
    exact (CategoryO.scalar_character_eq_of_generalized χ (Center.centralCharacter H Δ η)
      hV (Center.central_smul H Δ η)).trans hχ
  · intro i
    exact (Verma.coset_eq_of_weightLE H Δ (hF i)).trans hcoset

end BGG.ProjectiveAntidominantSocle