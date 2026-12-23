import BGG.Verma.Socle
import BGG.Verma.SimpleSchur
import BGG.CategoryO.Simple

/-! The actual Hom space between two Verma modules has dimension at most one. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local instance homDimensionNoetherian : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- Every actual Verma homomorphism is a scalar multiple of any chosen nonzero one. -/
theorem hom_eq_scalar_of_ne_zero (μ lam : H →ₗ[K] K)
    (f : Space H Δ μ →ₗ[U] Space H Δ lam) (hf : f ≠ 0)
    (g : Space H Δ μ →ₗ[U] Space H Δ lam) : ∃ c : K, g = c • f := by
  by_cases hg : g=0
  · exact ⟨0,by simp only [hg,zero_smul]⟩
  obtain ⟨S,hS,_⟩ := exists_least_simple_submodule H Δ μ
  letI : IsSimpleModule U S := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨ν,⟨e⟩⟩ := ((isInCategoryO H Δ μ).submodule S).exists_simpleQuotient_equiv H Δ
  let i : SimpleQuotient H Δ ν →ₗ[U] Space H Δ μ := S.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective i := S.subtype_injective.comp e.symm.injective
  let F := f.comp i
  let G := g.comp i
  have hF : Function.Injective F := (hom_injective H Δ f hf).comp hi
  have hG : Function.Injective G := (hom_injective H Δ g hg).comp hi
  letI := simpleQuotient_isSimple H Δ ν
  let ef := LinearEquiv.ofInjective F hF
  let eg := LinearEquiv.ofInjective G hG
  letI : IsSimpleModule U F.range := IsSimpleModule.congr ef.symm
  letI : IsSimpleModule U G.range := IsSimpleModule.congr eg.symm
  have hFa : IsAtom F.range := isSimpleModule_iff_isAtom.mp inferInstance
  have hGa : IsAtom G.range := isSimpleModule_iff_isAtom.mp inferInstance
  have hmeet : G.range ⊓ F.range ≠ ⊥ := submodule_inf_ne_bot H Δ lam _ _ hGa.ne_bot hFa.ne_bot
  have heG : G.range ⊓ F.range=G.range := (hGa.le_iff_eq hmeet).mp inf_le_left
  have heF : G.range ⊓ F.range=F.range := (hFa.le_iff_eq hmeet).mp inf_le_right
  have hr : G.range=F.range := heG.symm.trans heF
  let gr : SimpleQuotient H Δ ν →ₗ[U] F.range :=
    G.codRestrict F.range (fun v => hr ▸ LinearMap.mem_range_self G v)
  let t : SimpleQuotient H Δ ν →ₗ[U] SimpleQuotient H Δ ν := ef.symm.toLinearMap.comp gr
  obtain ⟨c,hc,_⟩ := simple_endomorphism_eq_scalar H Δ ν t
  have hrval (v : SimpleQuotient H Δ ν) : gr v = c • ef v := by
    apply ef.symm.injective
    change t v = (ef.symm.restrictScalars K) (c • ef v)
    rw [(ef.symm.restrictScalars K).map_smul]
    change t v = c • ef.symm (ef v)
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hc v
  have hz (v : SimpleQuotient H Δ ν) : (g-c•f) (i v)=0 := by
    have he := congrArg (fun z : F.range => (z : Space H Δ lam)) (hrval v)
    change g (i v)=c•f (i v) at he
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply] using sub_eq_zero.mpr he
  refine ⟨c,?_⟩
  apply sub_eq_zero.mp
  by_contra hn
  have hinj := hom_injective H Δ (g-c•f) hn
  have hiv : i (simpleGenerator H Δ ν)=0 := hinj ((hz _).trans (map_zero _).symm)
  exact simpleGenerator_ne_zero H Δ ν (hi (hiv.trans (map_zero _).symm))

/-- The actual Verma-to-Verma Hom space has dimension at most one. -/
theorem finrank_hom_le_one (μ lam : H →ₗ[K] K) :
    Module.finrank K (Space H Δ μ →ₗ[U] Space H Δ lam) ≤ 1 := by
  classical
  by_cases h : ∃ f : Space H Δ μ →ₗ[U] Space H Δ lam, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    apply finrank_le_one f
    intro g
    obtain ⟨c,hc⟩ := hom_eq_scalar_of_ne_zero H Δ μ lam f hf g
    exact ⟨c,hc.symm⟩
  · push_neg at h
    letI : Subsingleton (Space H Δ μ →ₗ[U] Space H Δ lam) :=
      ⟨fun f g => (h f).trans (h g).symm⟩
    rw [Module.finrank_zero_of_subsingleton]
    omega

end BGG.Verma
