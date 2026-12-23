import BGG.CategoryO.AntidominantProjectiveDuality
import BGG.CategoryO.NativeVermaExtensions

/-! The intermediate quotient of the self-dual cover in §3.12. -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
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
open CategoryODuality
local notation "F" => CategoryTheory.Equivalence.functor (chevalleyEquivalence H Δ)
local notation "M" => CategoryO.vermaObject H Δ
local notation "L₀" => NativeVermaExtensions.simpleObj H Δ
local notation "P" => ProjectiveClassification.P H Δ

local instance twoWeightNoetherian : IsNoetherianRing U := enveloping_isNoetherianRing

/-- Dualizing an extension of a simple by A with self-dual middle B gives
a genuine epimorphism from B onto the dual of A with simple kernel. -/
theorem dual_quotient {A B : CategoryO.{u,u,u} K L H (nPos H Δ)} (μ : Wt) (i : A ⟶ B) (q : B ⟶ L₀ μ)
    (hi : Function.Injective i.hom.hom) (hq : Function.Surjective q.hom.hom)
    (he : q.hom.hom.ker = i.hom.hom.range)
    (e : (F).obj (Opposite.op B) ≅ B) :
    ∃ r : B ⟶ (F).obj (Opposite.op A), Function.Surjective r.hom.hom ∧
      IsAtom r.hom.hom.ker := by
  have hseq : Function.Exact i.hom.hom q.hom.hom := by
    intro b
    change b ∈ q.hom.hom.ker ↔ b ∈ i.hom.hom.range
    rw [he]
  let S := ShortComplex.mk i q (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hseq _).mpr ⟨x,rfl⟩)
  have hS : S.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (categoryOInclusion K L H (nPos H Δ))
    exact ModuleCat.shortComplex_shortExact _ hseq hi hq
  let T := S.op.map (F)
  have hT : T.ShortExact := hS.op.map_of_exact (F)
  let a : (F).obj (Opposite.op (L₀ μ)) ≅ L₀ μ :=
    StandardFiltrationCriterion.simpleDualIso H Δ (τ) (hτ) μ
  let j : L₀ μ ⟶ B := a.inv ≫ T.f ≫ e.hom
  let r : B ⟶ (F).obj (Opposite.op A) := e.inv ≫ T.g
  let : Mono T.f := hT.mono_f
  let : Epi T.g := hT.epi_g
  let : Mono j := by dsimp only [j]; infer_instance
  let : Epi r := by dsimp only [r]; infer_instance
  have hj := (categoryO_mono_iff_injective H (nPos H Δ) j).mp inferInstance
  refine ⟨r,(categoryO_epi_iff_surjective H (nPos H Δ) r).mp inferInstance,?_⟩
  have hex := NativeVermaExtensions.shortExact_function_exact H Δ hT
  have hk : r.hom.hom.ker = j.hom.hom.range := by
    ext x
    change T.g.hom.hom (e.inv.hom.hom x) = 0 ↔
      ∃ t, e.hom.hom.hom (T.f.hom.hom (a.inv.hom.hom t)) = x
    rw [hex]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨t,rfl⟩ := ((categoryO_epi_iff_surjective H (nPos H Δ) a.inv).mp inferInstance) z
      refine ⟨t,?_⟩
      rw [hz]
      exact congrArg (fun u : B ⟶ B => u.hom.hom x) e.inv_hom_id
    · rintro ⟨t,rfl⟩
      exact ⟨a.inv.hom.hom t, (congrArg (fun u : T.X₂ ⟶ T.X₂ => u.hom.hom
        (T.f.hom.hom (a.inv.hom.hom t))) e.hom_inv_id).symm⟩
  rw [hk]
  let : IsSimpleModule U (L₀ μ).obj := Verma.simpleQuotient_isSimple H Δ μ
  exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
    (LinearEquiv.ofInjective j.hom.hom hj).symm)

end BGG.TwoWeight
