import BGG.Verma.HomDimension

noncomputable section
namespace BGG.Verma.NormalizedMaps
open LieAlgebra.IsKilling
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] {Δ : (rootSystem H).Base}
  {μ ν ρ τ : H →ₗ[K] K}
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => Space H Δ

theorem existsUnique_factor (a : V μ →ₗ[U] V τ) (b : V ν →ₗ[U] V τ) (hb : b ≠ 0)
    (edge : ∃ g : V μ →ₗ[U] V ν, g ≠ 0) :
    ∃! f : V μ →ₗ[U] V ν, b.comp f = a := by
  obtain ⟨g,hg⟩ := edge
  have hi := hom_injective H Δ b hb
  have hbg : b.comp g ≠ 0 := by
    intro hz
    apply hg
    apply LinearMap.ext
    intro v
    apply hi
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
      using DFunLike.congr_fun hz v
  obtain ⟨c,hc⟩ := hom_eq_scalar_of_ne_zero H Δ μ τ (b.comp g) hbg a
  have h : b.comp (c • g) = a := by
    rw [hc]
    apply LinearMap.ext
    intro v
    exact (b.restrictScalars K).map_smul c (g v)
  refine ⟨c • g, h, ?_⟩
  intro f hf
  apply LinearMap.ext
  intro v
  exact hi (DFunLike.congr_fun (hf.trans h.symm) v)

def normalized (a : V μ →ₗ[U] V τ) (b : V ν →ₗ[U] V τ) (hb : b ≠ 0)
    (edge : ∃ g : V μ →ₗ[U] V ν, g ≠ 0) : V μ →ₗ[U] V ν :=
  (existsUnique_factor a b hb edge).exists.choose

theorem factor_normalized (a : V μ →ₗ[U] V τ) (b : V ν →ₗ[U] V τ) (hb : b ≠ 0)
    (edge : ∃ g : V μ →ₗ[U] V ν, g ≠ 0) : b.comp (normalized a b hb edge) = a :=
  (existsUnique_factor a b hb edge).exists.choose_spec

theorem normalized_comp (a : V μ →ₗ[U] V τ) (b : V ν →ₗ[U] V τ) (c : V ρ →ₗ[U] V τ)
    (hb : b ≠ 0) (hc : c ≠ 0) (e₁ : ∃ f : V μ →ₗ[U] V ν, f ≠ 0)
    (e₂ : ∃ f : V ν →ₗ[U] V ρ, f ≠ 0) (e₃ : ∃ f : V μ →ₗ[U] V ρ, f ≠ 0) :
    (normalized b c hc e₂).comp (normalized a b hb e₁) = normalized a c hc e₃ := by
  apply (existsUnique_factor a c hc e₃).unique _ (factor_normalized ..)
  rw [← LinearMap.comp_assoc, factor_normalized, factor_normalized]

theorem unique_scalar (a : V μ →ₗ[U] V τ) (b : V ν →ₗ[U] V τ) (ha : a ≠ 0) (hb : b ≠ 0)
    (edge : ∃ g : V μ →ₗ[U] V ν, g ≠ 0) (g : V μ →ₗ[U] V ν) :
    ∃! c : K, g = c • normalized a b hb edge := by
  have hf : normalized a b hb edge ≠ 0 := by
    intro h
    exact ha (by simpa [h] using (factor_normalized a b hb edge).symm)
  obtain ⟨c,hc⟩ := hom_eq_scalar_of_ne_zero H Δ μ ν _ hf g
  exact ⟨c,hc,fun d hd => smul_left_injective K hf (hd.symm.trans hc)⟩

end BGG.Verma.NormalizedMaps
