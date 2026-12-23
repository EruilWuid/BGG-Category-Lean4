import BGG.Verma.SimpleHom
import BGG.CategoryO.FiniteWeights

/-! Scalar endomorphisms and the Hom delta formula for simple highest-weight modules. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] simpleLieRingModule simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A map out of the simple quotient is determined by its highest-weight generator. -/
theorem simple_hom_ext (μ : H →ₗ[K] K) {N : Type*} [AddCommGroup N]
    [Module (UniversalEnvelopingAlgebra K L) N]
    {f g : SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] N}
    (h : f (simpleGenerator H Δ μ) = g (simpleGenerator H Δ μ)) : f = g := by
  letI := Module.compHom N (algebraMap K (UniversalEnvelopingAlgebra K L))
  letI := IsScalarTower.of_compHom K (UniversalEnvelopingAlgebra K L) N
  let q := (maximalSubmodule H Δ μ).mkQ
  have he : f.comp q = g.comp q :=
    HighestWeightQuotient.hom_ext H (nPos H Δ) μ h
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (maximalSubmodule H Δ μ).mkQ_surjective x
  exact LinearMap.congr_fun he v

/-- Every endomorphism of a simple highest-weight module is a unique scalar. -/
theorem simple_endomorphism_eq_scalar (μ : H →ₗ[K] K)
    (f : SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ μ) :
    ∃! c : K, f = c • LinearMap.id := by
  have hm : f (simpleGenerator H Δ μ) ∈
      LieModule.weightSpace (SimpleQuotient H Δ μ) μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • f (simpleGenerator H Δ μ) = _
    rw [← map_smul, simpleGenerator_weight]
    exact (f.restrictScalars K).map_smul (μ h) (simpleGenerator H Δ μ)
  change f (simpleGenerator H Δ μ) ∈
    (LieModule.weightSpace (SimpleQuotient H Δ μ) μ).toSubmodule at hm
  rw [simple_highestWeightSpace_eq_span] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c,simple_hom_ext H Δ μ hc.symm,?_⟩
  intro d hd
  apply smul_left_injective K (simpleGenerator_ne_zero H Δ μ)
  have he := LinearMap.congr_fun hd (simpleGenerator H Δ μ)
  exact he.symm.trans hc.symm

/-- Distinct simple highest weights have no nonzero module map between them. -/
theorem simple_hom_eq_zero_of_ne (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (f : SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ ν) :
    f = 0 := by
  let q := (maximalSubmodule H Δ μ).mkQ
  have hz := hom_simple_eq_zero_of_ne H Δ μ ν hne (f.comp q)
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (maximalSubmodule H Δ μ).mkQ_surjective x
  exact LinearMap.congr_fun hz v

/-- The endomorphism space of the simple quotient has dimension one. -/
theorem finrank_simple_end (μ : H →ₗ[K] K) :
    Module.finrank K (SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
      SimpleQuotient H Δ μ) = 1 := by
  let E := SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ μ
  let W := LieModule.weightSpace (SimpleQuotient H Δ μ) μ
  let ev : E →ₗ[K] W := {
    toFun := fun f => ⟨f (simpleGenerator H Δ μ),by
      rw [LieModule.mem_weightSpace]
      intro h
      change UniversalEnvelopingAlgebra.ι K (h:L) • f (simpleGenerator H Δ μ) = _
      rw [← map_smul,simpleGenerator_weight]
      exact (f.restrictScalars K).map_smul _ _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective ev := by
    intro f g h
    exact simple_hom_ext H Δ μ (congrArg Subtype.val h)
  letI : FiniteDimensional K W :=
    (simpleQuotient_isInCategoryO H Δ μ).weightSpace_finite H Δ μ
  letI : FiniteDimensional K E := Module.Finite.of_injective ev hi
  have hd : Module.finrank K W = 1 := simple_character_highest H Δ μ
  have hle := (LinearMap.finrank_le_finrank_of_injective hi).trans_eq hd
  have hn : (LinearMap.id : E) ≠ 0 := by
    intro hz
    exact simpleGenerator_ne_zero H Δ μ (LinearMap.congr_fun hz (simpleGenerator H Δ μ))
  letI : Nontrivial E := ⟨⟨LinearMap.id,0,hn⟩⟩
  exact Nat.le_antisymm hle (Module.finrank_pos (R:=K) (M:=E))

/-- The simple-to-simple Hom dimension is the Kronecker delta of the highest weights. -/
theorem finrank_simple_hom (μ ν : H →ₗ[K] K) :
    Module.finrank K (SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
      SimpleQuotient H Δ ν) = @ite ℕ (μ = ν) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases he : μ = ν
  · subst ν
    simpa only [ite_true] using finrank_simple_end H Δ μ
  · rw [if_neg he]
    letI : Subsingleton (SimpleQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L]
        SimpleQuotient H Δ ν) := ⟨fun f g =>
      (simple_hom_eq_zero_of_ne H Δ μ ν he f).trans
        (simple_hom_eq_zero_of_ne H Δ μ ν he g).symm⟩
    exact Module.finrank_zero_of_subsingleton
end BGG.Verma
