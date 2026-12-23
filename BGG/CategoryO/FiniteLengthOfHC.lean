import BGG.Center.CharacterFiniteness
import BGG.CategoryO.FiniteLength

noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- HC surjectivity is sufficient for finite length of every actual O object.
All remaining finiteness and orbit-separation steps are proved, not hypotheses. -/
theorem IsInCategoryO.isFiniteLength_of_harishChandra_surjective
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (hsurj : Function.Surjective (harishChandraInvariantHom H Δ)) :
    IsFiniteLength (UniversalEnvelopingAlgebra K L) M := by
  classical
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  obtain ⟨weights, hweights⟩ := exists_finite_subquotient_characters H Δ hO
  let S : Finset (H →ₗ[K] K) := weights.toFinset.biUnion
    (fun ν => (weylDotOrbit_finite H Δ ν).toFinset)
  apply IsInCategoryO.isFiniteLength_of_simple_subquotient_weights H Δ hO S
  intro Q J hsimp
  let := hsimp
  let := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K L) (Q ⧸ J)
  have hOJ := (IsInCategoryO.submodule hO Q).quotient J
  obtain ⟨μ, v, hv, hhighest⟩ := hOJ.exists_highestWeightVector H Δ
  let f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] (Q ⧸ J) :=
    HighestWeightQuotient.lift H (nPos H Δ) μ hhighest
  have hfgen : f (Verma.generator H Δ μ) = v := HighestWeightQuotient.lift_generator _ _ _ _
  have hf : Function.Surjective f := LinearMap.surjective_of_ne_zero (by
    intro hz
    apply hv
    rw [← hfgen, hz, LinearMap.zero_apply])
  have hc := hweights Q J (centralCharacter H Δ μ) inferInstance
    (central_smul_of_surjective H Δ μ f hf)
  obtain ⟨ν, hν, hchar⟩ := List.mem_map.mp hc
  have horbit := weylDotOrbit_of_centralCharacter_eq H Δ hsurj μ ν hchar.symm
  refine ⟨μ, ?_, v, hv, hhighest⟩
  exact Finset.mem_biUnion.mpr ⟨ν, List.mem_toFinset.mpr hν,
    (weylDotOrbit_finite H Δ ν).mem_toFinset.mpr horbit⟩

end BGG
