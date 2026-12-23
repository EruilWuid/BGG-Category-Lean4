import BGG.Verma.Hom
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Enveloping.NoetherianIntersection

/-! Every actual Verma module has a unique simple submodule, essential in every nonzero submodule. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- A genuine Verma submodule is a left negative-enveloping ideal under the actual PBW equivalence. -/
def negativePBWSubmodule (Q : Submodule U (Space H Δ μ)) : Submodule UN UN where
  carrier := {u | (pbwEquiv H Δ μ).symm u ∈ Q}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change (pbwEquiv H Δ μ).symm (u+v) ∈ Q
    rw [map_add]
    exact Q.add_mem hu hv
  smul_mem' := by
    intro a u hu
    change (pbwEquiv H Δ μ).symm u ∈ Q at hu
    change (pbwEquiv H Δ μ).symm (a*u) ∈ Q
    rw [pbwEquiv_symm_apply,map_mul,mul_smul]
    exact Q.smul_mem _ (by simpa only [pbwEquiv_symm_apply] using hu)

/-- A nonzero actual Verma submodule gives a nonzero left negative-enveloping ideal. -/
theorem negativePBWSubmodule_ne_bot (Q : Submodule U (Space H Δ μ)) (hQ : Q ≠ ⊥) :
    negativePBWSubmodule H Δ μ Q ≠ ⊥ := by
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff Q).mp hQ
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨pbwEquiv H Δ μ v,?_,?_⟩
  · change (pbwEquiv H Δ μ).symm ((pbwEquiv H Δ μ) v) ∈ Q
    simpa only [LinearEquiv.symm_apply_apply] using hv
  · exact (map_ne_zero_iff _ (pbwEquiv H Δ μ).injective).mpr hv0

/-- Every two nonzero actual Verma submodules have nonzero intersection. -/
theorem submodule_inf_ne_bot (Q T : Submodule U (Space H Δ μ)) (hQ : Q ≠ ⊥) (hT : T ≠ ⊥) :
    Q ⊓ T ≠ ⊥ := by
  letI : IsDomain UN := enveloping_isDomain
  letI : IsNoetherianRing UN := enveloping_isNoetherianRing
  obtain ⟨u,hu,hu0⟩ := (Submodule.ne_bot_iff _).mp
    (Enveloping.left_submodule_inf_ne_bot (negativePBWSubmodule H Δ μ Q)
      (negativePBWSubmodule H Δ μ T) (negativePBWSubmodule_ne_bot H Δ μ Q hQ)
      (negativePBWSubmodule_ne_bot H Δ μ T hT))
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨(pbwEquiv H Δ μ).symm u,hu,?_⟩
  exact (map_ne_zero_iff _ (pbwEquiv H Δ μ).symm.injective).mpr hu0

/-- A single actual simple submodule lies in every nonzero Verma submodule. -/
theorem exists_least_simple_submodule :
    ∃ S : Submodule U (Space H Δ μ), IsAtom S ∧
      ∀ Q : Submodule U (Space H Δ μ), Q ≠ ⊥ → S ≤ Q := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  letI := (isFiniteLength_iff_isNoetherian_isArtinian.mp ((isInCategoryO H Δ μ).isFiniteLength H Δ)).2
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule U (Space H Δ μ))
  refine ⟨S,hS,?_⟩
  intro Q hQ
  have he : S ⊓ Q = S := (hS.le_iff_eq (submodule_inf_ne_bot H Δ μ S Q hS.ne_bot hQ)).mp inf_le_left
  rw [← he]
  exact inf_le_right

end BGG.Verma
