import BGG.CategoryO.Character
import BGG.CategoryO.JointFiberLinkage

/-! The weights and the generalized central character of an indecomposable
object of category O, as in Sections 1.1 and 1.12. -/
noncomputable section
namespace BGG.CategoryO
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  {M : Type (max u v)} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Z" => Subalgebra.center K (UniversalEnvelopingAlgebra K L)
variable (hO : IsInCategoryO K L H (nPos H Δ) M)
include hO

/-- Every weight of an indecomposable belongs to a single, uniquely
determined root-lattice coset. -/
theorem indecomposable_weight_coset (hind : ModuleIndecomposable U M) :
    ∃! q : RootCoset H, ∀ μ : H →ₗ[K] K, formalCharacter H M μ ≠ 0 → rootCosetOf H μ = q := by
  let := hind.1
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  obtain ⟨p,hp⟩ := indecomposable_joint_component H Δ hO hind
  have ht : rootCosetSubmodule (M := M) H p.1 = ⊤ := top_unique (hp ▸ inf_le_left)
  have hs (μ : H →ₗ[K] K) (hμ : formalCharacter H M μ ≠ 0) : rootCosetOf H μ = p.1 := by
    by_contra hn
    have hd := (rootCosetSubmodule_independent (M := M) H).pairwiseDisjoint hn
    change Disjoint (rootCosetSubmodule (M := M) H (rootCosetOf H μ))
      (rootCosetSubmodule (M := M) H p.1) at hd
    have hz : rootCosetSubmodule (M := M) H (rootCosetOf H μ) = ⊥ := by
      rw [ht] at hd
      exact disjoint_top.mp hd
    have hw : (LieModule.weightSpace M μ).toSubmodule = ⊥ := by
      apply bot_unique
      intro x hx
      have hy : x ∈ rootCosetSubmodule (M := M) H (rootCosetOf H μ) :=
        weightSpace_le_rootCosetWeightSpace H μ hx
      rw [hz] at hy
      exact hy
    apply hμ
    change (Module.finrank K (LieModule.weightSpace M μ).toSubmodule : ℤ) = 0
    rw [hw,finrank_bot,Nat.cast_zero]
  refine ⟨p.1,hs,?_⟩
  intro q hq
  obtain ⟨μ,hμ⟩ := Function.ne_iff.mp (hO.formalCharacter_ne_zero H Δ)
  exact (hq μ hμ).symm.trans (hs μ hμ)

/-- The unique generalized character of an indecomposable is an actual
highest-weight central character. -/
theorem indecomposable_central_character (hind : ModuleIndecomposable U M) :
    ∃! χ : Z →ₐ[K] K, HasGeneralizedCentralCharacter (M := M) χ ∧
      ∃ μ : H →ₗ[K] K, χ = Center.centralCharacter H Δ μ := by
  let := hind.1
  obtain ⟨p,hp⟩ := indecomposable_joint_component H Δ hO hind
  have ht : Center.centralCharacterSpace (M := M) p.2 = ⊤ := top_unique (hp ▸ inf_le_right)
  obtain ⟨μ,hμ⟩ := Center.generalizedCentralSpace_character H Δ hO (p.2 : Z → K)
    (show Center.centralCharacterSpace (M := M) p.2 ≠ ⊥ by rw [ht]; exact top_ne_bot)
  refine ⟨p.2,⟨(hasGeneralizedCentralCharacter_iff_space_eq_top (M := M) p.2).mpr ht,
    μ,AlgHom.ext (congrFun hμ)⟩,?_⟩
  intro χ hχ
  by_contra hn
  have hd := (Center.centralCharacterSpace_independent (M := M) (K := K) (L := L)).pairwiseDisjoint hn
  change Disjoint (Center.centralCharacterSpace (M := M) χ)
    (Center.centralCharacterSpace (M := M) p.2) at hd
  rw [ht,(hasGeneralizedCentralCharacter_iff_space_eq_top (M := M) χ).mp hχ.1] at hd
  exact top_ne_bot (disjoint_top.mp hd)

end BGG.CategoryO
