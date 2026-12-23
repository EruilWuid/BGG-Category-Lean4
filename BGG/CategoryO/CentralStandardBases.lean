import BGG.CategoryO.CentralGrothendieckBasis

/-! The simple and Verma bases of the Grothendieck group of a central subcategory. -/
noncomputable section
namespace BGG.CentralGrothendieck
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO BGG.Center
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "O" => CharacterObject H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I" => Label H Δ χ
local notation "G" => Group H Δ χ
attribute [local instance] Verma.lieRingModule Verma.lieModule
  Verma.simpleLieRingModule Verma.simpleLieModule

/-- The classes of the simple modules indexed by this fiber constitute a basis. -/
def simpleBasis : Basis (I) ℤ G :=
  basis H Δ χ (simple H Δ χ) (by
    intro i
    change (weightCharacter (M := Verma.SimpleQuotient H Δ i.val) i.val : ℤ) = 1
    rw [Verma.simple_character_highest,Nat.cast_one]) (by
    intro i μ hn
    change (weightCharacter (M := Verma.SimpleQuotient H Δ i.val) μ : ℤ) = 0
    rw [Verma.simple_character_eq_zero_of_not_le H Δ _ _ hn,Nat.cast_zero])

@[simp] theorem simpleBasis_apply (i : I) :
    simpleBasis H Δ χ i = cls H Δ χ (simple H Δ χ i) :=
  basis_apply H Δ χ _ _ _ i

/-- The classes of the Verma modules indexed by this fiber constitute a basis. -/
def vermaBasis : Basis (I) ℤ G :=
  basis H Δ χ (verma H Δ χ) (by
    intro i
    change (weightCharacter (M := Verma.Space H Δ i.val) i.val : ℤ) = 1
    rw [Verma.character_highest,Nat.cast_one]) (by
    intro i μ hn
    change (weightCharacter (M := Verma.Space H Δ i.val) μ : ℤ) = 0
    rw [Verma.character_eq_zero_of_not_le H Δ _ _ hn,Nat.cast_zero])

@[simp] theorem vermaBasis_apply (i : I) :
    vermaBasis H Δ χ i = cls H Δ χ (verma H Δ χ i) :=
  basis_apply H Δ χ _ _ _ i

/-- Inside the ambient Grothendieck group the image is exactly the span of
the simple classes with the prescribed generalized central character. -/
theorem range_inclusion :
    (inclusion H Δ χ).range = Submodule.span ℤ
      (Set.range (fun i : I => GrothendieckGroup.classOf (H := H) (Δ := Δ)
        (CharacterObject.simple i.val))) := by
  rw [← Submodule.map_top,← (simpleBasis H Δ χ).span_eq,Submodule.map_span,← Set.range_comp]
  congr 2
  funext i
  rw [Function.comp_apply,simpleBasis_apply,inclusion_cls]
  rfl

end BGG.CentralGrothendieck
