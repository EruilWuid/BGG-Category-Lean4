import BGG.CategoryO.Grothendieck
import BGG.CategoryO.CentralBlockClosure

/-! The exact-sequence presentation for the Grothendieck group of a
generalized central-character subcategory (§1.12). -/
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

/-- Generators are genuine objects of O with the specified generalized character. -/
abbrev Obj := {M : O // HasGeneralizedCentralCharacter χ M}

/-- Highest weights with the given central character. -/
abbrev Label := {μ : Wt // centralCharacter H Δ μ = χ}

local notation "C" => Obj H Δ χ
local notation "I" => Label H Δ χ

/-- The defining isomorphism and short exact sequence relations on block objects. -/
inductive Relation : (C →₀ ℤ) → Prop where
  | iso (M N : C) (e : M.val ≃ₗ[U] N.val) :
      Relation (Finsupp.single M 1 - Finsupp.single N 1)
  | exact (M N P : C) (f : M.val →ₗ[U] N.val) (g : N.val →ₗ[U] P.val)
      (hi : Function.Injective f) (hs : Function.Surjective g) (he : Function.Exact f g) :
      Relation (Finsupp.single N 1 - Finsupp.single M 1 - Finsupp.single P 1)

/-- All integral combinations of the defining block relations. -/
def relations : Submodule ℤ (C →₀ ℤ) := Submodule.span ℤ {r | Relation H Δ χ r}

/-- Grothendieck group of the central subcategory. -/
abbrev Group := (C →₀ ℤ) ⧸ relations H Δ χ

local notation "G" => Group H Δ χ

/-- Class of a block object. -/
def cls (M : C) : G := (relations H Δ χ).mkQ (Finsupp.single M 1)

theorem cls_iso (M N : C) (e : M.val ≃ₗ[U] N.val) : cls H Δ χ M = cls H Δ χ N := by
  apply sub_eq_zero.mp
  rw [cls,cls,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Relation.iso M N e))

theorem cls_exact (M N P : C) (f : M.val →ₗ[U] N.val) (g : N.val →ₗ[U] P.val)
    (hi : Function.Injective f) (hs : Function.Surjective g) (he : Function.Exact f g) :
    cls H Δ χ N = cls H Δ χ M + cls H Δ χ P := by
  apply sub_eq_zero.mp
  rw [← sub_sub,cls,cls,cls,← map_sub,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (Relation.exact M N P f g hi hs he))

theorem cls_zero (M : C) [Subsingleton M.val] : cls H Δ χ M = 0 := by
  have he : Function.Exact (LinearMap.id : M.val →ₗ[U] M.val) (LinearMap.id : M.val →ₗ[U] M.val) :=
    fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => Subsingleton.elim _ _⟩
  have h := cls_exact H Δ χ M M M LinearMap.id LinearMap.id Function.injective_id Function.surjective_id he
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- Passing from block objects to ambient classes respects both relations. -/
def inclusion : G →ₗ[ℤ] GrothendieckGroup H Δ := by
  let f := Finsupp.linearCombination ℤ (fun M : C => GrothendieckGroup.classOf M.val)
  have hs (M : C) : f (Finsupp.single M 1) = GrothendieckGroup.classOf M.val := by simp [f]
  refine (relations H Δ χ).liftQ f (Submodule.span_le.mpr ?_)
  intro r hr
  change f r = 0
  cases hr with
  | iso M N e =>
    rw [map_sub,hs,hs,sub_eq_zero]
    exact GrothendieckGroup.classOf_eq_of_equiv e
  | exact M N P i p hi hp he =>
    rw [map_sub,map_sub,hs,hs,hs,sub_sub,sub_eq_zero]
    exact GrothendieckGroup.classOf_add_of_exact i p hi hp he

@[simp] theorem inclusion_cls (M : C) :
    inclusion H Δ χ (cls H Δ χ M) = GrothendieckGroup.classOf M.val := by
  simp [inclusion,cls]

/-- Class of the simple object labelled by a weight in the central fiber. -/
def simple (μ : I) : C :=
  ⟨CharacterObject.simple μ.val,by
    change HasGeneralizedCentralCharacter χ (Verma.SimpleQuotient H Δ μ.val)
    apply hasGeneralizedCentralCharacter_of_scalar
    intro z x
    rw [central_smul_simpleQuotient H Δ μ.val,μ.property]⟩

/-- Class of the Verma object labelled by a weight in the central fiber. -/
def verma (μ : I) : C :=
  ⟨CharacterObject.verma μ.val,by
    change HasGeneralizedCentralCharacter χ (Verma.Space H Δ μ.val)
    apply hasGeneralizedCentralCharacter_of_scalar
    intro z x
    rw [central_smul H Δ μ.val,μ.property]⟩

/-- Weight multiplicity coordinates restricted to the central fiber. -/
def weightMap : G →ₗ[ℤ] (I → ℤ) :=
  LinearMap.pi fun μ => (LinearMap.proj μ.val).comp
    ((characterLattice H Δ).subtype.comp
      ((GrothendieckGroup.character H Δ).comp (inclusion H Δ χ)))

@[simp] theorem weightMap_cls (M : C) (μ : I) :
    weightMap H Δ χ (cls H Δ χ M) μ = formalCharacter H M.val μ.val := by
  change (GrothendieckGroup.character H Δ (inclusion H Δ χ (cls H Δ χ M))).val μ.val = _
  rw [inclusion_cls,GrothendieckGroup.character_classOf]
  rfl

end BGG.CentralGrothendieck
