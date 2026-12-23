import BGG.CategoryO.CentralGrothendieck
import BGG.Weight.FiniteTriangularBasis

/-! Integral bases of a central-character Grothendieck group (§1.12). -/
noncomputable section
namespace BGG.CentralGrothendieck
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO BGG.Center
open scoped Classical
attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule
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

local notation "C" => Obj H Δ χ
local notation "I" => Label H Δ χ
local notation "G" => Group H Δ χ
local notation "Lcls" => fun i => cls H Δ χ (simple H Δ χ i)
local notation "LEw" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)

/-- The fiber is finite even for a character not known in advance to occur. -/
theorem finite_labels : Finite (I) := by
  by_cases h : ∃ μ : Wt, centralCharacter H Δ μ = χ
  · obtain ⟨μ,rfl⟩ := h
    exact (centralCharacter_fiber_finite H Δ (harishChandraInvariantHom_surjective H Δ) μ).to_subtype
  · let : IsEmpty (I) := ⟨fun μ => h ⟨μ.val,μ.property⟩⟩
    infer_instance

/-- Every object class in the block lies in the integral span of its labelled simples. -/
theorem cls_mem_simple_span (X : C) :
    cls H Δ χ X ∈ Submodule.span ℤ (Set.range (Lcls)) := by
  let : IsNoetherianRing U := enveloping_isNoetherianRing
  let S := Submodule.span ℤ (Set.range (Lcls))
  have aux : ∀ {N : Type u} [AddCommGroup N] [Module U N],
      IsFiniteLength U N → ∀ [Module K N] [IsScalarTower K U N] [SMulCommClass U K N]
      (hO : IsInCategoryO K L H (nPos H Δ) N) (hχ : HasGeneralizedCentralCharacter χ N),
      cls H Δ χ ⟨CharacterObject.of hO,hχ⟩ ∈ S := by
    intro N _ _ hN
    induction hN with
    | @of_subsingleton N _ _ hs =>
      intro _ _ _ hO hχ
      let A : C := ⟨CharacterObject.of hO,hχ⟩
      let : Subsingleton A.val := hs
      change cls H Δ χ A ∈ S
      rw [cls_zero]
      exact S.zero_mem
    | @of_simple_quotient N _ _ Q _ hQ ih =>
      intro _ _ _ hO hχ
      let A : C := ⟨CharacterObject.of (hO.submodule Q),HasGeneralizedCentralCharacter.submodule χ hχ Q⟩
      let B : C := ⟨CharacterObject.of hO,hχ⟩
      let D : C := ⟨CharacterObject.of (hO.quotient Q),HasGeneralizedCentralCharacter.quotient χ hχ Q⟩
      have he : Function.Exact Q.subtype Q.mkQ := by
        intro z
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ⟨fun h => ⟨⟨z,h⟩,rfl⟩,fun ⟨q,h⟩ => h ▸ q.property⟩
      obtain ⟨μ,⟨e⟩⟩ := (hO.quotient Q).exists_simpleQuotient_equiv H Δ
      let : Nontrivial (N ⧸ Q) := IsSimpleModule.nontrivial U _
      have hc : centralCharacter H Δ μ = χ := scalar_character_eq_of_generalized χ _
        (HasGeneralizedCentralCharacter.quotient χ hχ Q) (central_smul_of_simpleQuotient_equiv H Δ μ e)
      have hD : cls H Δ χ D = cls H Δ χ (simple H Δ χ ⟨μ,hc⟩) := cls_iso H Δ χ _ _ e
      change cls H Δ χ B ∈ S
      rw [cls_exact H Δ χ A B D Q.subtype Q.mkQ Subtype.val_injective Q.mkQ_surjective he,hD]
      exact S.add_mem (ih (hO.submodule Q) A.property)
        (Submodule.subset_span (Set.mem_range_self (⟨μ,hc⟩ : I)))
  exact aux (X.val.isInO.isFiniteLength H Δ) X.val.isInO X.property

/-- The block simple classes generate its exact-sequence Grothendieck group. -/
theorem simple_span : Submodule.span ℤ (Set.range (Lcls)) = ⊤ := by
  let S := Submodule.span ℤ (Set.range (Lcls))
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨a,rfl⟩ := (relations H Δ χ).mkQ_surjective x
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single X n =>
    rw [show Finsupp.single X n = n • Finsupp.single X (1 : ℤ) by simp,map_smul]
    exact S.smul_mem n (cls_mem_simple_span H Δ χ X)

/-- Recording the multiplicities of just the weights in the fiber already detects every class. -/
theorem weightMap_injective : Function.Injective (weightMap H Δ χ) := by
  let := rootWeightOrder Δ
  apply LinearMap.injective_of_linearIndependent (simple_span H Δ χ)
  apply linearIndependent_of_unitriangular
  · intro i
    change weightMap H Δ χ (cls H Δ χ (simple H Δ χ i)) i = 1
    rw [weightMap_cls]
    change (weightCharacter (M := Verma.SimpleQuotient H Δ i.val) i.val : ℤ) = 1
    rw [Verma.simple_character_highest,Nat.cast_one]
  · intro i j hj
    change weightMap H Δ χ (cls H Δ χ (simple H Δ χ i)) j = 0
    rw [weightMap_cls]
    change (weightCharacter (M := Verma.SimpleQuotient H Δ i.val) j.val : ℤ) = 0
    rw [Verma.simple_character_eq_zero_of_not_le H Δ _ _ hj,Nat.cast_zero]

/-- The inclusion of a central subcategory induces a genuine injection on K₀. -/
theorem inclusion_injective : Function.Injective (inclusion H Δ χ) := by
  intro x y he
  apply weightMap_injective H Δ χ
  funext μ
  exact congrArg (fun z => (GrothendieckGroup.character H Δ z).val μ.val) he

/-- Any family in the central subcategory with a one-dimensional leading
weight and weights below its index gives a basis over the integers. -/
def basis (X : I → C)
    (hd : ∀ i, formalCharacter H (X i).val i.val = 1)
    (hs : ∀ i μ, ¬ LEw μ i.val → formalCharacter H (X i).val μ = 0) :
    Basis (I) ℤ G := by
  let := rootWeightOrder Δ
  let := finite_labels H Δ χ
  refine TriangularBasis.basis (weightMap H Δ χ) (weightMap_injective H Δ χ)
    (fun i => cls H Δ χ (X i)) ?_ ?_
  · intro i
    rw [weightMap_cls,hd]
  · intro i j hj
    rw [weightMap_cls]
    exact hs i j.val hj

@[simp] theorem basis_apply (X : I → C)
    (hd : ∀ i, formalCharacter H (X i).val i.val = 1)
    (hs : ∀ i μ, ¬ LEw μ i.val → formalCharacter H (X i).val μ = 0) (i : I) :
    basis H Δ χ X hd hs i = cls H Δ χ (X i) := by
  let := rootWeightOrder Δ
  let := finite_labels H Δ χ
  unfold basis
  exact TriangularBasis.basis_apply _ _ _ _ _ _

end BGG.CentralGrothendieck
