import BGG.Lie.FiniteRepresentationSplitting
import BGG.Weight.FiniteBasis
import BGG.CategoryO.Character
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fin.Tuple.Sort

/-! Homogeneous bases ordered by decreasing weights for the direct proof of §3.6. -/
set_option Elab.async false
noncomputable section
namespace BGG.DirectVermaFlag
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {E : Type*} [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
local notation "Idx" => Fin (finrank K E)
local notation "ι" => UniversalEnvelopingAlgebra.ι K

/-- A linear extension of the given partial order permits ties only where
they cause no issue for strict inequalities. -/
theorem order_indices {A J : Type*} [PartialOrder A] [LinearOrder J]
    {n : ℕ} (f : Fin n → A) (key : A → J)
    (hk : ∀ i j, f i < f j → key (f i) < key (f j)) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun i => key (f (σ i))) ∧
      ∀ i j, f (σ i) < f (σ j) → j < i := by
  let t := fun i => OrderDual.toDual (key (f i))
  let σ := Tuple.sort t
  have hs : Antitone (fun i => key (f (σ i))) := fun _ _ h => Tuple.monotone_sort t h
  exact ⟨σ,hs,fun i j h => lt_of_not_ge (fun hle => (hk _ _ h).not_ge (hs hle))⟩

/-- A homogeneous basis in which every strictly larger weight occurs earlier. -/
structure Ordered (E : Type*) [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E] where
  vec : Basis (Fin (finrank K E)) K E
  wt : Fin (finrank K E) → Wt
  eigen : ∀ i (h : H), ι (h : L) • vec i = wt i h • vec i
  earlier : ∀ i j, WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) (wt i) (wt j) → wt i ≠ wt j → j < i

theorem exists_ordered [Module.Finite K E] [IsAlgClosed K] :
    Nonempty (Ordered H Δ E) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  obtain ⟨b,f,hb⟩ := (FiniteRepresentation.weightSemisimple (M := E) H).exists_fin_weightBasis
  let := weightOrder (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root
  have hmon : StrictMono (toLinearExtension : (Wt) →o LinearExtension (Wt)) :=
    toLinearExtension.monotone.strictMono_of_injective (fun _ _ h => h)
  obtain ⟨σ,_,hσ⟩ := order_indices f toLinearExtension (fun _ _ h => hmon h)
  refine ⟨⟨b.reindex σ.symm,fun i => f (σ i),?_,?_⟩⟩
  · intro i h
    rw [Basis.reindex_apply,Equiv.symm_symm]
    exact hb _ _
  · exact fun i j hle hne => hσ i j (lt_of_le_of_ne hle hne)

theorem Ordered.count (b : Ordered H Δ E) (μ : Wt) :
    (Nat.card {i : Idx // b.wt i = μ} : ℤ) = formalCharacter H E μ := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  change _ = (weightCharacter (M := E) μ : ℤ)
  rw [weightCharacter_eq_card_basis b.vec b.wt b.eigen]

/-- All simple raising operators act strictly triangularly in this basis. -/
theorem Ordered.raising (b : Ordered H Δ E) (i : Idx) (a : Δ.support) :
    ι ((generatorBasis H Δ).e a) • b.vec i ∈
      Submodule.span K (b.vec '' {j | j < i}) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  let x := (generatorBasis H Δ).e a
  let α := (rootSystem H).root a
  have he (h : H) : ⁅(h : L),x⁆ = α h • x := by
    simpa only [x,α,generatorBasis_baseSupp,LieSubalgebra.coe_bracket_of_module] using
      ((generatorBasis H Δ).baseSupp_apply_smul_e a h).symm
  have hv : b.vec i ∈ LieModule.weightSpace E (b.wt i) :=
    (LieModule.mem_weightSpace _ _).mpr (b.eigen i)
  have hmem := lie_mem_weightSpace_of_root H α (b.wt i) x he hv
  change ι x • b.vec i ∈ (LieModule.weightSpace E (b.wt i + α)).toSubmodule at hmem
  rw [weightSpace_eq_span_basis b.vec b.wt b.eigen] at hmem
  refine Submodule.span_mono (Set.image_mono ?_) hmem
  intro j hj
  change b.wt j = b.wt i + α at hj
  apply b.earlier i j
  · rw [hj]
    exact weightLE_add_simpleRoot (fun i : Δ.support => (rootSystem H).root i) (b.wt i) a
  · rw [hj]
    intro hz
    exact (rootSystem H).ne_zero a (add_left_cancel (hz.symm.trans (add_zero _).symm))

end BGG.DirectVermaFlag
