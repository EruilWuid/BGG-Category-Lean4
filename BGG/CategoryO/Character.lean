import BGG.CategoryO.FiniteWeights
import BGG.Weight.ExactCharacter

/-! Formal characters of objects of O and exact additivity. -/
noncomputable section
namespace BGG
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L)
  (M : Type*) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Integer coefficients of the formal character for the given enveloping action.
For objects of O, `IsInCategoryO.weightSpace_finite` validates every coefficient. -/
def formalCharacter : (H →ₗ[K] K) → ℤ := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  exact fun χ => weightCharacter (M := M) χ

variable {H M}
  {N P : Type*}
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]

/-- Isomorphic enveloping modules have identical character functions. -/
theorem formalCharacter_eq_of_equiv (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N) :
    formalCharacter H M = formalCharacter H N := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := N)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := N)
  funext χ
  let f := weightSpaceMap ((envelopingLinearMapToLie e.toLinearMap).restrictLie H) χ
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro y
      refine ⟨weightSpaceMap ((envelopingLinearMapToLie e.symm.toLinearMap).restrictLie H) χ y, ?_⟩
      exact Subtype.ext (e.apply_symm_apply _)
  exact congrArg (fun n : ℕ => (n : ℤ)) (LinearEquiv.ofBijective f hf).finrank_eq

variable [CharZero K] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

/-- Exact additivity for an actual object of O. Finite weight spaces are proved,
rather than an additional input required of the caller. -/
theorem IsInCategoryO.formalCharacter_add_of_exact
    (hO : IsInCategoryO K L H (nPos H Δ) N)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
    (g : N →ₗ[UniversalEnvelopingAlgebra K L] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    formalCharacter H N = formalCharacter H M + formalCharacter H P := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := N)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := N)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := P)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := P)
  funext χ
  let := hO.weightSpace_finite H Δ χ
  have he : LinearMap.range ((envelopingLinearMapToLie f).restrictLie H).toLinearMap =
      LinearMap.ker ((envelopingLinearMapToLie g).restrictLie H).toLinearMap := by
    ext n
    exact (hex n).symm
  have h := weightCharacter_add_of_exact
    ((envelopingLinearMapToLie f).restrictLie H)
    ((envelopingLinearMapToLie g).restrictLie H) hf hg he hO.2.1 χ
  change (weightCharacter (M := N) χ : ℤ) =
    (weightCharacter (M := M) χ : ℤ) + (weightCharacter (M := P) χ : ℤ)
  exact_mod_cast h

/-- The character identity for a submodule and its quotient. -/
theorem IsInCategoryO.formalCharacter_submodule_add_quotient
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    formalCharacter H M = formalCharacter H Q + formalCharacter H (M ⧸ Q) := by
  apply hO.formalCharacter_add_of_exact H Δ Q.subtype Q.mkQ
    Subtype.val_injective Q.mkQ_surjective
  intro m
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.property⟩

/-- A nonzero object of O has a nonzero formal character. -/
theorem IsInCategoryO.formalCharacter_ne_zero
    (hO : IsInCategoryO K L H (nPos H Δ) M) [Nontrivial M] :
    formalCharacter H M ≠ 0 := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  intro he
  obtain ⟨μ, v, hv0, hv⟩ := hO.exists_highestWeightVector H Δ
  have hvw : v ∈ LieModule.weightSpace M μ := (LieModule.mem_weightSpace μ v).mpr hv.2
  let := hO.weightSpace_finite H Δ μ
  have hp : 0 < Module.finrank K (LieModule.weightSpace M μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hvw⟩, fun hz => hv0 (congrArg Subtype.val hz)⟩
  have hz : (Module.finrank K (LieModule.weightSpace M μ) : ℤ) = 0 := congrFun he μ
  have hz' : Module.finrank K (LieModule.weightSpace M μ) = 0 := by exact_mod_cast hz
  exact (Nat.ne_of_gt hp) hz'

/-- The formal character detects the zero object in O. -/
theorem IsInCategoryO.formalCharacter_eq_zero_iff
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    formalCharacter H M = 0 ↔ Subsingleton M := by
  constructor
  · intro he
    cases subsingleton_or_nontrivial M with
    | inl hs => exact hs
    | inr hn =>
      let := hn
      exact (hO.formalCharacter_ne_zero H Δ he).elim
  · intro hs
    let := hs
    funext χ
    simp only [formalCharacter, weightCharacter, Module.finrank_zero_of_subsingleton,
      Nat.cast_zero, Pi.zero_apply]

end BGG
