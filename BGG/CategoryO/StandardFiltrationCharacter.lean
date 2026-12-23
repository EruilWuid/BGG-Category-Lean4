import BGG.CategoryO.StandardFiltrationMultiplicity
import BGG.CategoryO.VermaCharacterBasis

/-! Character expansions and independent multiplicities of actual Verma filtrations. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

abbrev VermaFiltration := StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) M

namespace StandardFiltration
variable (F : VermaFiltration (M:=M) H Δ)

def vermaFactorCharacter (n : ℕ) : (H →ₗ[K] K) → ℤ :=
  if hi : n < F.length then Verma.formalCharacter H Δ (F.label ⟨n,hi⟩) else 0

/-- Additivity along the actual submodule chain. -/
theorem verma_character_step (hO : IsInCategoryO K L H (nPos H Δ) M)
    (n : ℕ) (hn : n ≤ F.length) :
    formalCharacter H (F.step n) = ∑ i ∈ Finset.range n, F.vermaFactorCharacter H Δ i := by
  induction n with
  | zero =>
    haveI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
    funext χ
    simp [formalCharacter, weightCharacter, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    have hlt : n < F.length := Nat.lt_of_succ_le hn
    have hadd := (hO.submodule (F.step (n+1))).formalCharacter_submodule_add_quotient H Δ
      ((F.step n).comap (F.step (n+1)).subtype)
    have hleft := formalCharacter_eq_of_equiv (H:=H)
      (Submodule.comapSubtypeEquivOfLe (F.step_le_successor n))
    have hright : formalCharacter H
        ((F.step (n+1)) ⧸ (F.step n).comap (F.step (n+1)).subtype) =
        Verma.formalCharacter H Δ (F.label ⟨n,hlt⟩) :=
      formalCharacter_eq_of_equiv (F.factor ⟨n,hlt⟩)
    rw [hadd, hleft, hright, ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]
    exact congrArg (fun c => (∑ i ∈ Finset.range n, F.vermaFactorCharacter H Δ i) + c)
      (by simp [vermaFactorCharacter, hlt])

/-- The character expansion is proved from a real Verma flag. -/
theorem verma_character (hO : IsInCategoryO K L H (nPos H Δ) M) :
    formalCharacter H M = ∑ i : Fin F.length, Verma.formalCharacter H Δ (F.label i) := by
  have hs := F.verma_character_step H Δ hO F.length le_rfl
  have ht := formalCharacter_eq_of_equiv (H:=H) (LinearEquiv.ofTop (F.step F.length) F.exhaustive)
  rw [ht] at hs
  rw [hs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [vermaFactorCharacter, i.isLt]
end StandardFiltration

/-- Coordinates in the proved Verma character basis. These need not be nonnegative
for an arbitrary object; a genuine Verma flag proves nonnegativity. -/
def vermaMultiplicity (hO : IsInCategoryO K L H (nPos H Δ) M) :
    (H →ₗ[K] K) →₀ ℤ :=
  (vermaCharacterBasis H Δ).repr ⟨formalCharacter H M,
    hO.formalCharacter_mem_characterLattice H Δ⟩

/-- Actual quotient counts compute the Verma-basis coordinates. -/
theorem StandardFiltration.vermaMultiplicity_eq_vector
    (F : VermaFiltration (M:=M) H Δ) (hO : IsInCategoryO K L H (nPos H Δ) M) :
    vermaMultiplicity H Δ hO = F.multiplicityVector := by
  have he : (⟨formalCharacter H M, hO.formalCharacter_mem_characterLattice H Δ⟩ :
      characterLattice H Δ) = ∑ i : Fin F.length, vermaCharacterBasis H Δ (F.label i) := by
    apply Subtype.ext
    change formalCharacter H M = (characterLattice H Δ).subtype _
    rw [map_sum]
    simpa only [Submodule.subtype_apply, vermaCharacterBasis_val] using F.verma_character H Δ hO
  unfold vermaMultiplicity
  rw [he, map_sum]
  simp only [Basis.repr_self, StandardFiltration.multiplicityVector]

/-- Humphreys 3.7: the factor count does not depend on a choice of Verma flag. -/
theorem StandardFiltration.verma_multiplicity_independent
    (F G : VermaFiltration (M:=M) H Δ) (hO : IsInCategoryO K L H (nPos H Δ) M)
    (μ : H →ₗ[K] K) : F.multiplicity μ = G.multiplicity μ := by
  have he : F.multiplicityVector = G.multiplicityVector :=
    (F.vermaMultiplicity_eq_vector H Δ hO).symm.trans (G.vermaMultiplicity_eq_vector H Δ hO)
  have hx := congrArg (fun v : (H →ₗ[K] K) →₀ ℤ => v μ) he
  rw [F.multiplicityVector_apply, G.multiplicityVector_apply] at hx
  exact_mod_cast hx

/-- A genuine Verma flag proves nonnegative Verma-basis coefficients. -/
theorem StandardFiltration.vermaMultiplicity_nonneg
    (F : VermaFiltration (M:=M) H Δ) (hO : IsInCategoryO K L H (nPos H Δ) M)
    (μ : H →ₗ[K] K) : 0 ≤ vermaMultiplicity H Δ hO μ := by
  rw [F.vermaMultiplicity_eq_vector H Δ hO, F.multiplicityVector_apply]
  exact_mod_cast Nat.zero_le _
/-- In particular, the length of an actual Verma flag is independent of the flag. -/
theorem StandardFiltration.verma_length_independent
    (F G : VermaFiltration (M:=M) H Δ) (hO : IsInCategoryO K L H (nPos H Δ) M) :
    F.length = G.length := by
  have he : F.multiplicityVector = G.multiplicityVector :=
    (F.vermaMultiplicity_eq_vector H Δ hO).symm.trans (G.vermaMultiplicity_eq_vector H Δ hO)
  have hx := congrArg (Finsupp.linearCombination ℤ (fun _ : H →ₗ[K] K => (1 : ℤ))) he
  rw [F.multiplicityVector_total, G.multiplicityVector_total] at hx
  exact_mod_cast hx
variable {N P : Type*}
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]

/-- Verma-basis coordinates are additive on an actual short exact sequence in O. -/
theorem vermaMultiplicity_add_of_exact
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N)
    (hP : IsInCategoryO K L H (nPos H Δ) P)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
    (g : N →ₗ[UniversalEnvelopingAlgebra K L] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    vermaMultiplicity H Δ hN = vermaMultiplicity H Δ hM + vermaMultiplicity H Δ hP := by
  unfold vermaMultiplicity
  rw [← map_add]
  congr 1
  apply Subtype.ext
  exact hN.formalCharacter_add_of_exact H Δ f g hf hg hex

/-- The coordinates depend only on the module isomorphism class. -/
theorem vermaMultiplicity_eq_of_equiv
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N)
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N) :
    vermaMultiplicity H Δ hM = vermaMultiplicity H Δ hN := by
  unfold vermaMultiplicity
  congr 1
  apply Subtype.ext
  exact formalCharacter_eq_of_equiv e
end BGG
