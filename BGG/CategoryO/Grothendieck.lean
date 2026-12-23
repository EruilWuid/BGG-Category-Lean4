import BGG.CategoryO.VermaCharacterBasis

/-! A genuine Grothendieck group presentation by O objects and exact-sequence relations. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Objects used as generators of K₀, with their actual compatible scalar actions.
The carrier universe is fixed, as for the bundled category O. -/
structure CharacterObject where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [moduleK : Module K carrier]
  [moduleU : Module (UniversalEnvelopingAlgebra K L) carrier]
  [scalarTower : IsScalarTower K (UniversalEnvelopingAlgebra K L) carrier]
  [scalarComm : SMulCommClass (UniversalEnvelopingAlgebra K L) K carrier]
  isInO : IsInCategoryO K L H (nPos H Δ) carrier

attribute [instance] CharacterObject.addCommGroup CharacterObject.moduleK
  CharacterObject.moduleU CharacterObject.scalarTower CharacterObject.scalarComm
instance : CoeSort (CharacterObject H Δ) (Type u) := ⟨CharacterObject.carrier⟩

namespace CharacterObject
variable {H Δ}

def of {M : Type u} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hM : IsInCategoryO K L H (nPos H Δ) M) : CharacterObject H Δ where
  carrier := M
  isInO := hM

def verma (μ : H →ₗ[K] K) : CharacterObject H Δ := of (Verma.isInCategoryO H Δ μ)

def simple (μ : H →ₗ[K] K) : CharacterObject H Δ := of (Verma.simpleQuotient_isInCategoryO H Δ μ)

def character (M : CharacterObject H Δ) : characterLattice H Δ :=
  ⟨formalCharacter H M, M.isInO.formalCharacter_mem_characterLattice H Δ⟩

@[simp] theorem character_simple (μ : H →ₗ[K] K) :
    (simple μ : CharacterObject H Δ).character = simpleCharacterBasis H Δ μ := by
  apply Subtype.ext
  exact (simpleCharacterBasis_val H Δ μ).symm

@[simp] theorem character_verma (μ : H →ₗ[K] K) :
    (verma μ : CharacterObject H Δ).character = vermaCharacterBasis H Δ μ := by
  apply Subtype.ext
  exact (vermaCharacterBasis_val H Δ μ).symm

end CharacterObject

/-- Relations impose isomorphism invariance and additivity of every actual short exact sequence. -/
inductive GrothendieckRelation : ((CharacterObject H Δ) →₀ ℤ) → Prop
  | iso (M N : CharacterObject H Δ)
      (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N) :
      GrothendieckRelation (Finsupp.single M 1 - Finsupp.single N 1)
  | exact (M N P : CharacterObject H Δ)
      (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
      (g : N →ₗ[UniversalEnvelopingAlgebra K L] P)
      (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) :
      GrothendieckRelation (Finsupp.single N 1 - Finsupp.single M 1 - Finsupp.single P 1)

def grothendieckRelations : Submodule ℤ ((CharacterObject H Δ) →₀ ℤ) :=
  Submodule.span ℤ {r | GrothendieckRelation H Δ r}

/-- K₀ is the free abelian group on actual O objects modulo exact-sequence relations. -/
abbrev GrothendieckGroup := ((CharacterObject H Δ) →₀ ℤ) ⧸ grothendieckRelations H Δ

namespace GrothendieckGroup
variable {H Δ}

def classOf (M : CharacterObject H Δ) : GrothendieckGroup H Δ :=
  (grothendieckRelations H Δ).mkQ (Finsupp.single M 1)

theorem classOf_eq_of_equiv {M N : CharacterObject H Δ}
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N) : classOf M = classOf N := by
  apply sub_eq_zero.mp
  rw [classOf, classOf, ←map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (GrothendieckRelation.iso M N e))

theorem classOf_add_of_exact {M N P : CharacterObject H Δ}
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
    (g : N →ₗ[UniversalEnvelopingAlgebra K L] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) :
    classOf N = classOf M + classOf P := by
  have hz : classOf N - classOf M - classOf P = 0 := by
    rw [classOf, classOf, classOf, ←map_sub, ←map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (GrothendieckRelation.exact M N P f g hf hg he))
  exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)

variable (H Δ)
def freeCharacter : ((CharacterObject H Δ) →₀ ℤ) →ₗ[ℤ] characterLattice H Δ :=
  Finsupp.linearCombination ℤ CharacterObject.character

@[simp] theorem freeCharacter_single (M : CharacterObject H Δ) :
    freeCharacter H Δ (Finsupp.single M 1) = M.character := by
  simp [freeCharacter]

theorem relations_le_ker_character : grothendieckRelations H Δ ≤ (freeCharacter H Δ).ker := by
  apply Submodule.span_le.mpr
  intro r hr
  change freeCharacter H Δ r = 0
  cases hr with
  | iso M N e =>
    simp only [map_sub, freeCharacter_single, sub_eq_zero]
    apply Subtype.ext
    exact formalCharacter_eq_of_equiv e
  | exact M N P f g hf hg he =>
    simp only [map_sub, freeCharacter_single]
    apply Subtype.ext
    change formalCharacter H N - formalCharacter H M - formalCharacter H P = 0
    rw [N.isInO.formalCharacter_add_of_exact H Δ f g hf hg he]
    abel

/-- Character descends through the genuine defining relations of K₀. -/
def character : GrothendieckGroup H Δ →ₗ[ℤ] characterLattice H Δ :=
  (grothendieckRelations H Δ).liftQ (freeCharacter H Δ) (relations_le_ker_character H Δ)

@[simp] theorem character_classOf (M : CharacterObject H Δ) :
    character H Δ (classOf M) = M.character := freeCharacter_single H Δ M

/-- Candidate inverse defined from the irreducible character basis. -/
def fromCharacter : characterLattice H Δ →ₗ[ℤ] GrothendieckGroup H Δ :=
  (simpleCharacterBasis H Δ).constr ℤ (fun μ => classOf (CharacterObject.simple μ))

@[simp] theorem fromCharacter_simple (μ : H →ₗ[K] K) :
    fromCharacter H Δ (simpleCharacterBasis H Δ μ) = classOf (CharacterObject.simple μ) :=
  Basis.constr_basis _ _ _ _

theorem character_fromCharacter (v : characterLattice H Δ) :
    character H Δ (fromCharacter H Δ v) = v := by
  have he : (character H Δ).comp (fromCharacter H Δ) = LinearMap.id := by
    apply (simpleCharacterBasis H Δ).ext
    intro μ
    simp
  exact LinearMap.congr_fun he v

/-- The zero object has zero class, as a consequence of the exact-sequence relation. -/
theorem classOf_eq_zero_of_subsingleton (M : CharacterObject H Δ) [Subsingleton M] :
    classOf M = 0 := by
  have he : Function.Exact (LinearMap.id : M →ₗ[UniversalEnvelopingAlgebra K L] M)
      (LinearMap.id : M →ₗ[UniversalEnvelopingAlgebra K L] M) := by
    intro m
    constructor
    · intro _; exact ⟨m,rfl⟩
    · intro _; exact Subsingleton.elim _ _
  have h := classOf_add_of_exact (LinearMap.id : M →ₗ[UniversalEnvelopingAlgebra K L] M)
    LinearMap.id Function.injective_id Function.surjective_id he
  exact (add_left_cancel ((add_zero (classOf M)).trans h)).symm

/-- Finite length proves that every object class is recovered from its character.
This proves injectivity on the genuine quotient presentation, not merely on coordinates. -/
theorem fromCharacter_character_object (M : CharacterObject H Δ) :
    fromCharacter H Δ M.character = classOf M := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have aux : ∀ {N : Type u} [AddCommGroup N] [Module (UniversalEnvelopingAlgebra K L) N],
      IsFiniteLength (UniversalEnvelopingAlgebra K L) N →
      ∀ [Module K N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
        [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
        (hN : IsInCategoryO K L H (nPos H Δ) N),
      fromCharacter H Δ (CharacterObject.of hN).character = classOf (CharacterObject.of hN) := by
    intro N _ _ hN
    induction hN with
    | @of_subsingleton N _ _ hs =>
      intro _ _ _ hN
      let : Subsingleton (CharacterObject.of hN).carrier := hs
      have hc : (CharacterObject.of hN).character = 0 :=
        Subtype.ext ((hN.formalCharacter_eq_zero_iff H Δ).mpr inferInstance)
      rw [hc, map_zero, classOf_eq_zero_of_subsingleton]
    | @of_simple_quotient N _ _ Q _ hQ ih =>
      intro _ _ _ hN
      let A := CharacterObject.of (IsInCategoryO.submodule hN Q)
      let B := CharacterObject.of hN
      let C := CharacterObject.of (IsInCategoryO.quotient hN Q)
      obtain ⟨μ,⟨e⟩⟩ := (IsInCategoryO.quotient hN Q).exists_simpleQuotient_equiv H Δ
      have hCchar : C.character = simpleCharacterBasis H Δ μ := by
        apply Subtype.ext
        exact (formalCharacter_eq_of_equiv e).trans (simpleCharacterBasis_val H Δ μ).symm
      have hC : fromCharacter H Δ C.character = classOf C := by
        rw [hCchar, fromCharacter_simple]
        exact (classOf_eq_of_equiv e).symm
      have hA : fromCharacter H Δ A.character = classOf A := ih (IsInCategoryO.submodule hN Q)
      have hchar : B.character = A.character + C.character := by
        apply Subtype.ext
        exact IsInCategoryO.formalCharacter_submodule_add_quotient H Δ hN Q
      have he : Function.Exact Q.subtype Q.mkQ := by
        intro m
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun hm => ⟨⟨m,hm⟩,rfl⟩, fun ⟨q,hq⟩ => hq ▸ q.property⟩
      have hc := classOf_add_of_exact (M := A) (N := B) (P := C)
        Q.subtype Q.mkQ Subtype.val_injective Q.mkQ_surjective he
      change fromCharacter H Δ B.character = classOf B
      rw [hchar, map_add, hA, hC, hc]
  exact aux (M.isInO.isFiniteLength H Δ) M.isInO

theorem fromCharacter_character (v : GrothendieckGroup H Δ) :
    fromCharacter H Δ (character H Δ v) = v := by
  have he : ((fromCharacter H Δ).comp (character H Δ)).comp (grothendieckRelations H Δ).mkQ =
      (grothendieckRelations H Δ).mkQ := by
    apply Finsupp.lhom_ext
    intro M n
    have hn : Finsupp.single M n = n • Finsupp.single M (1 : ℤ) := by simp
    rw [hn, map_smul, map_smul]
    apply congrArg (fun x => n • x)
    change fromCharacter H Δ (character H Δ (classOf M)) = classOf M
    rw [character_classOf, fromCharacter_character_object]
  obtain ⟨f,rfl⟩ := (grothendieckRelations H Δ).mkQ_surjective v
  exact LinearMap.congr_fun he f

/-- The character map identifies the Grothendieck group of O with X₀. -/
def characterEquiv : GrothendieckGroup H Δ ≃ₗ[ℤ] characterLattice H Δ :=
  LinearEquiv.ofLinearMap (character H Δ) (fromCharacter H Δ)
    (LinearMap.ext (character_fromCharacter H Δ))
    (LinearMap.ext (fromCharacter_character H Δ))

@[simp] theorem characterEquiv_classOf (M : CharacterObject H Δ) :
    characterEquiv H Δ (classOf M) = M.character := character_classOf H Δ M

/-- Classes of irreducible highest-weight modules form a basis of the actual K₀ quotient. -/
def simpleBasis : Basis (H →ₗ[K] K) ℤ (GrothendieckGroup H Δ) :=
  (simpleCharacterBasis H Δ).map (characterEquiv H Δ).symm

/-- Verma classes give its second integer basis. -/
def vermaBasis : Basis (H →ₗ[K] K) ℤ (GrothendieckGroup H Δ) :=
  (vermaCharacterBasis H Δ).map (characterEquiv H Δ).symm

@[simp] theorem simpleBasis_apply (μ : H →ₗ[K] K) :
    simpleBasis H Δ μ = classOf (CharacterObject.simple μ) := by
  apply (characterEquiv H Δ).injective
  simp [simpleBasis]

@[simp] theorem vermaBasis_apply (μ : H →ₗ[K] K) :
    vermaBasis H Δ μ = classOf (CharacterObject.verma μ) := by
  apply (characterEquiv H Δ).injective
  simp [vermaBasis]

/-- Homomorphisms out of K₀ are determined by their values on object classes. -/
theorem linearMap_ext {A : Type*} [AddCommGroup A]
    (f g : GrothendieckGroup H Δ →ₗ[ℤ] A)
    (h : ∀ M, f (classOf M) = g (classOf M)) : f = g := by
  have he : f.comp (grothendieckRelations H Δ).mkQ =
      g.comp (grothendieckRelations H Δ).mkQ := by
    apply Finsupp.lhom_ext
    intro M n
    have hn : Finsupp.single M n = n • Finsupp.single M (1 : ℤ) := by simp
    rw [hn, map_smul, map_smul]
    exact congrArg (fun x => n • x) (h M)
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (grothendieckRelations H Δ).mkQ_surjective v
  exact LinearMap.congr_fun he x

/-- The defining universal property: every isomorphism-invariant exact additive
invariant of O objects factors uniquely through the actual K₀ quotient. -/
theorem existsUnique_lift {A : Type*} [AddCommGroup A]
    (φ : CharacterObject H Δ → A)
    (hiso : ∀ (M N : CharacterObject H Δ)
      (_e : M ≃ₗ[UniversalEnvelopingAlgebra K L] N), φ M = φ N)
    (hexact : ∀ (M N P : CharacterObject H Δ)
      (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
      (g : N →ₗ[UniversalEnvelopingAlgebra K L] P),
      Function.Injective f → Function.Surjective g → Function.Exact f g →
      φ N = φ M + φ P) :
    ∃! F : GrothendieckGroup H Δ →ₗ[ℤ] A, ∀ M, F (classOf M) = φ M := by
  let F₀ := Finsupp.linearCombination ℤ φ
  have hker : grothendieckRelations H Δ ≤ F₀.ker := by
    apply Submodule.span_le.mpr
    intro r hr
    change F₀ r = 0
    cases hr with
    | iso M N e => simp [F₀, hiso M N e]
    | exact M N P f g hf hg he =>
      simp only [F₀, map_sub, Finsupp.linearCombination_single, one_smul]
      rw [hexact M N P f g hf hg he]
      abel
  let F := (grothendieckRelations H Δ).liftQ F₀ hker
  have hF : ∀ M, F (classOf M) = φ M := by
    intro M
    change F₀ (Finsupp.single M 1) = φ M
    simp [F₀]
  refine ⟨F,hF,?_⟩
  intro G hG
  exact linearMap_ext H Δ G F (fun M => (hG M).trans (hF M).symm)

end GrothendieckGroup
end BGG




