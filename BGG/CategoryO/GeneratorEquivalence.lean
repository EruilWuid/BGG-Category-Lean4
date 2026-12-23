import BGG.CategoryO.CentralEquivalence

/-! Humphreys §3.13 for any projective generator and, in particular, all
positive multiplicities of the distinct projective covers in a central fiber. -/
set_option Elab.async false
noncomputable section
namespace BGG.CategoryO.Generator
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
local notation "C" => CentralCategory H Δ χ
local notation "F" => centralHomFunctor H Δ χ
local notation "copies" => finiteCopies H Δ χ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable (P : CentralCategory H Δ χ)

def finiteTarget : ObjectProperty (ModuleCat.{u} (End P)ᵐᵒᵖ) := fun M =>
  letI : Module K M := Module.compHom M (algebraMap K (End P)ᵐᵒᵖ)
  Module.Finite K M

abbrev RightModules := (finiteTarget H Δ χ P).FullSubcategory

def hom : C ⥤ RightModules H Δ χ P :=
  (finiteTarget H Δ χ P).lift (F P) (centralHomFunctor_obj_finite H Δ χ P)

theorem isEquivalence [Projective P]
    (hp : ∀ X : C, ∃ n : ℕ, ∃ q : copies P n ⟶ X, Function.Surjective q.hom) :
    (hom H Δ χ P).IsEquivalence := by
  let G := hom H Δ χ P
  have hs := isSeparator_of_finiteCopies_surjects H Δ χ P hp
  let full := centralHomFunctor_full_of_finiteCopies H Δ χ P hs hp
  let faithful := centralHomFunctor_faithful_of_separator H Δ χ P hs
  let : G.Full := Functor.Full.of_comp_faithful_iso ((finiteTarget H Δ χ P).liftCompιIso _ _)
  let : G.Faithful := Functor.Faithful.of_comp_iso ((finiteTarget H Δ χ P).liftCompιIso _ _)
  let : G.EssSurj := ⟨fun M => by
    obtain ⟨X, ⟨e⟩⟩ := centralHomFunctor_essSurj_finite H Δ χ P full M.obj M.property
    exact ⟨X, ⟨(finiteTarget H Δ χ P).isoMk e⟩⟩⟩
  exact {}

/-- Morita equivalence for any projective admitting finite presentations by copies. -/
def equivalence [Projective P]
    (hp : ∀ X : C, ∃ n : ℕ, ∃ q : copies P n ⟶ X, Function.Surjective q.hom) :
    C ≌ RightModules H Δ χ P := by
  let := isEquivalence H Δ χ P hp
  exact (hom H Δ χ P).asEquivalence

variable {I : Type v} [Finite I]
  (label : I → H →ₗ[K] K) (mem : ∀ i, Center.centralCharacter H Δ (label i) = χ)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def family (i : I) : C := centralProjective H Δ χ (label i) (mem i)

def sum : C := ⨁ family H Δ χ label mem

instance sum_projective : Projective (sum H Δ χ label mem) := by
  letI : ∀ i, Projective (family H Δ χ label mem i) :=
    fun i => centralProjective_projective H Δ χ (label i) (mem i)
  change Projective (⨁ family H Δ χ label mem)
  constructor
  intro X Y f e he
  refine ⟨biproduct.desc (fun i => Projective.factorThru
    (biproduct.ι (family H Δ χ label mem) i ≫ f) e),?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc, biproduct.ι_desc, Projective.factorThru_comp]

variable (covers : ∀ ν, Center.centralCharacter H Δ ν = χ → ∃ i, label i = ν)
include covers in
theorem finite_copies (X : C) :
    ∃ n : ℕ, ∃ q : copies (sum H Δ χ label mem) n ⟶ X, Function.Surjective q.hom := by
  apply finiteCopies_surjects_of_detects H Δ χ _ _ X
  intro Y hY
  obtain ⟨ν,hν,a,ha⟩ := exists_centralProjective_nonzero_map H Δ χ Y
  obtain ⟨i,rfl⟩ := covers ν hν
  let p := biproduct.π (family H Δ χ label mem) i
  let b : family H Δ χ label mem i ⟶ Y := a
  refine ⟨p ≫ b,?_⟩
  intro hz
  have hb : b = 0 := (cancel_epi p).mp (hz.trans (comp_zero (f:=p)).symm)
  exact ha hb

def of_cover_family (hc : ∀ ν, Center.centralCharacter H Δ ν = χ → ∃ i, label i = ν) :
    C ≌ RightModules H Δ χ (sum H Δ χ label mem) :=
  equivalence H Δ χ _ (finite_copies H Δ χ label mem hc)

end BGG.CategoryO.Generator
