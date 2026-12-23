import BGG.Verma.CharacterQuotient
import BGG.Verma.HighestWeight
import BGG.Enveloping.Triangular
import BGG.Lie.BorelCharacter
import BGG.Lie.RootBasis
import BGG.Enveloping.Domain
import BGG.Enveloping.PBW.Weights

/-! Nonzero Verma modules and their negative-root PBW basis. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

abbrev Space := HighestWeightQuotient H (nPos H Δ) μ
abbrev generator : Space H Δ μ := HighestWeightQuotient.generator H (nPos H Δ) μ
def borelCharacter : bPos H Δ →ₗ⁅K⁆ K := Triangular.borelCharacter (generatorBasis H Δ) μ
abbrev BorelQuotient := CharacterQuotient.Space (bPos H Δ).incl (borelCharacter H Δ μ)

def toBorelQuotient : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] BorelQuotient H Δ μ :=
  HighestWeightQuotient.lift H (nPos H Δ) μ (v := CharacterQuotient.generator _ _) (by
    constructor
    · intro x
      have he := RelationQuotient.relation
        (CharacterQuotient.relations (bPos H Δ).incl (borelCharacter H Δ μ))
        (Triangular.positiveToBorel (generatorBasis H Δ) x)
      change UniversalEnvelopingAlgebra.ι K (x : L) • _ =
        Triangular.borelCharacter (generatorBasis H Δ) μ
          (Triangular.positiveToBorel (generatorBasis H Δ) x) • _ at he
      rw [Triangular.borelCharacter_positive, zero_smul] at he
      exact he
    · intro h
      have he := RelationQuotient.relation
        (CharacterQuotient.relations (bPos H Δ).incl (borelCharacter H Δ μ))
        (Triangular.cartanToBorel (generatorBasis H Δ) h)
      change UniversalEnvelopingAlgebra.ι K (h : L) • _ =
        Triangular.borelCharacter (generatorBasis H Δ) μ
          (Triangular.cartanToBorel (generatorBasis H Δ) h) • _ at he
      rw [Triangular.borelCharacter_cartan] at he
      exact he)
@[simp] theorem toBorelQuotient_generator :
    toBorelQuotient H Δ μ (generator H Δ μ) = CharacterQuotient.generator _ _ :=
  HighestWeightQuotient.lift_generator _ _ _ _

theorem borel_generator_relation (x : bPos H Δ) :
    UniversalEnvelopingAlgebra.ι K (x : L) • generator H Δ μ =
      borelCharacter H Δ μ x • generator H Δ μ := by
  obtain ⟨⟨h,u⟩, rfl⟩ := (Triangular.borelEquiv (generatorBasis H Δ)).surjective x
  rw [borelCharacter, Triangular.borelCharacter_borelEquiv]
  change UniversalEnvelopingAlgebra.ι K ((h : L) + (u : L)) • generator H Δ μ =
    μ h • generator H Δ μ
  rw [map_add, add_smul, HighestWeightQuotient.cartan_generator,
    HighestWeightQuotient.positive_generator, add_zero]
def fromBorelQuotient : BorelQuotient H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ μ :=
  RelationQuotient.universalMapOfScalar
    (CharacterQuotient.relations (bPos H Δ).incl (borelCharacter H Δ μ))
    (v := generator H Δ μ) (borel_generator_relation H Δ μ)
@[simp] theorem fromBorelQuotient_generator :
    fromBorelQuotient H Δ μ (CharacterQuotient.generator _ _) = generator H Δ μ :=
  RelationQuotient.universalMapOfScalar_generator _ _

/-- The separate Cartan/positive relations are exactly induction by the Borel character. -/
def borelQuotientEquiv : Space H Δ μ ≃ₗ[UniversalEnvelopingAlgebra K L] BorelQuotient H Δ μ :=
  LinearEquiv.ofLinearMap (toBorelQuotient H Δ μ) (fromBorelQuotient H Δ μ)
    (by
      apply RelationQuotient.hom_ext
      change toBorelQuotient H Δ μ
        (fromBorelQuotient H Δ μ (CharacterQuotient.generator _ _)) = _
      rw [fromBorelQuotient_generator, toBorelQuotient_generator]
      rfl)
    (by
      apply HighestWeightQuotient.hom_ext
      change fromBorelQuotient H Δ μ (toBorelQuotient H Δ μ (generator H Δ μ)) = _
      rw [toBorelQuotient_generator, fromBorelQuotient_generator]
      rfl)
/-- A Verma module is freely spanned by negative-root PBW monomials as a vector space. -/
def pbwEquiv : Space H Δ μ ≃ₗ[K] UniversalEnvelopingAlgebra K (nNeg H Δ) :=
  (borelQuotientEquiv H Δ μ).restrictScalars K |>.trans
    (CharacterQuotient.pbwEquiv (nNeg H Δ).incl (bPos H Δ).incl (borelCharacter H Δ μ)
      (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ))

@[simp] theorem pbwEquiv_generator : pbwEquiv H Δ μ (generator H Δ μ) = 1 := by
  change CharacterQuotient.pbwEquiv (nNeg H Δ).incl (bPos H Δ).incl (borelCharacter H Δ μ)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)
    (toBorelQuotient H Δ μ (generator H Δ μ)) = 1
  rw [toBorelQuotient_generator, CharacterQuotient.pbwEquiv_generator]

/-- PBW nonvanishing for every highest weight of a split semisimple Lie algebra. -/
theorem generator_ne_zero : generator H Δ μ ≠ 0 := by
  intro hz
  have he := pbwEquiv_generator H Δ μ
  rw [hz, map_zero] at he
  let := enveloping_isDomain (K := K) (L := nNeg H Δ)
  exact zero_ne_one he

instance : Nontrivial (Space H Δ μ) := ⟨⟨generator H Δ μ, 0, generator_ne_zero H Δ μ⟩⟩

def monomialBasis : Basis (PBW.OrderedWord (finrank K (nNeg H Δ))) K (Space H Δ μ) :=
  (PBW.orderedMonomialBasis (negativeRootBasis H Δ)).map (pbwEquiv H Δ μ).symm

@[simp] theorem pbwEquiv_symm_apply (u : UniversalEnvelopingAlgebra K (nNeg H Δ)) :
    (pbwEquiv H Δ μ).symm u = PBW.envelopingMap (nNeg H Δ).incl u • generator H Δ μ := by
  change fromBorelQuotient H Δ μ (CharacterQuotient.toQuotient
    (nNeg H Δ).incl (bPos H Δ).incl (borelCharacter H Δ μ) u) = _
  have hm : CharacterQuotient.toQuotient
      (nNeg H Δ).incl (bPos H Δ).incl (borelCharacter H Δ μ) u =
      PBW.envelopingMap (nNeg H Δ).incl u • CharacterQuotient.generator
        (bPos H Δ).incl (borelCharacter H Δ μ) := by
    simp only [CharacterQuotient.toQuotient_apply, CharacterQuotient.generator,
      RelationQuotient.generator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hm, map_smul, fromBorelQuotient_generator]

@[simp] theorem monomialBasis_apply (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    monomialBasis H Δ μ w = negativeWord H Δ w.val • generator H Δ μ := by
  rw [monomialBasis, Basis.map_apply, PBW.orderedMonomialBasis_apply, pbwEquiv_symm_apply]
  rfl

end BGG.Verma





