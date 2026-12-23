import BGG.Verma.BottNegativeCohomology
import BGG.Verma.HighestWeightForm
import BGG.Lie.CEFreeCohomologyTransport
import BGG.Lie.ChevalleyNilradicalEquiv

/-! Transport Bott's cohomology computation to the positive nilradical with its original coefficients. -/

noncomputable section

namespace BGG.Verma.BottPositiveCohomology

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MulOpposite
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "S" => SimpleQuotient H Δ lam
local notation "X₋" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ) (ModuleCat.of U S) :
  ModuleCat U₋)
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X₋
local notation "θ" => Chevalley.nilradicalEquiv H Δ

/-- Restriction through the positive inclusion gives the original simple coefficients for CE. -/
def positiveModule : ModuleCat.{u} U₊ :=
  (ModuleCat.restrictScalars (PBW.envelopingMap (nPos H Δ).incl).toRingHom).obj (ModuleCat.of U S)

local notation "X₊" => positiveModule H Δ lam

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an algebra homomorphism preserves the underlying field vector space. -/
private def restrictedScalarsEquiv {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (a : A →ₐ[K] B) (M : Type u) [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M] :
    (ModuleCat.restrictScalars a.toRingHom).obj (ModuleCat.of B M) ≃ₗ[K] M where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    let m' : M := m
    change @SMul.smul B M _ (a (algebraMap K A r)) m' = @SMul.smul K M _ r m'
    rw [a.commutes]
    exact algebraMap_smul B r m'

/-- On the finite-dimensional simple, the nondegenerate contravariant form identifies the dual. -/
private def pairingEquiv : S ≃ₗ[K] Module.Dual K S := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  let B := simpleContravariantForm H Δ lam
  exact LinearEquiv.ofInjectiveOfFinrankEq B.bilin
    (LinearMap.ker_eq_bot.mp (simpleContravariantForm_nondegenerate H Δ lam).ker_eq_bot)
    (Subspace.dual_finrank_eq (K := K) (V := S)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pairing with the original simple gives an equivalence into the negative dual coefficients. -/
def coefficientEquiv : X₊ ≃ₗ[K] D :=
  (restrictedScalarsEquiv (PBW.envelopingMap (nPos H Δ).incl) S).trans
    ((pairingEquiv H Δ lam hlam).trans
      ((LinearEquiv.arrowCongr (restrictedScalarsEquiv (PBW.envelopingMap (nNeg H Δ).incl) S).symm
        (LinearEquiv.refl K K)).trans (EnvelopingTensorCohomology.coefficientEquivDual X₋).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The pairing intertwines a positive generator with the signed transpose negative generator. -/
theorem coefficientEquiv_iota (x : nPos H Δ) (m : X₊) :
    coefficientEquiv H Δ lam hlam (UniversalEnvelopingAlgebra.ι K x • m) =
      UniversalEnvelopingAlgebra.ι K (θ x) • coefficientEquiv H Δ lam hlam m := by
  apply (EnvelopingTensorCohomology.coefficientEquivDual X₋).injective
  apply LinearMap.ext
  intro v
  rw [EnvelopingTensorCohomology.coefficientEquivDual_iota]
  let B := simpleContravariantForm H Δ lam
  let m' : S := m
  let v' : S := v
  change B.bilin (PBW.envelopingMap (nPos H Δ).incl (UniversalEnvelopingAlgebra.ι K x) • m') v' =
    -B.bilin m' (PBW.envelopingMap (nNeg H Δ).incl (UniversalEnvelopingAlgebra.ι K (θ x)) • v')
  rw [PBW.envelopingMap_iota, PBW.envelopingMap_iota, B.contravariant,
    LieAntiInvolution.envelopingHom_ι, unop_op]
  simp only [LieSubalgebra.coe_incl, Chevalley.nilradicalEquiv_apply, map_neg, neg_smul, neg_neg]

include hlam in
/-- Generator intertwining extends to the entire positive enveloping algebra. -/
theorem coefficientEquiv_smul (a : U₊) (m : X₊) :
    coefficientEquiv H Δ lam hlam (a • m) =
      PBW.envelopingMap (θ).toLieHom a • coefficientEquiv H Δ lam hlam m := by
  induction a using BGG.enveloping_induction generalizing m with
  | hscalar r => simp only [AlgHom.commutes, algebraMap_smul, map_smul]
  | hlie x => rw [PBW.envelopingMap_iota]; exact coefficientEquiv_iota H Δ lam hlam x m
  | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
  | hmul a b ha hb => simp only [mul_smul, map_mul, ha, hb]

include hlam in
/-- The inverse coefficient comparison intertwines the restricted positive action. -/
theorem coefficientEquiv_symm_smul (a : U₊) (p : D) :
    (coefficientEquiv H Δ lam hlam).symm (PBW.envelopingMap (θ).toLieHom a • p) =
      a • (coefficientEquiv H Δ lam hlam).symm p := by
  let e := coefficientEquiv H Δ lam hlam
  apply e.injective
  rw [e.apply_symm_apply, coefficientEquiv_smul, e.apply_symm_apply]

/-- The ordinary Cartan operator on the positive simple coefficient module. -/
def coefficientCartan (h : H) : Module.End K X₊ :=
  let e := restrictedScalarsEquiv (PBW.envelopingMap (nPos H Δ).incl) S
  e.symm.toLinearMap.comp ((restrictEnveloping (k := K) (g := L) (M := S) (h : L)).comp e.toLinearMap)

include hlam in
/-- Moving a Cartan element through the pairing acts on the negative coefficient input. -/
theorem coefficientCartan_eval (h : H) (v : X₊) (x : X₋) :
    EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X₋
        (coefficientEquiv H Δ lam hlam (coefficientCartan H Δ lam h v)) x =
      EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X₋
        (coefficientEquiv H Δ lam hlam v)
        (show X₋ from UniversalEnvelopingAlgebra.ι K (h : L) • (show S from x)) := by
  let B := simpleContravariantForm H Δ lam
  let y : S := v
  let z : S := x
  change B.bilin (UniversalEnvelopingAlgebra.ι K (h : L) • y) z =
    B.bilin y (UniversalEnvelopingAlgebra.ι K (h : L) • z)
  rw [B.contravariant, LieAntiInvolution.envelopingHom_ι, unop_op, Chevalley.rootAntiInvolution_cartan]

/-- The ordinary Chevalley–Eilenberg cohomology with positive simple coefficients. -/
abbrev PositiveCohomology (n : ℕ) := CEFreeCohomology.Cohomology (K := K) (L := nPos H Δ) (M := X₊) n

set_option backward.isDefEq.respectTransparency false in
/-- The signed transpose and the paired coefficients identify the two actual ordinary cohomologies. -/
def cohomologyEquiv (n : ℕ) : EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) X₋ n ≃ₗ[K]
    PositiveCohomology H Δ lam n := by
  let e := coefficientEquiv H Δ lam hlam
  apply CEFreeCohomologyTransport.cohomologyEquiv (θ) e.symm
  · exact coefficientEquiv_symm_smul H Δ lam hlam
  · intro a v
    have hcomp : (PBW.envelopingMap (θ).toLieHom).comp (PBW.envelopingMap (θ).symm.toLieHom) =
        AlgHom.id K U₋ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change PBW.envelopingMap (θ).toLieHom (PBW.envelopingMap (θ).symm.toLieHom
        (UniversalEnvelopingAlgebra.ι K x)) = UniversalEnvelopingAlgebra.ι K x
      rw [PBW.envelopingMap_iota, PBW.envelopingMap_iota]
      exact congrArg (UniversalEnvelopingAlgebra.ι K) ((θ).apply_symm_apply x)
    change coefficientEquiv H Δ lam hlam (PBW.envelopingMap (θ).symm.toLieHom a • v) = a • e v
    rw [coefficientEquiv_smul]
    exact congrArg (fun b : U₋ => b • e v) (DFunLike.congr_fun hcomp a)

/-- On closed representatives the cohomology equivalence is ordinary Lie and coefficient pullback. -/
theorem cohomologyEquiv_mkQ (n : ℕ) (f : (⋀[K]^n (nNeg H Δ)) →ₗ[K] D)
    (hf : f ∈ CEFreeCohomology.cocycles (K := K) (L := nNeg H Δ) (M := D) n)
    (hg : CEFreeCohomologyTransport.cochainMap (θ).toLieHom (coefficientEquiv H Δ lam hlam).symm.toLinearMap n f ∈
      CEFreeCohomology.cocycles (K := K) (L := nPos H Δ) (M := X₊) n) :
    cohomologyEquiv H Δ lam hlam n ((CEFreeCohomology.boundaries n).mkQ ⟨f,hf⟩) =
      (CEFreeCohomology.boundaries n).mkQ
        ⟨CEFreeCohomologyTransport.cochainMap (θ).toLieHom
          (coefficientEquiv H Δ lam hlam).symm.toLinearMap n f, hg⟩ := rfl

/-- Weyl-layer coordinates on positive-nilradical cohomology in every degree. -/
def coordinates (n : ℕ) : PositiveCohomology H Δ lam n ≃ₗ[K]
    (WeakBGGCanonicalBiproduct.Layer H Δ n → K) :=
  (cohomologyEquiv H Δ lam hlam n).symm.trans (BottNegativeCohomology.coordinates H Δ lam hlam n)

include hlam in
/-- The ordinary positive-nilradical cohomology has the Weyl-layer dimension. -/
theorem finrank_eq_card_layer (n : ℕ) : finrank K (PositiveCohomology H Δ lam n) =
    Nat.card (WeakBGGCanonicalBiproduct.Layer H Δ n) :=
  ((cohomologyEquiv H Δ lam hlam n).finrank_eq).symm.trans
    (BottNegativeCohomology.finrank_eq_card_layer H Δ lam hlam n)

end BGG.Verma.BottPositiveCohomology
