import BGG.Examples.Sl3.RankTwoProducts
import BGG.Verma.UniversalWeightPairing

/-! The actual negative weight space in §4.12(b), and the universal Gram matrix of §5.8. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "Δ" => standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "G" => generatorBasis cartan Δ
local notation "a₀" => simpleIndex 0
local notation "a₁" => simpleIndex 1
local notation "Wt" => cartan →ₗ[ℂ] ℂ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local notation "UN" => UniversalEnvelopingAlgebra ℂ (nNeg cartan Δ)
local notation "j₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg cartan Δ))
local notation "ν" => negativeSimpleWeight 1 1
local notation "κ" => -Center.rho cartan Δ
local notation "F" => Verma.pbwEquiv cartan Δ (κ)
local notation "A" => Verma.negativePiece cartan Δ (ν)
local notation "V" => Verma.Space cartan Δ (κ)

theorem negative_gamma : (ν) = -(rootWeight 0 2) := by
  simp only [negativeSimpleWeight,Nat.cast_one,one_smul,highestRoot_eq]
  simp [simpleRoot]

def gammaCoordinateEquiv :
    LieModule.weightSpace (V) ((κ)+(ν)) ≃ₗ[ℂ] A where
  toFun x := ⟨F x.val,(Verma.mem_weight_iff_piece cartan Δ (ν) _).mp
    (by rw [LinearEquiv.symm_apply_apply]; exact x.property)⟩
  invFun y := ⟨(F).symm y.val,(Verma.mem_weight_iff_piece cartan Δ (ν) _).mpr y.property⟩
  left_inv x := Subtype.ext ((F).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((F).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (F) _ _)
  map_smul' a x := Subtype.ext (map_smul (F) _ _)

def negativeGammaBasis : Module.Basis (Fin 2) ℂ (A) :=
  (actualWeightBasis (κ)).map gammaCoordinateEquiv

theorem negativeGammaBasis_apply (i : Fin 2) :
    (negativeGammaBasis i).val = rankTwoNegative i := by
  rw [negativeGammaBasis,Module.Basis.map_apply]
  change (F) (actualWeightBasis (κ) i).val = _
  rw [actualWeightBasis_apply]
  exact congrArg (F) (Verma.rankTwoFamily_transport cartan Δ 0 (κ) (a₀) (a₁) i).symm |>.trans
    ((F).apply_symm_apply (rankTwoNegative i))

theorem negativeFirst_image : j₋ (rankTwoNegative 0) = lowering 0 * lowering 1 := by
  change j₋ (Verma.pbwEquiv cartan Δ 0 (Verma.rankTwoFirst cartan Δ 0 (a₀) (a₁))) = _
  rw [Verma.pbwEquiv_rankTwoFirst,map_mul,PBW.envelopingMap_iota,PBW.envelopingMap_iota]
  rfl

theorem negativeSecond_image : j₋ (rankTwoNegative 1) = lowerGamma := by
  change j₋ (Verma.pbwEquiv cartan Δ 0 (Verma.rankTwoSecond cartan Δ 0 (a₀) (a₁))) = _
  rw [Verma.pbwEquiv_rankTwoSecond,map_sub,map_mul,map_mul,PBW.envelopingMap_iota,PBW.envelopingMap_iota]
  rfl

theorem gamma_gram (i j : Fin 2) :
    Verma.piecePairing cartan Δ (ν) (negativeGammaBasis i) (negativeGammaBasis j) =
      rankTwoUniversalGram i j := by
  change Shapovalov.universalPairing cartan Δ (j₋ (negativeGammaBasis i).val)
    (j₋ (negativeGammaBasis j).val) = _
  rw [negativeGammaBasis_apply,negativeGammaBasis_apply]
  rfl

end BGG.Examples.Sl3
