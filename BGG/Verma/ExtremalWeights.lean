import BGG.Verma.IntegrableWeights
import BGG.Verma.SimpleCharacter
import BGG.Weight.FiniteReflection
import BGG.Weight.ContragredientCharacter
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Verma.FiniteTensorMultiplicity
import BGG.Weight.Contragredient

/-! Actual extremal weights and their multiplicity one, before the antidominant projective argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance] simpleLieRingModule simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- All actual Weyl translates of a finite simple highest weight have multiplicity one. -/
theorem simple_character_extremal (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν)
    (w : (rootSystem H).weylGroup) :
    BGG.weightCharacter (M := SimpleQuotient H Δ ν) (w • ν) = 1 := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  rw [WeightReflection.weightCharacter_weyl H w ν]
  exact simple_character_highest H Δ ν

/-- The ordinary contragredient has multiplicity one at the negatives of the actual extremal weights. -/
theorem simple_dual_character_extremal (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν)
    (w : (rootSystem H).weylGroup) :
    BGG.weightCharacter (M := Module.Dual K (SimpleQuotient H Δ ν)) (-(w • ν)) = 1 := by
  letI := simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  rw [FiniteRepresentation.weightCharacter_dual H, neg_neg]
  exact simple_character_extremal H Δ ν hν w

/-- After the rho shift, equal actual central characters are precisely ordinary extremal Weyl translates. -/
theorem centralCharacter_sub_rho_eq_iff (η ν : H →ₗ[K] K) :
    Center.centralCharacter H Δ (η - Center.rho H Δ) =
      Center.centralCharacter H Δ (ν - Center.rho H Δ) ↔
      ∃ w : (rootSystem H).weylGroup, w • ν = η := by
  rw [Center.centralCharacter_eq_iff_weylDotOrbit]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    change w.val.weightEquiv ν = η
    simpa only [Center.dotAction, sub_add_cancel, sub_left_inj] using hw
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    change w.val.weightEquiv ν = η at hw
    simpa only [Center.dotAction, sub_add_cancel, hw]

/-- The same extremal multiplicity for the actual restricted Borel action used by tensor Verma flags. -/
theorem simple_dual_borel_character_extremal (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν)
    (w : (rootSystem H).weylGroup) :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := Contragredient.tower (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := Contragredient.comm (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := TensorIdentity.restrictedModule (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    letI := TensorIdentity.restrictedComm (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    BorelFlag.cartanCharacter H Δ (Module.Dual K (SimpleQuotient H Δ ν)) (-(w • ν)) = 1 := by
  let E := Module.Dual K (SimpleQuotient H Δ ν)
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
  letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
  have he :
      (letI := lieRingModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
       LieRingModule.compLieHom E (BorelFlag.cartanInclusion H Δ)) =
      (inferInstance : LieRingModule H E) := by
    apply lieRingModule_eq_of_bracket
    intro h φ
    apply LinearMap.ext
    intro v
    change (PBW.envelopingMap (bPos H Δ).incl
      (UniversalEnvelopingAlgebra.ι K (BorelFlag.cartanInclusion H Δ h)) • φ) v =
      -φ (UniversalEnvelopingAlgebra.ι K (h:L) • v)
    rw [PBW.envelopingMap_iota]
    exact Contragredient.iota_apply (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν) (h:L) φ v
  let W : Submodule K E :=
    letI := lieRingModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
    letI := lieModuleOfEnveloping (k:=K) (g:=bPos H Δ) (M:=E)
    letI := LieRingModule.compLieHom E (BorelFlag.cartanInclusion H Δ)
    letI := LieModule.compLieHom E (BorelFlag.cartanInclusion H Δ)
    (LieModule.weightSpace E (-(w • ν))).toSubmodule
  have hW : W = (LieModule.weightSpace E (-(w • ν))).toSubmodule := by
    ext φ
    simp only [W, LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
    apply forall_congr'
    intro h
    have hh := congrArg (fun a : LieRingModule H E => @Bracket.bracket H E a.toBracket h φ) he
    rw [hh]
  change finrank K W = 1
  rw [hW]
  exact simple_dual_character_extremal H Δ ν hν w

end BGG.Verma
