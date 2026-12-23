import BGG.Lie.CartanRelativePBW

/-! The free weight projectives have their actual root PBW coefficient coordinates. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective RelativeBorelFreeCE
open scoped ModuleCat.Algebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uʰ" => UniversalEnvelopingAlgebra K H
local notation "T" => U₋ ⊗[K] U₊
local notation "F" => RelativeBorelFreeCE.term H Δ μ 0
local notation "B" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "j₋" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "j₊" => PBW.envelopingMap (LieSubalgebra.incl (nPos H Δ))
local notation "p₊" => PBW.envelopingMap (BorelFlag.positiveInclusion H Δ)
local notation "s" => Chevalley.signedEnvelopingEquiv H Δ
local notation "γ" => RelativeBorelFreeCE.generator H Δ μ 0 (zeroIndex H Δ)
local notation "P" => weightProjective H Δ μ
local notation "g" => weightGenerator H Δ μ
local notation "ε" => CharacterQuotient.character (cartanCharacter H Δ μ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The entire positive enveloping action in the degree-zero Borel chart is signed left multiplication. -/
theorem scalarEquiv_positive_enveloping (a : U₊) (z : moduleTerm H Δ μ 0) :
    scalarEquiv H Δ μ 0 ((p₊) a • z) = (s) a • scalarEquiv H Δ μ 0 z := by
  induction a using enveloping_induction generalizing z with
  | hscalar r => rw [AlgHom.commutes,AlgEquiv.commutes,algebraMap_smul,algebraMap_smul,map_smul]
  | hlie x =>
    rw [PBW.envelopingMap_iota,scalarEquiv_positive H Δ μ 0 x]
    have he : (s) (UniversalEnvelopingAlgebra.ι K x) =
        UniversalEnvelopingAlgebra.ι K ((Chevalley.nilradicalEquiv H Δ) x) :=
      PBW.envelopingMap_iota (Chevalley.nilradicalEquiv H Δ).toLieHom x
    rw [he]
  | hmul a b ha hb => rw [map_mul,mul_smul,ha,hb,map_mul,mul_smul]
  | hadd a b ha hb => rw [map_add,add_smul,map_add,ha,hb,map_add,add_smul]

/-- The Borel free weight module is linearly the positive enveloping algebra. -/
def positiveLineCoordinates : (F).obj ≃ₗ[K] U₊ :=
  (scalarEquiv H Δ μ 0).trans
    ((TensorProduct.congr (s).symm.toLinearEquiv (exteriorPower.zeroEquiv K (nNeg H Δ))).trans
      (TensorProduct.rid K U₊))

theorem exteriorZeroBasis_empty :
    ((negativeRootBasis H Δ).exteriorPower 0) (zeroIndex H Δ) = emptyWedge K (nNeg H Δ) := by
  rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family,emptyWedge]
  congr 1
  funext i
  exact i.elim0

/-- The actual free Borel generator maps to the unit coefficient. -/
theorem positiveLineCoordinates_generator :
    positiveLineCoordinates H Δ μ (γ) = 1 := by
  unfold positiveLineCoordinates
  simp only [LinearEquiv.trans_apply]
  change (TensorProduct.rid K U₊) ((TensorProduct.congr (s).symm.toLinearEquiv
    (exteriorPower.zeroEquiv K (nNeg H Δ))) ((scalarEquiv H Δ μ 0)
      ((scalarEquiv H Δ μ 0).symm ((1:U₋) ⊗ₜ[K] ((negativeRootBasis H Δ).exteriorPower 0) (zeroIndex H Δ))))) = _
  rw [LinearEquiv.apply_symm_apply,exteriorZeroBasis_empty,TensorProduct.congr_tmul,zeroEquiv_emptyWedge,
    AlgEquiv.toLinearEquiv_apply,map_one,TensorProduct.rid_tmul,one_smul]

/-- The Borel chart sends a positive enveloping action on its generator to its own coefficient. -/
theorem positiveLineCoordinates_on_generator (a : U₊) :
    positiveLineCoordinates H Δ μ ((p₊) a • (γ)) = a := by
  unfold positiveLineCoordinates
  simp only [LinearEquiv.trans_apply]
  change (TensorProduct.rid K U₊) ((TensorProduct.congr (s).symm.toLinearEquiv
    (exteriorPower.zeroEquiv K (nNeg H Δ))) (scalarEquiv H Δ μ 0 ((p₊) a • (γ)))) = _
  rw [scalarEquiv_positive_enveloping]
  have hg : scalarEquiv H Δ μ 0 (γ) =
      (1:U₋) ⊗ₜ[K] ((negativeRootBasis H Δ).exteriorPower 0) (zeroIndex H Δ) :=
    (scalarEquiv H Δ μ 0).apply_symm_apply _
  rw [hg,TensorProduct.smul_tmul',smul_eq_mul,mul_one,TensorProduct.congr_tmul,
    AlgEquiv.toLinearEquiv_apply,AlgEquiv.symm_apply_apply,TensorProduct.rid_tmul]
  rw [exteriorZeroBasis_empty,zeroEquiv_emptyWedge,one_smul]

/-- The actual ambient free weight module is linearly the two complementary enveloping factors. -/
def weightCoordinates : (P).obj ≃ₗ[K] T :=
  (RelativeBorelInduction.coordinates H Δ (F).obj).trans
    (TensorProduct.congr (LinearEquiv.refl K U₋) (positiveLineCoordinates H Δ μ))

theorem weightCoordinates_tensor (a : U₋) (z : (F).obj) :
    weightCoordinates H Δ μ (Induction.tensor (B) ((j₋) a) z) =
      a ⊗ₜ[K] positiveLineCoordinates H Δ μ z := by
  let e := RelativeBorelInduction.coordinates H Δ (F).obj
  let d := TensorProduct.congr (LinearEquiv.refl K U₋) (positiveLineCoordinates H Δ μ)
  let x := a ⊗ₜ[K] z
  have he : e (Induction.tensor (B) ((j₋) a) z) = x := by
    have h := e.apply_symm_apply x
    exact (congrArg e (RelativeBorelInduction.coordinates_symm_tensor H Δ (F).obj a z).symm).trans h
  change d (e (Induction.tensor (B) ((j₋) a) z)) = _
  exact (congrArg d he).trans (TensorProduct.congr_tmul _ _ a z)

/-- The root factors act on the actual ambient generator by their own PBW coefficient. -/
theorem weightCoordinates_root_generator (c : T) :
    weightCoordinates H Δ μ (rootMultiplication H Δ c • (g)) = c := by
  have hEnv : (B).comp (p₊) = (j₊) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (B) ((p₊) (UniversalEnvelopingAlgebra.ι K x)) = (j₊) (UniversalEnvelopingAlgebra.ι K x)
    rw [PBW.envelopingMap_iota,PBW.envelopingMap_iota,PBW.envelopingMap_iota]
    rfl
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_smul,map_zero]
  | tmul a b =>
    change weightCoordinates H Δ μ (rootMultiplication H Δ (a ⊗ₜ[K] b) • Induction.tensor (B) 1 (γ)) = _
    rw [rootMultiplication,PBW.blockMultiplication_tmul,Induction.smul_tensor,mul_one]
    have he := AlgHom.congr_fun hEnv b
    change (B) ((p₊) b) = (j₊) b at he
    rw [← he,Induction.tensor_balance,weightCoordinates_tensor,positiveLineCoordinates_on_generator]
  | add x y hx hy => rw [map_add,add_smul,map_add,hx,hy]

/-- The Cartan enveloping factor acts on the actual weight generator by its character. -/
theorem cartan_action_generator (b : Uʰ) :
    PBW.envelopingMap H.incl b • (g) = (ε) b • (g) := by
  induction b using enveloping_induction with
  | hscalar a => rw [AlgHom.commutes,algebraMap_smul,AlgHom.commutes]; rfl
  | hlie x =>
    rw [PBW.envelopingMap_iota,CharacterQuotient.character_iota]
    exact (LieModule.mem_weightSpace μ (g)).mp (weightGenerator_mem H Δ μ) x
  | hmul a b ha hb =>
    rw [map_mul,mul_smul,hb,smul_comm (PBW.envelopingMap H.incl a),ha,map_mul,smul_smul,mul_comm]
  | hadd a b ha hb => rw [map_add,add_smul,ha,hb,map_add,add_smul]

/-- Applying any ambient enveloping element to the homogeneous generator has the
Cartan-evaluated PBW coefficient in the actual projective module. -/
theorem weightCoordinates_enveloping_generator (a : U) :
    weightCoordinates H Δ μ (a • (g)) = cartanPBWProjection H Δ μ a := by
  obtain ⟨z,rfl⟩ := (cartanLastPBW H Δ).surjective a
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_smul,map_zero,map_zero]
  | tmul c b =>
    rw [cartanPBWProjection_tmul,cartanLastPBW_tmul,mul_smul,cartan_action_generator,
      smul_comm (rootMultiplication H Δ c),map_smul,weightCoordinates_root_generator]
  | add x y hx hy => rw [map_add,add_smul,map_add,hx,hy,map_add]

end BGG.Lie.CartanQuotient

