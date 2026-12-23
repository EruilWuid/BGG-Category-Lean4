import BGG.CategoryO.CentralBlockClosure
import BGG.CategoryO.StandardFiltrationCharacter

/-! A Verma factor of an actual central-block object has the specified character. -/

noncomputable section

namespace BGG

open Module CategoryO LieAlgebra.IsKilling Lie.RootTriangular

universe u

variable {K L M : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M]

local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Each actual standard factor of a Verma flag in a generalized central block has
the central character of that block. -/
theorem VermaFiltration.label_centralCharacter (F : VermaFiltration (M := M) H Δ)
    (χ : Subalgebra.center K U →ₐ[K] K) (hχ : HasGeneralizedCentralCharacter χ M)
    (j : Fin F.length) : Center.centralCharacter H Δ (F.label j) = χ := by
  let P := F.step (j.val+1)
  let Q := (F.step j.val).comap P.subtype
  let q := (F.factor j).toLinearMap.comp Q.mkQ
  have hp : HasGeneralizedCentralCharacter χ P :=
    HasGeneralizedCentralCharacter.of_injective χ P.subtype P.subtype_injective hχ
  have hq : HasGeneralizedCentralCharacter χ (Verma.Space H Δ (F.label j)) :=
    HasGeneralizedCentralCharacter.of_surjective χ q ((F.factor j).surjective.comp Q.mkQ_surjective) hp
  exact scalar_character_eq_of_generalized χ _ hq (Center.central_smul H Δ (F.label j))

end BGG
