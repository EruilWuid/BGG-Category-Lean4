import BGG.Enveloping.ContravariantForm
import BGG.Weight.RestrictedDualFunctor
import BGG.Verma.SubmoduleMultiplicity
import BGG.CategoryO.HighestWeightDualityHom

noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

namespace IsContravariant
variable {τ : LieAntiInvolution K L} {B : LinearMap.BilinForm K M}

/-- A contravariant form on a weight module defines an actual map to its restricted dual. -/
def toWeightDual (hB : IsContravariant τ B)
    (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (hM : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          WeightSemisimple K H M) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := τ.dualLieRingModule (M:=M)
    letI := τ.dualLieModule (M:=M)
    letI := τ.weightDualEnvelopingModule (M:=M) H hL
    M →ₗ[UniversalEnvelopingAlgebra K L] τ.weightDualSubmodule (M:=M) H hL := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  let f : M →ₗ⁅K,L⁆ Module.Dual K M := {
    B with
    map_lie' := by
      intro x v
      ext w
      rw [τ.dual_lie_apply]
      change B (UniversalEnvelopingAlgebra.ι K x • v) w =
        B v (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap x) • w)
      simpa only [τ.envelopingHom_ι, MulOpposite.unop_op] using
        hB (UniversalEnvelopingAlgebra.ι K x) v w }
  let g : M →ₗ⁅K,L⁆ τ.weightDualSubmodule (M:=M) H hL :=
    LieModuleHom.codRestrict _ f (by
      intro v
      have hall : (⊤ : Submodule K M) ≤ (ordinaryWeightPart (V:=Module.Dual K M) H).comap f.toLinearMap := by
        rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hM]
        apply iSup_le
        intro χ x hx
        change x ∈ LieModule.weightSpace M χ at hx
        apply (le_iSup (fun χ : H →ₗ[K] K =>
          (LieModule.weightSpace (Module.Dual K M) χ).toSubmodule) χ)
        change f x ∈ LieModule.weightSpace (Module.Dual K M) χ
        rw [LieModule.mem_weightSpace] at hx ⊢
        intro h
        change ⁅(h:L),f x⁆ = χ h • f x
        rw [← f.map_lie]
        change f ⁅h,x⁆ = _
        rw [hx h, map_smul]
      exact hall (by trivial))
  let W := τ.weightDualSubmodule (M:=M) H hL
  letI := τ.weightDualEnvelopingModule (M:=M) H hL
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  exact {
    g.toLinearMap.toAddHom with
    map_smul' := by
      intro a m
      apply enveloping_induction (C:=fun a => ∀ m, g (a • m) = a • g m) ?_ ?_ ?_ ?_ a m
      · intro r m; simp only [algebraMap_smul, map_smul]
      · intro x m
        change g (⁅x,m⁆) = (envelopingModule _).smul _ _
        rw [envelopingModule_ι_smul]
        exact g.map_lie x m
      · intro a b ha hb m; simp only [mul_smul, ha, hb]
      · intro a b ha hb m; simp only [add_smul, map_add, ha, hb] }

@[simp] theorem toWeightDual_apply (hB : IsContravariant τ B)
    (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (hM : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          WeightSemisimple K H M) (v w : M) :
    (hB.toWeightDual H hL hM v).val w = B v w := rfl

/-- Nondegeneracy makes the map into the restricted dual injective. -/
theorem toWeightDual_injective (hB : IsContravariant τ B)
    (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (hM : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
          WeightSemisimple K H M) (hnd : B.Nondegenerate) :
    Function.Injective (hB.toWeightDual H hL hM) := by
  intro v w he
  apply (LinearMap.ker_eq_bot.mp hnd.ker_eq_bot)
  exact congrArg Subtype.val he

end IsContravariant
end BGG
