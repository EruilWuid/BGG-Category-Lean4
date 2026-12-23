import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import BGG.Weight.ReflectionEquiv
import BGG.Lie.FullRootBasis
import BGG.Lie.FiniteRepresentationCartan
import BGG.Weight.Character
import Mathlib.Algebra.Lie.Weights.Chain

/-! Exponential operators identify the ordinary weight spaces of root reflections. -/
noncomputable section
namespace BGG.WeightReflection
open LieModule LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

section Operators
variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [Module ℚ M]

lemma expEquiv_apply (T : Module.End K M) (hT : IsNilpotent T) (v : M) :
    expEquiv T hT v = IsNilpotent.exp T v := rfl

lemma expEquiv_symm_apply (T : Module.End K M) (hT : IsNilpotent T) (v : M) :
    (expEquiv T hT).symm v = IsNilpotent.exp (-T) v := rfl

def reflectionEquiv (E F : Module.End K M) (hE : IsNilpotent E) (hF : IsNilpotent F) :
    M ≃ₗ[K] M := (expEquiv E hE).trans ((expEquiv (-F) hF.neg).trans (expEquiv E hE))

lemma reflectionEquiv_conjugate (E F H T : Module.End K M) (c : K)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHE : ⁅H,E⁆ = (2 : K) • E) (hHF : ⁅H,F⁆ = -(2 : K) • F)
    (hEF : ⁅E,F⁆ = H) (hTE : ⁅T,E⁆ = c • E) (hTF : ⁅T,F⁆ = -c • F) (v : M) :
    reflectionEquiv E F hE hF (T ((reflectionEquiv E F hE hF).symm v)) = (T-c•H) v := by
  have hc := congrArg (fun A : Module.End K M => A v)
    (reflection_conjugate E F H T c hE hF hHE hHF hEF hTE hTF)
  simpa only [expConjugate_apply, Module.End.mul_apply, reflectionEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, expEquiv_apply,
    expEquiv_symm_apply, neg_neg] using hc
end Operators

section Finite
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module.Finite K M]

lemma rootVector_nilpotent (α : H.root) : IsNilpotent (toEnd K L M (fullRootVector H α)) :=
  isNilpotent_toEnd_of_mem_rootSpace M H (H.isNonZero_coe_root α) (fullRootVector_mem H α)

lemma rootOpposite_nilpotent (α : H.root) : IsNilpotent (toEnd K L M (fullRootOpposite H α)) :=
  isNilpotent_toEnd_of_mem_rootSpace M H (neg_ne_zero.mpr (H.isNonZero_coe_root α))
    (fullRootOpposite_mem H α)



/-- The actual finite-dimensional root reflection automorphism. -/
def rootReflectionEquiv (α : H.root) : M ≃ₗ[K] M := by
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  exact reflectionEquiv (toEnd K L M (fullRootVector H α)) (toEnd K L M (fullRootOpposite H α))
    (rootVector_nilpotent H α) (rootOpposite_nilpotent H α)

lemma rootReflection_conjugate (α : H.root) (h : H) (v : M) :
    rootReflectionEquiv (M:=M) H α
      ((toEnd K H M h) ((rootReflectionEquiv (M:=M) H α).symm v)) =
      (toEnd K H M ((rootSystem H).coreflection α h)) v := by
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  let t := (fullRootTriple H α).property.1
  have hc := t.h_eq_coroot (H.isNonZero_coe_root α)
    (fullRootVector_mem H α) (fullRootOpposite_mem H α)
  have he : ⁅(h:L),fullRootVector H α⁆ = α.val h • fullRootVector H α :=
    lie_eq_smul_of_mem_rootSpace (fullRootVector_mem H α) h
  have hf : ⁅(h:L),fullRootOpposite H α⁆ = -α.val h • fullRootOpposite H α :=
    lie_eq_smul_of_mem_rootSpace (fullRootOpposite_mem H α) h
  have hre := congrArg (toEnd K L M) (t.lie_h_e_smul (R:=K))
  have hrf := congrArg (toEnd K L M) (t.lie_lie_smul_f (R:=K))
  have href := congrArg (toEnd K L M) t.lie_e_f
  have hte := congrArg (toEnd K L M) he
  have htf := congrArg (toEnd K L M) hf
  simp only [LieHom.map_lie, map_smul, map_neg, ← neg_smul] at hre hrf hte htf
  simp only [LieHom.map_lie] at href
  have hh := reflectionEquiv_conjugate _ _ _ _ (α.val h)
    (rootVector_nilpotent (M:=M) H α) (rootOpposite_nilpotent (M:=M) H α)
    hre hrf href hte htf v
  change rootReflectionEquiv (M:=M) H α
    ((toEnd K H M h) ((rootReflectionEquiv (M:=M) H α).symm v)) = _ at hh
  rw [hc] at hh
  have hρ (x : H) : toEnd K L M (x : L) = toEnd K H M x := rfl
  simpa only [hρ, RootPairing.coreflection_apply, RootPairing.root', rootSystem_toLinearMap_apply,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    rootSystem_root_apply, rootSystem_coroot_apply, Weight.coe_coe] using hh

lemma coreflection_involutive (α : H.root) : Function.Involutive ((rootSystem H).coreflection α) :=
  Module.involutive_reflection ((rootSystem H).root_coroot_two α)

lemma reflectedWeight_apply (α : H.root) (χ : H →ₗ[K] K) (h : H) :
    ((rootSystem H).reflection α χ) h = χ ((rootSystem H).coreflection α h) := by
  simp only [RootPairing.reflection_apply, RootPairing.coreflection_apply,
    RootPairing.coroot', RootPairing.root', LinearMap.flip_apply,
    rootSystem_toLinearMap_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul]
  simp only [smul_eq_mul, mul_comm]

lemma rootReflection_intertwine (α : H.root) (h : H) (v : M) :
    (toEnd K H M h) (rootReflectionEquiv (M:=M) H α v) =
    rootReflectionEquiv (M:=M) H α ((toEnd K H M ((rootSystem H).coreflection α h)) v) := by
  have hc := rootReflection_conjugate (M:=M) H α ((rootSystem H).coreflection α h)
    (rootReflectionEquiv (M:=M) H α v)
  rw [LinearEquiv.symm_apply_apply, coreflection_involutive H α h] at hc
  exact hc.symm

lemma rootReflection_mem_weightSpace (α : H.root) (χ : H →ₗ[K] K) {v : M}
    (hv : v ∈ weightSpace M χ) :
    rootReflectionEquiv (M:=M) H α v ∈ weightSpace M ((rootSystem H).reflection α χ) := by
  rw [mem_weightSpace]
  intro h
  change (toEnd K H M h) (rootReflectionEquiv (M:=M) H α v) = _
  rw [rootReflection_intertwine, toEnd_apply_apply, (mem_weightSpace χ v).mp hv,
    map_smul, reflectedWeight_apply]

lemma rootReflection_symm_mem_weightSpace (α : H.root) (χ : H →ₗ[K] K) {v : M}
    (hv : v ∈ weightSpace M ((rootSystem H).reflection α χ)) :
    (rootReflectionEquiv (M:=M) H α).symm v ∈ weightSpace M χ := by
  rw [mem_weightSpace]
  intro h
  apply (rootReflectionEquiv (M:=M) H α).injective
  change rootReflectionEquiv (M:=M) H α
    ((toEnd K H M h) ((rootReflectionEquiv (M:=M) H α).symm v)) = _
  rw [rootReflection_conjugate, toEnd_apply_apply, (mem_weightSpace _ v).mp hv, map_smul,
    LinearEquiv.apply_symm_apply, reflectedWeight_apply, coreflection_involutive H α h]

/-- Root reflections identify the actual ordinary weight spaces, preserving multiplicities. -/
def rootWeightSpaceEquiv (α : H.root) (χ : H →ₗ[K] K) :
    weightSpace M χ ≃ₗ[K] weightSpace M ((rootSystem H).reflection α χ) where
  toFun v := ⟨rootReflectionEquiv (M:=M) H α v, rootReflection_mem_weightSpace H α χ v.property⟩
  invFun v := ⟨(rootReflectionEquiv (M:=M) H α).symm v,
    rootReflection_symm_mem_weightSpace H α χ v.property⟩
  left_inv v := Subtype.ext ((rootReflectionEquiv (M:=M) H α).symm_apply_apply v)
  right_inv v := Subtype.ext ((rootReflectionEquiv (M:=M) H α).apply_symm_apply v)
  map_add' v w := Subtype.ext (map_add (rootReflectionEquiv (M:=M) H α) (v : M) (w : M))
  map_smul' c v := Subtype.ext (map_smul (rootReflectionEquiv (M:=M) H α) c (v : M))

/-- Every root reflection preserves every weight multiplicity of a finite representation. -/
theorem weightCharacter_reflection (α : H.root) (χ : H →ₗ[K] K) :
    BGG.weightCharacter (M:=M) ((rootSystem H).reflection α χ) = BGG.weightCharacter (M:=M) χ :=
  (rootWeightSpaceEquiv (M:=M) H α χ).finrank_eq.symm

/-- Weyl invariance of every ordinary weight multiplicity of a finite representation. -/
theorem weightCharacter_weyl (g : (rootSystem H).weylGroup) (χ : H →ₗ[K] K) :
    BGG.weightCharacter (M:=M) (g • χ) = BGG.weightCharacter (M:=M) χ := by
  rcases g with ⟨g,hg⟩
  change BGG.weightCharacter (M:=M) (g • χ) = BGG.weightCharacter (M:=M) χ
  induction hg using Subgroup.closure_induction generalizing χ with
  | mem x hx =>
    obtain ⟨α,rfl⟩ := hx
    simpa only [RootPairing.Equiv.reflection_smul] using
      weightCharacter_reflection (M:=M) H α χ
  | one => simp only [one_smul]
  | mul x y hx hy ihx ihy => rw [mul_smul, ihx, ihy]
  | inv x hx ih =>
    have he := ih (x⁻¹ • χ)
    rw [smul_inv_smul] at he
    exact he.symm

end Finite
end BGG.WeightReflection





