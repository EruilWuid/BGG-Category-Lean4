import BGG.Examples.Sl2.Simplicity
import BGG.Verma.TensorIdentityUniversal
import BGG.Enveloping.Action

/-! The maximal submodule in the integral rank-one example of §1.5. -/
noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Kernel of the projection to the finite simple module, with the full enveloping action. -/
def integralKernel (m : ℕ) : Submodule U (Delta (m : ℂ)) :=
  BGG.lieSubmoduleToEnveloping (k := ℂ) (g := Algebra) (projectionHom m).ker

/-- The reflected Verma module is the actual kernel as an enveloping module. -/
def reflectedKernelEquiv (m : ℕ) : Delta (-(m : ℂ) - 2) ≃ₗ[U] integralKernel m := by
  let f := BGG.Induction.linearOfIota (L := Algebra) (inclusion m) (inclusion_ι_smul m)
  have hr : f.range = integralKernel m := by
    ext x
    change x ∈ (inclusion m).range ↔ x ∈ (projection m).ker
    rw [range_inclusion_eq_ker_projection]
  exact (LinearEquiv.ofInjective f (inclusion_injective m)).trans (LinearEquiv.ofEq _ _ hr)

/-- The reflected kernel is simple, hence an atom in the submodule lattice. -/
theorem integralKernel_isAtom (m : ℕ) : IsAtom (integralKernel m) := by
  let := reflected_delta_isSimple m
  exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (reflectedKernelEquiv m).symm)

/-- The finite simple quotient makes the reflected kernel maximal. -/
theorem integralKernel_isCoatom (m : ℕ) : IsCoatom (integralKernel m) := by
  let := BGG.envelopingModule (finiteRepresentation m)
  let := BGG.envelopingModule_isScalarTower (finiteRepresentation m)
  let p := BGG.Induction.linearOfIota (L := Algebra) (projection m) (fun x z =>
    (projection_ι_smul m x z).trans
      (BGG.envelopingModule_ι_smul (finiteRepresentation m) x (projection m z)).symm)
  have hs : IsSimpleModule U (FiniteSpace m) := by
    apply (isSimpleModule_iff _ _).mpr
    constructor
    intro N
    have hE : ∀ w ∈ N.restrictScalars ℂ, finiteRaise m w ∈ N.restrictScalars ℂ := by
      intro w hw
      have h := N.smul_mem (ι e) hw
      change (BGG.envelopingModule (finiteRepresentation m)).smul (ι e) w ∈ N at h
      rw [BGG.envelopingModule_ι_smul,finiteRepresentation_e] at h
      exact h
    have hF : ∀ w ∈ N.restrictScalars ℂ, finiteLower m w ∈ N.restrictScalars ℂ := by
      intro w hw
      have h := N.smul_mem (ι f) hw
      change (BGG.envelopingModule (finiteRepresentation m)).smul (ι f) w ∈ N at h
      rw [BGG.envelopingModule_ι_smul,finiteRepresentation_f] at h
      exact h
    rcases finite_simple m (N.restrictScalars ℂ) hE hF with hb | ht
    · left
      ext w
      exact SetLike.ext_iff.mp hb w
    · right
      ext w
      exact SetLike.ext_iff.mp ht w
  have he : p.ker = integralKernel m := by ext x; rfl
  rw [← he]
  exact isSimpleModule_iff_isCoatom.mp
    (IsSimpleModule.congr (p.quotKerEquivOfSurjective (projection_surjective m)))

end BGG.Sl2.Verma