import BGG.Enveloping.Submodules
import Mathlib.Algebra.Lie.Weights.Basic

/-! Local nilpotence on cyclic modules from local nilpotence of the adjoint action. -/
noncomputable section
namespace BGG
open LieModule
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

section LieModule
variable [LieRingModule L M] [LieModule R L M]

/-- If ad(x) is nilpotent, the vectors killed by some power of x form a Lie submodule. -/
def locallyNilpotentPart (x : L) (hx : IsNilpotent (LieAlgebra.ad R L x)) :
    LieSubmodule R L M where
  __ := (toEnd R L M x).maxGenEigenspace 0
  lie_mem {y m} hm := by
    change m ∈ (toEnd R L M x).maxGenEigenspace (0 : R) at hm
    change ⁅y,m⁆ ∈ (toEnd R L M x).maxGenEigenspace (0 : R)
    have hy : y ∈ (toEnd R L L x).maxGenEigenspace (0 : R) := by
      rw [Module.End.mem_maxGenEigenspace]
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, ?_⟩
      simpa only [LieAlgebra.ad, zero_smul, sub_zero, LinearMap.zero_apply] using
        congrArg (fun f : Module.End R L => f y) hn
    simpa only [add_zero] using lie_mem_maxGenEigenspace_toEnd hy hm

@[simp] theorem mem_locallyNilpotentPart (x : L) (hx : IsNilpotent (LieAlgebra.ad R L x))
    (m : M) : m ∈ locallyNilpotentPart (M := M) x hx ↔
      ∃ n : ℕ, (toEnd R L M x ^ n) m = 0 := by
  change m ∈ (toEnd R L M x).maxGenEigenspace 0 ↔ _
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]

/-- Nilpotence at generators propagates to their Lie span. -/
theorem locallyNilpotent_of_mem_lieSpan (x : L)
    (hx : IsNilpotent (LieAlgebra.ad R L x)) (s : Set M)
    (hs : ∀ v ∈ s, ∃ n : ℕ, (toEnd R L M x ^ n) v = 0)
    {m : M} (hm : m ∈ LieSubmodule.lieSpan R L s) :
    ∃ n : ℕ, (toEnd R L M x ^ n) m = 0 := by
  apply (mem_locallyNilpotentPart x hx m).mp
  apply (LieSubmodule.lieSpan_le.mpr (fun v hv =>
    (mem_locallyNilpotentPart x hx v).mpr (hs v hv))) hm

end LieModule
section Enveloping
variable [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra R L) R M]

/-- Restricted powers agree with enveloping powers acting on a vector. -/
theorem toEnd_pow_of_enveloping (x : L) (n : ℕ) (m : M) :
    letI := lieRingModuleOfEnveloping (k := R) (g := L) (M := M)
    letI := lieModuleOfEnveloping (k := R) (g := L) (M := M)
    (toEnd R L M x ^ n) m = UniversalEnvelopingAlgebra.ι R x ^ n • m := by
  let := lieRingModuleOfEnveloping (k := R) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := R) (g := L) (M := M)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change UniversalEnvelopingAlgebra.ι R x • (UniversalEnvelopingAlgebra.ι R x ^ n • m) = _
    rw [← mul_smul, pow_succ']

/-- Adjoint nilpotence propagates annihilation at generators to the full U(L)-span. -/
theorem locallyNilpotent_of_mem_envelopingSpan (x : L)
    (hx : IsNilpotent (LieAlgebra.ad R L x)) (s : Set M)
    (hs : ∀ v ∈ s, ∃ n : ℕ, UniversalEnvelopingAlgebra.ι R x ^ n • v = 0)
    {m : M} (hm : m ∈ Submodule.span (UniversalEnvelopingAlgebra R L) s) :
    ∃ n : ℕ, UniversalEnvelopingAlgebra.ι R x ^ n • m = 0 := by
  let := lieRingModuleOfEnveloping (k := R) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := R) (g := L) (M := M)
  let N := lieSubmoduleToEnveloping (locallyNilpotentPart (M := M) x hx)
  have hle : Submodule.span (UniversalEnvelopingAlgebra R L) s ≤ N := by
    apply Submodule.span_le.mpr
    intro v hv
    change v ∈ locallyNilpotentPart (M := M) x hx
    rw [mem_locallyNilpotentPart]
    simpa only [toEnd_pow_of_enveloping] using hs v hv
  have hn : m ∈ locallyNilpotentPart (M := M) x hx := hle hm
  rw [mem_locallyNilpotentPart] at hn
  simpa only [toEnd_pow_of_enveloping] using hn

end Enveloping
end BGG


