import BGG.CategoryO.CentralBlock
import Mathlib.Algebra.Exact.Basic

/-! Generalized central characters are closed under submodules, quotients and extensions. -/
noncomputable section
namespace BGG.CategoryO
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
variable {M N E : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup E]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [Module (UniversalEnvelopingAlgebra K L) N]
  [Module (UniversalEnvelopingAlgebra K L) E]

/-- Generalized central characters pull back along actual injective module maps. -/
theorem HasGeneralizedCentralCharacter.of_injective
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : Function.Injective f)
    (hN : HasGeneralizedCentralCharacter χ N) : HasGeneralizedCentralCharacter χ M := by
  intro z m
  obtain ⟨n,hn⟩ := hN z (f m)
  refine ⟨n,hf ?_⟩
  rw [map_smul,map_zero]
  exact hn

/-- Generalized central characters descend along actual surjective module maps. -/
theorem HasGeneralizedCentralCharacter.of_surjective
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : Function.Surjective f)
    (hM : HasGeneralizedCentralCharacter χ M) : HasGeneralizedCentralCharacter χ N := by
  intro z n
  obtain ⟨m,rfl⟩ := hf n
  obtain ⟨r,hr⟩ := hM z m
  exact ⟨r,by rw [← map_smul,hr,map_zero]⟩

/-- The character condition is preserved by the actual submodule action. -/
theorem HasGeneralizedCentralCharacter.submodule
    (hM : HasGeneralizedCentralCharacter χ M)
    (S : Submodule (UniversalEnvelopingAlgebra K L) M) :
    HasGeneralizedCentralCharacter χ S :=
  HasGeneralizedCentralCharacter.of_injective χ S.subtype S.subtype_injective hM

/-- The character condition is preserved by the actual quotient action. -/
theorem HasGeneralizedCentralCharacter.quotient
    (hM : HasGeneralizedCentralCharacter χ M)
    (S : Submodule (UniversalEnvelopingAlgebra K L) M) :
    HasGeneralizedCentralCharacter χ (M ⧸ S) :=
  HasGeneralizedCentralCharacter.of_surjective χ S.mkQ S.mkQ_surjective hM

/-- Two modules with the same generalized character have that character on their direct sum. -/
theorem HasGeneralizedCentralCharacter.prod
    (hM : HasGeneralizedCentralCharacter χ M) (hN : HasGeneralizedCentralCharacter χ N) :
    HasGeneralizedCentralCharacter χ (M × N) := by
  intro z v
  let a := z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z)
  obtain ⟨m,hm⟩ := hM z v.1
  obtain ⟨n,hn⟩ := hN z v.2
  change a^m • v.1 = 0 at hm
  change a^n • v.2 = 0 at hn
  refine ⟨m+n,Prod.ext ?_ ?_⟩
  · change a^(m+n) • v.1 = 0
    rw [Nat.add_comm m n,pow_add,mul_smul,hm,smul_zero]
  · change a^(m+n) • v.2 = 0
    rw [pow_add,mul_smul,hn,smul_zero]

/-- For an actual exact module sequence, a common generalized character extends to the middle. -/
theorem HasGeneralizedCentralCharacter.of_exact
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] E)
    (g : E →ₗ[UniversalEnvelopingAlgebra K L] N)
    (hex : Function.Exact f g)
    (hM : HasGeneralizedCentralCharacter χ M) (hN : HasGeneralizedCentralCharacter χ N) :
    HasGeneralizedCentralCharacter χ E := by
  intro z e
  let a := z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z)
  obtain ⟨n,hn⟩ := hN z (g e)
  have hz : g (a^n • e) = 0 := by rw [map_smul]; exact hn
  obtain ⟨m,hm⟩ := (hex (a^n • e)).mp hz
  obtain ⟨r,hr⟩ := hM z m
  refine ⟨r+n,?_⟩
  change a^(r+n) • e = 0
  rw [pow_add,mul_smul,← hm,← map_smul]
  change f (a^r • m) = 0
  rw [hr,map_zero]

end BGG.CategoryO
