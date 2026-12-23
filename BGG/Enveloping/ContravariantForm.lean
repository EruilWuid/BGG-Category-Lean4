import BGG.Lie.ChevalleyExistence
import BGG.Enveloping.Anti
import BGG.Enveloping.Submodules
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Lie.Weights.Basic

/-! Contravariant bilinear forms: weight orthogonality and stable orthogonal complements. -/
noncomputable section
namespace BGG
open MulOpposite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The enveloping transpose may be moved from the first variable to the second. -/
def IsContravariant (τ : LieAntiInvolution K L) (B : LinearMap.BilinForm K M) : Prop :=
  ∀ u v w, B (u • v) w = B v (unop (τ.envelopingHom u) • w)

/-- A contravariant form in the book is also symmetric. -/
structure ContravariantForm (τ : LieAntiInvolution K L) where
  bilin : LinearMap.BilinForm K M
  symmetric : ∀ v w, bilin v w = bilin w v
  contravariant : IsContravariant τ bilin

namespace IsContravariant
variable {τ : LieAntiInvolution K L} {B : LinearMap.BilinForm K M} (hB : IsContravariant τ B)

/-- Orthogonal complements of actual enveloping submodules are actual submodules. -/
def orthogonal (N : Submodule (UniversalEnvelopingAlgebra K L) M) :
    Submodule (UniversalEnvelopingAlgebra K L) M where
  carrier := {v | ∀ w ∈ N, B v w = 0}
  zero_mem' := by intro w hw; simp
  add_mem' := by intro v v' hv hv' w hw; simp [hv w hw, hv' w hw]
  smul_mem' := by
    intro u v hv w hw
    rw [hB u v w]
    exact hv _ (N.smul_mem _ hw)

@[simp] theorem mem_orthogonal (N : Submodule (UniversalEnvelopingAlgebra K L) M) (v : M) :
    v ∈ hB.orthogonal N ↔ ∀ w ∈ N, B v w = 0 := Iff.rfl

/-- The left radical of a contravariant form is stable under the full enveloping action. -/
def radical : Submodule (UniversalEnvelopingAlgebra K L) M := hB.orthogonal ⊤

@[simp] theorem mem_radical (v : M) : v ∈ hB.radical ↔ ∀ w, B v w = 0 := by
  simp [radical]

theorem orthogonal_antitone : Antitone hB.orthogonal := by
  intro N N' h v hv w hw
  exact hv w (h hw)

include hB in
/-- Humphreys §3.14(a): distinct ordinary weight spaces are orthogonal. -/
theorem weight_orthogonal (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
    (hτ : ∀ h : H, τ.toLinearMap h = h) (χ ψ : H →ₗ[K] K) (hne : χ ≠ ψ)
    (v w : M) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    v ∈ LieModule.weightSpace M χ → w ∈ LieModule.weightSpace M ψ → B v w = 0 := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  intro hv hw
  have he : ∃ h : H, χ h ≠ ψ h := by
    by_contra hn
    apply hne
    ext h
    exact not_ne_iff.mp (fun hh => hn ⟨h,hh⟩)
  obtain ⟨h,hh⟩ := he
  have hvh := (LieModule.mem_weightSpace χ v).mp hv h
  have hwh := (LieModule.mem_weightSpace ψ w).mp hw h
  change UniversalEnvelopingAlgebra.ι K (h:L) • v = χ h • v at hvh
  change UniversalEnvelopingAlgebra.ι K (h:L) • w = ψ h • w at hwh
  have hc := hB (UniversalEnvelopingAlgebra.ι K (h:L)) v w
  rw [τ.envelopingHom_ι, unop_op, hτ h, hvh, hwh] at hc
  have hs : χ h * B v w = ψ h * B v w := by simpa [smul_eq_mul] using hc
  by_contra hz
  exact hh (mul_right_cancel₀ hz hs)

/-- It suffices to check contravariance on the Lie generators of the enveloping algebra. -/
theorem of_lie (τ : LieAntiInvolution K L) (B : LinearMap.BilinForm K M)
    (hl : ∀ x v w, B (UniversalEnvelopingAlgebra.ι K x • v) w =
      B v (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap x) • w)) : IsContravariant τ B := by
  intro u
  apply enveloping_induction (C:=fun u => ∀ v w,
    B (u • v) w = B v (unop (τ.envelopingHom u) • w)) ?_ ?_ ?_ ?_ u
  · intro c v w
    simp [IsScalarTower.algebraMap_smul, smul_eq_mul]
  · intro x v w
    simpa only [τ.envelopingHom_ι, unop_op] using hl x v w
  · intro a b ha hb v w
    simp only [map_mul, unop_mul, mul_smul]
    rw [ha, hb]
  · intro a b ha hb v w
    simp only [map_add, unop_add, add_smul]
    simp [ha, hb]

end IsContravariant
end BGG



namespace BGG.ContravariantForm
open LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- Weight orthogonality instantiated at the actual proved Chevalley transpose. -/
theorem root_weight_orthogonal (C : BGG.ContravariantForm (M:=M) (Chevalley.rootAntiInvolution H Δ))
    (χ ψ : H →ₗ[K] K) (hne : χ ≠ ψ) (v w : M) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    v ∈ LieModule.weightSpace M χ → w ∈ LieModule.weightSpace M ψ → C.bilin v w = 0 :=
  C.contravariant.weight_orthogonal H (Chevalley.rootAntiInvolution_cartan H Δ) χ ψ hne v w

end BGG.ContravariantForm
