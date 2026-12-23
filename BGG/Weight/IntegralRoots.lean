import BGG.Center.DotOrbit
import Mathlib.LinearAlgebra.RootSystem.BaseChange
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! The actual integral-root subsystem of an arbitrary Cartan weight. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- Integrality means the actual coroot evaluation is an integer. -/
def IntegralRoot (ξ : H →ₗ[K] K) (a : H.root) : Prop :=
  ∃ z : ℤ, ξ ((rootSystem H).coroot a) = (z : K)

/-- Integral roots are stable under their own genuine root reflections. -/
theorem integralRoot_reflection (ξ : H →ₗ[K] K) {a b : H.root}
    (ha : IntegralRoot H ξ a) (hb : IntegralRoot H ξ b) :
    IntegralRoot H ξ ((rootSystem H).reflectionPerm a b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨n - (rootSystem H).pairingIn ℤ a b * m, ?_⟩
  rw [← (rootSystem H).reflectionPerm_coroot a b]
  simp only [map_sub, map_smul, smul_eq_mul, hn, hm, Int.cast_sub, Int.cast_mul]
  congr 2
  exact ((rootSystem H).algebraMap_pairingIn ℤ a b).symm

/-- The reflected root is integral if and only if the original root is. -/
theorem integralRoot_reflection_iff (ξ : H →ₗ[K] K) {a : H.root}
    (ha : IntegralRoot H ξ a) (b : H.root) :
    IntegralRoot H ξ ((rootSystem H).reflectionPerm a b) ↔ IntegralRoot H ξ b := by
  constructor
  · intro hb
    simpa using integralRoot_reflection H ξ ha hb
  · exact integralRoot_reflection H ξ ha

/-- Restrict the actual reflection permutation to the actual integral roots. -/
def integralReflectionPerm (ξ : H →ₗ[K] K) (a : {a : H.root // IntegralRoot H ξ a}) :
    Equiv.Perm {a : H.root // IntegralRoot H ξ a} where
  toFun b := ⟨(rootSystem H).reflectionPerm a b,
    integralRoot_reflection H ξ a.property b.property⟩
  invFun b := ⟨(rootSystem H).reflectionPerm a b,
    integralRoot_reflection H ξ a.property b.property⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

/-- A genuine root pairing on the original Cartan dual and Cartan spaces. -/
def integralRootPairing (ξ : H →ₗ[K] K) :
    RootPairing {a : H.root // IntegralRoot H ξ a} K (H →ₗ[K] K) H where
  toLinearMap := (rootSystem H).toLinearMap
  root := ⟨fun a => (rootSystem H).root a, fun a b h =>
    Subtype.ext ((rootSystem H).root.injective h)⟩
  coroot := ⟨fun a => (rootSystem H).coroot a, fun a b h =>
    Subtype.ext ((rootSystem H).coroot.injective h)⟩
  root_coroot_two a := (rootSystem H).root_coroot_two a
  reflectionPerm := integralReflectionPerm H ξ
  reflectionPerm_root a b := (rootSystem H).reflectionPerm_root a b
  reflectionPerm_coroot a b := (rootSystem H).reflectionPerm_coroot a b

/-- The inherited pairing is crystallographic, without integrality of the whole weight. -/
instance integralRootPairing_crystallographic (ξ : H →ₗ[K] K) :
    (integralRootPairing H ξ).IsCrystallographic where
  exists_value a b := (rootSystem H).exists_value a.val b.val

/-- The inherited actual roots remain reduced. -/
instance integralRootPairing_reduced (ξ : H →ₗ[K] K) :
    (integralRootPairing H ξ).IsReduced where
  eq_or_eq_neg a b h := RootPairing.IsReduced.eq_or_eq_neg (P := rootSystem H) a.val b.val h

/-- The actual integral roots and coroots span a genuine root system. -/
def integralRootSystem (ξ : H →ₗ[K] K) := (integralRootPairing H ξ).restrictScalars K

/-- Spanning is provided by the actual restricted root and coroot spans. -/
instance integralRootSystem_isRootSystem (ξ : H →ₗ[K] K) :
    (integralRootSystem H ξ).IsRootSystem := inferInstanceAs
      ((integralRootPairing H ξ).restrictScalars K).IsRootSystem

/-- The actual spanned subsystem inherits integer Cartan pairings. -/
instance integralRootSystem_crystallographic (ξ : H →ₗ[K] K) :
    (integralRootSystem H ξ).IsCrystallographic where
  exists_value a b := by
    obtain ⟨z,hz⟩ := (integralRootPairing H ξ).exists_value a b (S := ℤ)
    refine ⟨z, ?_⟩
    have he := (integralRootPairing H ξ).restrictScalars_pairing K a b
    change (integralRootSystem H ξ).pairing a b = _ at he
    exact hz.trans he.symm

/-- Restricting the ambient spaces does not create proportional roots. -/
instance integralRootSystem_reduced (ξ : H →ₗ[K] K) :
    (integralRootSystem H ξ).IsReduced where
  eq_or_eq_neg a b h := by
    have hh : ¬ LinearIndependent K ![(integralRootPairing H ξ).root a,
        (integralRootPairing H ξ).root b] := by
      intro hi
      apply h
      apply LinearIndependent.of_comp (f := (Submodule.span K
        (Set.range (integralRootPairing H ξ).root)).subtype)
      convert hi using 1
      ext i
      fin_cases i <;> rfl
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := integralRootPairing H ξ) a b hh with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)

/-- The actual finite reduced crystallographic subsystem possesses a base. -/
theorem integralRootSystem_nonempty_base (ξ : H →ₗ[K] K) :
    Nonempty (integralRootSystem H ξ).Base := RootPairing.nonempty_base _

/-- The actual integral reflection subgroup inside the original root automorphism group. -/
def integralReflectionGroup (ξ : H →ₗ[K] K) : Subgroup (rootSystem H).Aut :=
  Subgroup.closure (Set.range (fun a : {a : H.root // IntegralRoot H ξ a} =>
    RootPairing.Equiv.reflection (rootSystem H) a))

/-- Every integral-root reflection belongs to the ambient genuine Weyl group. -/
theorem integralReflectionGroup_le_weylGroup (ξ : H →ₗ[K] K) :
    integralReflectionGroup H ξ ≤ (rootSystem H).weylGroup := by
  apply (Subgroup.closure_le (K := (rootSystem H).weylGroup)).mpr
  rintro _ ⟨a,rfl⟩
  exact (rootSystem H).reflection_mem_weylGroup a

end BGG.Weight
