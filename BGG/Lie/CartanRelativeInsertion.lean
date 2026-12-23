import BGG.Lie.CartanRelativeCochains

/-! Cartan equivariance and horizontality of the coboundary of a relative CE cochain. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation CEFreeCochains CEFreeCohomology
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W[" n "]" => (⋀[K]^n L)
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L)


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- Cartan equivariance of an ordinary cochain under the two adjoint actions. -/
def CochainEquivariant (n : ℕ) (f : W[n] →ₗ[K] M) : Prop :=
  ∀ h : H, ∀ v : W[n], f ⁅h,v⁆ = (ι (h:L)) • f v

/-- The pullback of a relative cochain is Cartan-equivariant. -/
theorem pullback_equivariant (n : ℕ) (f : RelativeCochains (M := M) H n) :
    CochainEquivariant H n (pullback H n f) := by
  intro h v
  change f (exteriorProjection H n ⁅h,v⁆) = ι (h:L) • f (exteriorProjection H n v)
  rw [(exteriorProjection H n).map_lie]
  exact f.map_lie h (exteriorProjection H n v)

/-- Equivariance is precisely annihilation of the actual Cartan operator on free tensors. -/
theorem extend_Q_iff (n : ℕ) (f : W[n] →ₗ[K] M) :
    CochainEquivariant H n f ↔
      ∀ h : H, ∀ z : U ⊗[K] W[n], extend f (freeCartanQ n (h:L) z)=0 := by
  constructor
  · intro hf h z
    have he : ((extend f).restrictScalars K).comp (freeCartanQ n (h:L)) = 0 := by
      apply TensorProduct.ext'
      intro a v
      change extend f (freeCartanQ n (h:L) (a ⊗ₜ[K] v)) = 0
      rw [freeCartanQ_tmul,map_sub,extend_tmul,extend_tmul,mul_smul]
      change a • (ι (h:L) • f v) - a • f ⁅h,v⁆ = 0
      rw [hf h,sub_self]
    exact LinearMap.congr_fun he z
  · intro hf h v
    have he := hf h ((1:U) ⊗ₜ[K] v)
    rw [freeCartanQ_tmul,map_sub,extend_tmul,extend_tmul,one_mul,one_smul] at he
    exact (sub_eq_zero.mp he).symm

/-- The graded Cartan identity gives equivariance of the actual free boundary. -/
theorem freeBoundary_Q_commutes (n : ℕ) (h : L) (z : U ⊗[K] W[n+1]) :
    freeComplexD n (freeCartanQ (n+1) h z) = freeCartanQ n h (freeComplexD n z) :=
  BGG.GradedCartan.boundary_action_commutes
    (freeComplexD (K := K) (L := L)) freeCartanE freeCartanQ
    freeCartanE_span (fun m x y v => DFunLike.congr_fun (freeCartanQ_reverse_commutator m x y) v)
    (fun m x y v => DFunLike.congr_fun (freeCartanQ_insert m x y) v)
    freeComplex_zero freeComplex_cartan n h z

/-- Ordinary coboundary preserves Cartan equivariance. -/
theorem coboundary_equivariant (n : ℕ) (f : W[n] →ₗ[K] M) (hf : CochainEquivariant H n f) :
    CochainEquivariant H (n+1) (coboundary n f) := by
  apply (extend_Q_iff H (n+1) (coboundary n f)).mpr
  intro h z
  change extend (differential n f) (freeCartanQ (n+1) (h:L) z) = 0
  rw [extend_differential,LinearMap.comp_apply]
  change extend f (freeComplexD n (freeCartanQ (n+1) (h:L) z)) = 0
  rw [freeBoundary_Q_commutes]
  exact (extend_Q_iff H n f).mp hf h _

/-- The exterior quotient kills insertion of any Cartan vector. -/
theorem exteriorProjection_prepend_zero (n : ℕ) (h : H) (v : W[n]) :
    exteriorProjection H (n+1) (wedgePrepend n (h:L) v) = 0 := by
  have he : (exteriorProjection H (n+1)).toLinearMap.comp (wedgePrepend n (h:L)) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change exteriorProjection H (n+1) (wedgePrepend n (h:L) (exteriorPower.ιMulti K n w)) = 0
    rw [wedgePrepend_wedge]
    exact exteriorProjection_wedge_cartan H _ _ 0 (by simpa using h.property)
  exact LinearMap.congr_fun he v

/-- The free extension of a relative cochain vanishes on every free Cartan insertion. -/
theorem extend_pullback_insertion_zero (n : ℕ) (f : RelativeCochains (M := M) H (n+1))
    (h : H) (z : U ⊗[K] W[n]) :
    extend (pullback H (n+1) f) (freeCartanE n (h:L) z) = 0 := by
  have he : ((extend (pullback H (n+1) f)).restrictScalars K).comp (freeCartanE n (h:L)) = 0 := by
    apply TensorProduct.ext'
    intro a v
    change extend (pullback H (n+1) f) (freeCartanE n (h:L) (a ⊗ₜ[K] v)) = 0
    rw [freeCartanE_tmul,extend_tmul]
    change a • f (exteriorProjection H (n+1) (wedgePrepend n (h:L) v)) = 0
    rw [exteriorProjection_prepend_zero,map_zero,smul_zero]
  exact LinearMap.congr_fun he z

/-- The ordinary coboundary of the pulled-back relative cochain is horizontal on Cartan insertions. -/
theorem coboundary_pullback_prepend_zero (n : ℕ) (f : RelativeCochains (M := M) H n)
    (h : H) (v : W[n]) :
    coboundary n (pullback H n f) (wedgePrepend n (h:L) v) = 0 := by
  have hQ := (extend_Q_iff H n (pullback H n f)).mp (pullback_equivariant H n f)
  change extend (pullback H n f)
    (freeComplexD n ((1:U) ⊗ₜ[K] wedgePrepend n (h:L) v)) = 0
  rw [← freeCartanE_tmul]
  cases n with
  | zero =>
    rw [freeComplex_zero]
    exact hQ h _
  | succ n =>
    rw [freeComplex_cartan,map_sub,hQ h,extend_pullback_insertion_zero,sub_zero]

end BGG.Lie.CartanQuotient

