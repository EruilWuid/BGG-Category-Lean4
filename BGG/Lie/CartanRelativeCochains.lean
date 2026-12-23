import BGG.Lie.CartanQuotient
import BGG.Lie.CEFreeCohomology

/-! Actual relative Chevalley--Eilenberg cochain spaces for the pair of a Lie algebra and its Cartan. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open LieAlgebra.IsKilling BGG.Lie.RootTriangular

universe u

variable {K L M : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

/-- The chosen representative in the two actual nilradicals is a linear section of the quotient. -/
def rootSection : Space H →ₗ[K] L :=
  (((nNeg H Δ).toSubmodule.subtype.comp (LinearMap.fst K (nNeg H Δ) (nPos H Δ))) +
    ((nPos H Δ).toSubmodule.subtype.comp (LinearMap.snd K (nNeg H Δ) (nPos H Δ)))).comp
    (rootComplementEquiv H Δ).symm.toLinearMap

/-- The section followed by the quotient is the identity on actual quotient vectors. -/
theorem rootSection_rightInverse (x : Space H) : quotientMap H (rootSection H Δ x) = x := by
  let E := rootComplementEquiv H Δ
  change quotientMap H ((E.symm x).1.val+(E.symm x).2.val) = x
  exact E.apply_symm_apply x

/-- Exterior projection is equivariant for the Cartan adjoint action. -/
def exteriorProjection (n : ℕ) :
    (⋀[K]^n L) →ₗ⁅K,H⁆ (⋀[K]^n (Space H)) where
  toLinearMap := exteriorPower.map n (quotientMap H).toLinearMap
  map_lie' := by
    intro h x
    let f := (quotientMap H).toLinearMap
    let a := LieModule.toEnd K H L h
    let b := LieModule.toEnd K H (Space H) h
    have he : f.comp a = b.comp f := by
      apply LinearMap.ext
      intro z
      exact (quotientMap H).map_lie h z
    exact LinearMap.congr_fun (CENegativeCartan.exterior_induced_natural n f a b he) x

/-- Exterior projection is surjective, so relative cochains pull back faithfully. -/
theorem exteriorProjection_surjective (n : ℕ) : Function.Surjective (exteriorProjection H n) :=
  exteriorPower.map_surjective (LieSubmodule.Quotient.surjective_mk' H.toLieSubmodule)

/-- A wedge with a Cartan factor vanishes under the actual exterior projection. -/
theorem exteriorProjection_wedge_cartan (n : ℕ) (v : Fin n → L) (i : Fin n) (hi : v i ∈ H) :
    exteriorProjection H n (exteriorPower.ιMulti K n v) = 0 := by
  change exteriorPower.map n (quotientMap H).toLinearMap (exteriorPower.ιMulti K n v) = 0
  rw [exteriorPower.map_apply_ιMulti]
  exact (exteriorPower.ιMulti K n).map_coord_zero i (quotientMap_cartan H ⟨v i,hi⟩)

section Coefficients

variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The relative cochains are ordinary Cartan-equivariant maps out of the exterior quotient. -/
abbrev RelativeCochains (n : ℕ) := (⋀[K]^n (Space H)) →ₗ⁅K,H⁆ M

/-- The relative cochains are precisely the weight-zero ordinary cochains on the Cartan quotient. -/
def relativeCochainsWeightZero (n : ℕ) :
    RelativeCochains (M := M) H n ≃ₗ[K]
      LieModule.weightSpace ((⋀[K]^n (Space H)) →ₗ[K] M) (0 : H →ₗ[K] K) := by
  let F : RelativeCochains (M := M) H n →ₗ[K]
      LieModule.weightSpace ((⋀[K]^n (Space H)) →ₗ[K] M) (0 : H →ₗ[K] K) :=
    { toFun := fun f => ⟨f.toLinearMap,by
        rw [LieModule.mem_weightSpace]
        intro h
        apply LinearMap.ext
        intro x
        rw [LieHom.lie_apply,LinearMap.zero_apply,zero_smul,LinearMap.zero_apply]
        exact sub_eq_zero.mpr ((f.map_lie h x).symm)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g he
    apply LieModuleHom.ext
    intro x
    exact LinearMap.congr_fun (congrArg Subtype.val he) x
  · intro f
    let g : RelativeCochains (M := M) H n :=
      { __ := f.val
        map_lie' := by
          intro h x
          have hf := LinearMap.congr_fun ((LieModule.mem_weightSpace _ _).mp f.property h) x
          rw [LieHom.lie_apply,LinearMap.zero_apply,zero_smul,LinearMap.zero_apply] at hf
          exact (sub_eq_zero.mp hf).symm }
    exact ⟨g,Subtype.ext rfl⟩

/-- View a relative cochain as an ordinary cochain by pulling back via the exterior quotient. -/
def pullback (n : ℕ) : RelativeCochains (M := M) H n →ₗ[K] ((⋀[K]^n L) →ₗ[K] M) where
  toFun f := f.toLinearMap.comp (exteriorProjection H n).toLinearMap
  map_add' f g := by apply LinearMap.ext; intro x; rfl
  map_smul' a f := LinearMap.smul_comp a f.toLinearMap _

theorem pullback_injective (n : ℕ) : Function.Injective (pullback (M := M) H n) := by
  intro f g h
  apply LieModuleHom.ext
  intro x
  obtain ⟨y,rfl⟩ := exteriorProjection_surjective H n x
  have he := LinearMap.congr_fun h y
  change f (exteriorProjection H n y) = g (exteriorProjection H n y) at he
  exact he

end Coefficients

end BGG.Lie.CartanQuotient

