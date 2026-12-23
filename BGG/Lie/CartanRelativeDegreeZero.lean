import BGG.Lie.CartanRelativeCohomology

/-! Degree-zero relative cohomology is the actual invariant subspace. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation CEFreeCochains CEFreeCohomology
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The empty wedge in degree zero. -/
def emptyWedge (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ⋀[K]^0 V :=
  exteriorPower.ιMulti K 0 (fun i : Fin 0 => isEmptyElim i)

/-- The degree-zero exterior equivalence sends the empty wedge to one. -/
theorem zeroEquiv_emptyWedge (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    exteriorPower.zeroEquiv K V (emptyWedge K V) = 1 :=
  exteriorPower.zeroEquiv_ιMulti _

/-- In degree zero, exterior projection carries the empty wedge to the empty wedge. -/
theorem exteriorProjection_emptyWedge : exteriorProjection H 0 (emptyWedge K L) = emptyWedge K (Space H) := by
  change exteriorPower.map 0 (quotientMap H).toLinearMap _ = _
  rw [emptyWedge,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact i.elim0

/-- In degree zero the Cartan formula reduces ordinary coboundary to the coefficient action. -/
theorem coboundary_zero_prepend {M : ModuleCat.{u} U} (f : (⋀[K]^0 L) →ₗ[K] M) (x : L) :
    coboundary 0 f (wedgePrepend 0 x (emptyWedge K L)) = (ι x) • f (emptyWedge K L) := by
  change extend f (freeComplexD 0 ((1:U) ⊗ₜ[K] wedgePrepend 0 x (emptyWedge K L))) = _
  rw [← freeCartanE_tmul,freeComplex_zero,freeCartanQ_tmul,
    ExteriorPowerAction.lie_degree_zero, TensorProduct.tmul_zero,sub_zero,one_mul,extend_tmul]

/-- Closed degree-zero relative cochains are the vectors killed by every actual Lie generator. -/
theorem relativeDifferential_zero_iff {M : ModuleCat.{u} U}
    (f : RelativeCochains (M := M) H 0) :
    relativeDifferential H Δ 0 f = 0 ↔ ∀ x : L, (ι x) • f (emptyWedge K (Space H)) = 0 := by
  have hval (x : L) : coboundary 0 (pullback H 0 f) (wedgePrepend 0 x (emptyWedge K L)) =
      (ι x) • f (emptyWedge K (Space H)) := by
    rw [coboundary_zero_prepend]
    change (ι x) • f (exteriorProjection H 0 (emptyWedge K L)) = _
    rw [exteriorProjection_emptyWedge]
  constructor
  · intro h x
    have he := pullback_relativeDifferential H Δ 0 f
    rw [h,map_zero] at he
    have hz := LinearMap.congr_fun he.symm (wedgePrepend 0 x (emptyWedge K L))
    exact hval x ▸ hz
  · intro h
    apply pullback_injective H 1
    rw [pullback_relativeDifferential,map_zero]
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change coboundary 0 (pullback H 0 f) (exteriorPower.ιMulti K 1 v) = 0
    have he : wedgePrepend 0 (v 0) (emptyWedge K L) = exteriorPower.ιMulti K 1 v := by
      rw [emptyWedge,wedgePrepend_wedge]
      congr 1
      funext i
      have h0 : i=0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [← he,hval,h]

/-- Evaluation on the empty wedge determines a degree-zero relative cochain. -/
theorem relativeZero_ext {M : ModuleCat.{u} U}
    {f g : RelativeCochains (M := M) H 0}
    (h : f (emptyWedge K (Space H)) = g (emptyWedge K (Space H))) : f = g := by
  apply LieModuleHom.ext
  intro x
  let e := exteriorPower.zeroEquiv K (Space H)
  have he : e x • emptyWedge K (Space H) = x := by
    apply e.injective
    rw [e.map_smul,show e (emptyWedge K (Space H)) = 1 from zeroEquiv_emptyWedge _ _,smul_eq_mul,mul_one]
  rw [← he,map_smul,map_smul,h]

/-- The actual invariant submodule of the coefficient module. -/
def invariants (M : ModuleCat.{u} U) : Submodule K M where
  carrier := {v | ∀ x : L, (ι x) • v = 0}
  zero_mem' x := smul_zero _
  add_mem' := by
    intro a b ha hb x
    rw [smul_add,ha x,hb x,add_zero]
  smul_mem' := by
    intro a v hv x
    rw [smul_comm (ι x) a,hv x,smul_zero]

/-- A closed degree-zero cochain is linearly equivalent to its invariant value. -/
def degreeZeroCycleEquiv (M : ModuleCat.{u} U) :
    relativeCocycles (M := M) H Δ 0 ≃ₗ[K] invariants M := by
  let F : relativeCocycles (M := M) H Δ 0 →ₗ[K] invariants M :=
    { toFun := fun f => ⟨f.val (emptyWedge K (Space H)),
        (relativeDifferential_zero_iff H Δ f.val).mp f.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    apply Subtype.ext
    apply relativeZero_ext H
    exact congrArg (fun v : invariants M => v.val) h
  · intro v
    let e := exteriorPower.zeroEquiv K (Space H)
    let g : RelativeCochains (M := M) H 0 :=
      { __ := (LinearMap.toSpanSingleton K M v.val).comp e.toLinearMap
        map_lie' := by
          intro t x
          change (e ⁅t,x⁆) • v.val = (ι (t:L)) • ((e x) • v.val)
          rw [ExteriorPowerAction.lie_degree_zero,map_zero,zero_smul,smul_comm (ι (t:L)),v.property,smul_zero] }
    have hg : g (emptyWedge K (Space H)) = v.val := by
      change e (emptyWedge K (Space H)) • v.val = _
      rw [show e (emptyWedge K (Space H)) = 1 from zeroEquiv_emptyWedge _ _,one_smul]
    refine ⟨⟨g,(relativeDifferential_zero_iff H Δ g).mpr (fun x => by rw [hg]; exact v.property x)⟩,
      Subtype.ext hg⟩

/-- Degree-zero relative cohomology identifies with the original Lie invariants. -/
def degreeZeroCohomologyEquiv (M : ModuleCat.{u} U) :
    RelativeCohomology (M := M) H Δ 0 ≃ₗ[K] invariants M :=
  (Submodule.quotEquivOfEqBot _ rfl).trans (degreeZeroCycleEquiv H Δ M)

end BGG.Lie.CartanQuotient

