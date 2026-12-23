import BGG.Lie.CartanRelativeProjectiveTerms
import BGG.Lie.CartanRelativeDegreeZero
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! The relative projective complex has its actual exact augmentation to the trivial module. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ε" => (Center.augmentation : UniversalEnvelopingAlgebra K L →ₐ[K] K)
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L)
local notation "W" => AmbientWeightCategory H

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- The ordinary field with the actual trivial enveloping action. -/
def trivialModule : ModuleCat.{u} U := by
  letI : Module U K := Module.compHom K (ε).toRingHom
  exact ModuleCat.of U K

theorem trivialModule_smul (a : U) (x : trivialModule (K := K) (L := L)) :
    (a • x : trivialModule (K := K) (L := L)) = (ε) a * (show K from x) := rfl

/-- The actual trivial module is concentrated in Cartan weight zero. -/
def trivialObject : W := by
  let Q := trivialModule (K := K) (L := L)
  refine ⟨Q,?_⟩
  change WeightSemisimple K H Q
  apply top_unique
  intro v _
  apply le_iSup (fun χ : H →ₗ[K] K => LieModule.weightSpace Q χ) 0
  rw [LieModule.mem_weightSpace]
  intro t
  change (ι (t:L)) • v = (0 : H →ₗ[K] K) t • v
  rw [trivialModule_smul,Center.augmentation_iota,zero_mul,LinearMap.zero_apply,zero_smul]

/-- The scalar space of the actual trivial module is the original ground field. -/
def trivialScalars : K ≃ₗ[K] (trivialObject H).obj where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a b := by
    change a*b = (ε) (algebraMap K U a)*b
    rw [AlgHom.commutes]
    rfl

/-- The degree-zero cochain with value one in the trivial module. -/
def trivialCochain : RelativeCochains (M := (trivialObject H).obj) H 0 where
  __ := (trivialScalars H).toLinearMap.comp (exteriorPower.zeroEquiv K (Space H)).toLinearMap
  map_lie' := by
    intro t x
    change (trivialScalars H) (exteriorPower.zeroEquiv K (Space H) ⁅t,x⁆) =
      (ι (t:L)) • (trivialScalars H (exteriorPower.zeroEquiv K (Space H) x))
    rw [ExteriorPowerAction.lie_degree_zero,map_zero,map_zero,trivialModule_smul,Center.augmentation_iota,zero_mul]

theorem trivialCochain_at_unit :
    trivialCochain H (emptyWedge K (Space H)) = (show (trivialObject H).obj from (1:K)) := by
  change trivialScalars H (exteriorPower.zeroEquiv K (Space H) (emptyWedge K (Space H))) = _
  rw [zeroEquiv_emptyWedge]
  rfl

/-- The augmentation represents the trivial degree-zero cochain. -/
def projectiveAugmentation : projectiveTerm H Δ 0 ⟶ trivialObject H :=
  (termHomEquiv H Δ 0 (trivialObject H)).symm (trivialCochain H)

theorem projectiveAugmentation_cochain :
    termHomEquiv H Δ 0 (trivialObject H) (projectiveAugmentation H Δ) = trivialCochain H :=
  (termHomEquiv H Δ 0 (trivialObject H)).apply_symm_apply _

/-- The augmentation annihilates the first boundary. -/
theorem projectiveAugmentation_comp :
    projectiveBoundary H Δ 0 ≫ projectiveAugmentation H Δ = 0 := by
  apply (termHomEquiv H Δ 1 (trivialObject H)).injective
  rw [termHomEquiv_boundary,projectiveAugmentation_cochain,map_zero]
  apply (relativeDifferential_zero_iff H Δ (trivialCochain H)).mpr
  intro x
  rw [trivialModule_smul,Center.augmentation_iota,zero_mul]

/-- Any actual invariant vector gives an enveloping-linear map from the trivial module. -/
def map_from_invariant (M : W) (v : invariants M.obj) : trivialObject H ⟶ M := by
  have h (a : U) : a • v.val = (ε) a • v.val := by
    induction a using enveloping_induction with
    | hscalar r => rw [algebraMap_smul,AlgHom.commutes] <;> rfl
    | hlie x => rw [v.property x,Center.augmentation_iota,zero_smul]
    | hmul a b ha hb => rw [mul_smul,hb,smul_comm a ((ε) b),ha,map_mul,mul_smul,smul_comm ((ε) b) ((ε) a)]
    | hadd a b ha hb => rw [add_smul,ha,hb,map_add,add_smul]
  exact ObjectProperty.homMk (ModuleCat.ofHom (X := (trivialObject H).obj) (Y := M.obj) {
    toFun r := (show K from r) • v.val
    map_add' _ _ := add_smul _ _ _
    map_smul' a r := by
      change ((ε) a*(show K from r)) • v.val = a • ((show K from r) • v.val)
      rw [smul_comm a,h a,smul_smul,mul_comm] })

theorem map_from_invariant_apply_one (M : W) (v : invariants M.obj) :
    (map_from_invariant H M v).hom.hom (show (trivialObject H).obj from (1:K)) = v.val :=
  one_smul K v.val

/-- A map out of the trivial module is determined by its value at one. -/
theorem trivialHom_ext {M : W} {f g : trivialObject H ⟶ M}
    (h : f.hom.hom (show (trivialObject H).obj from (1:K)) =
      g.hom.hom (show (trivialObject H).obj from (1:K))) : f=g := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (algebraMap K U (show K from x)) • (show (trivialObject H).obj from (1:K)) = x := by
    rw [trivialModule_smul,AlgHom.commutes]
    change (show K from x)*1 = (show K from x)
    exact mul_one _
  rw [← hx,map_smul,map_smul,h]

/-- The actual augmentation is the cokernel of the degree-one relative boundary. -/
def augmentation_isCokernel : IsColimit (CokernelCofork.ofπ
    (projectiveAugmentation H Δ) (projectiveAugmentation_comp H Δ)) := by
  apply Cofork.IsColimit.mk'
  intro s
  let f := s.π
  let M := s.pt
  let c := termHomEquiv H Δ 0 M f
  have hf : projectiveBoundary H Δ 0 ≫ f = 0 := CokernelCofork.condition s
  have hd := termHomEquiv_boundary H Δ 0 M f
  rw [hf,map_zero] at hd
  have hInv := (relativeDifferential_zero_iff H Δ c).mp hd.symm
  let v : invariants M.obj := ⟨c (emptyWedge K (Space H)),hInv⟩
  let g := map_from_invariant H M v
  have hg : projectiveAugmentation H Δ ≫ g = f := by
    apply (termHomEquiv H Δ 0 M).injective
    rw [termHomEquiv_natural,projectiveAugmentation_cochain]
    apply relativeZero_ext H
    rw [relativeMap_apply,trivialCochain_at_unit,map_from_invariant_apply_one]
  refine ⟨g,hg,?_⟩
  intro q hq
  apply trivialHom_ext H
  have hq' := congrArg (fun k : projectiveTerm H Δ 0 ⟶ M =>
    termHomEquiv H Δ 0 M k (emptyWedge K (Space H))) hq
  change termHomEquiv H Δ 0 M (projectiveAugmentation H Δ ≫ q) (emptyWedge K (Space H)) =
    c (emptyWedge K (Space H)) at hq'
  rw [termHomEquiv_natural,projectiveAugmentation_cochain,relativeMap_apply,trivialCochain_at_unit] at hq'
  rw [map_from_invariant_apply_one]
  exact hq'

/-- The beginning of the relative projective chain is an actual exact augmented sequence. -/
theorem projectiveAugmentation_exact :
    (ShortComplex.mk (projectiveBoundary H Δ 0) (projectiveAugmentation H Δ)
      (projectiveAugmentation_comp H Δ)).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (augmentation_isCokernel H Δ)

/-- The actual chain complex of ambient Cartan-weight projectives. -/
def projectiveComplex : ChainComplex W ℕ :=
  ChainComplex.of (projectiveTerm H Δ) (projectiveBoundary H Δ) (projectiveBoundary_squared H Δ)

theorem projectiveComplex_d (n : ℕ) :
    (projectiveComplex H Δ).d (n+1) n = projectiveBoundary H Δ n := by
  simp [projectiveComplex,ChainComplex.of.d]

/-- The actual augmented chain map to the trivial module concentrated in degree zero. -/
def augmentationChainMap : projectiveComplex H Δ ⟶ (ChainComplex.single₀ W).obj (trivialObject H) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨projectiveAugmentation H Δ,by
    rw [projectiveComplex_d]
    exact projectiveAugmentation_comp H Δ⟩

theorem augmentationChainMap_f_zero :
    (augmentationChainMap H Δ).f 0 = projectiveAugmentation H Δ := by
  rw [augmentationChainMap,ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

end BGG.Lie.CartanQuotient

