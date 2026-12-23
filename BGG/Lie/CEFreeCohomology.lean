import BGG.Lie.CEFreeExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! The ordinary Chevalley–Eilenberg cohomology quotient and its comparison with Ext. -/

noncomputable section

namespace BGG.CEFreeCohomology

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CEAugmentation CEFreeCochains CEFreeExt
open scoped ModuleCat.Algebra TensorProduct

universe u

variable {K L M : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "C" n => ((⋀[K]^n L) →ₗ[K] M)
attribute [local instance] freeTrivialModule
local instance envelopingHasExt : HasExt.{u} (ModuleCat.{u} U) :=
  hasExt_of_enoughProjectives.{u} _

set_option maxHeartbeats 800000

/-- The CE coboundary, bundled as a linear map on cochains. -/
def coboundary (n : ℕ) : (C n) →ₗ[K] (C (n+1)) where
  toFun := differential n
  map_add' f g := by
    change cochainEquiv (n+1) (((cochainEquiv n).symm (f + g)).comp (freeBoundaryU n)) = _
    rw [map_add, LinearMap.add_comp, map_add]
    rfl
  map_smul' r f := by
    change cochainEquiv (n+1) (((cochainEquiv n).symm (r • f)).comp (freeBoundaryU n)) = _
    rw [map_smul, LinearMap.smul_comp, map_smul]
    rfl

/-- Closed cochains in the indicated degree. -/
def cocycles (n : ℕ) : Submodule K (C n) := LinearMap.ker (coboundary n)

/-- The incoming coboundary with codomain restricted to closed cochains. -/
def intoCocycles (n : ℕ) : (C n) →ₗ[K] cocycles (K := K) (L := L) (M := M) (n+1) :=
  (coboundary n).codRestrict _ (differential_squared n)

/-- There is no incoming differential in degree zero. -/
def boundaries : (n : ℕ) → Submodule K (cocycles (K := K) (L := L) (M := M) n)
  | 0 => ⊥
  | n+1 => LinearMap.range (intoCocycles n)

/-- Ordinary Lie algebra cohomology, as closed cochains modulo boundaries. -/
abbrev Cohomology (n : ℕ) :=
  cocycles (K := K) (L := L) (M := M) n ⧸ boundaries (K := K) (L := L) (M := M) n

variable {m : ℕ} (b : Module.Basis (Fin m) K L)

set_option backward.isDefEq.respectTransparency false in
/-- The representative map into native Ext is linear on the space of closed cochains. -/
def classMap (n : ℕ) : cocycles (K := K) (L := L) (M := M) n →ₗ[K]
    Ext (ModuleCat.of U K) (ModuleCat.of U M) n where
  toFun f := classOf b n f f.property
  map_add' f g := by
    change classOf b n (f.val + g.val) _ = classOf b n f.val _ + classOf b n g.val _
    unfold classOf
    have h : cochainHom n (f.val + g.val) = cochainHom n f.val + cochainHom n g.val := by
      apply ModuleCat.hom_ext
      exact (cochainEquiv n).symm.map_add _ _
    let R := freeProjectiveResolution b
    have hf := closed_morphism b n f.val f.property
    have hg := closed_morphism b n g.val g.property
    refine ((R.add_extMk (Y := ModuleCat.of U M) (cochainHom n f.val) (cochainHom n g.val)
      (n+1) rfl hf hg).trans ?_).symm
    congr 1
    exact h.symm
  map_smul' r f := by
    change classOf b n (r • f.val) _ = r • classOf b n f.val f.property
    unfold classOf
    rw [Ext.smul_eq_comp_mk₀, (freeProjectiveResolution b).extMk_comp_mk₀]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change extend (r • f.val) z = (algebraMap K U r) • extend f.val z
    rw [algebraMap_smul]
    exact LinearMap.congr_fun ((cochainEquiv n).symm.map_smul r f.val) z

theorem classMap_surjective (n : ℕ) : Function.Surjective (classMap (K := K) (M := M) b n) := by
  intro x
  obtain ⟨f, hf, h⟩ := classOf_surjective b n x
  exact ⟨⟨f, hf⟩, h⟩

set_option backward.isDefEq.respectTransparency false in
theorem boundaries_succ_eq_ker (n : ℕ) : boundaries (K := K) (L := L) (M := M) (n+1) =
    LinearMap.ker (classMap b (n+1)) := by
  ext f
  change (∃ g, intoCocycles n g = f) ↔ classOf b (n+1) f.val f.property = 0
  rw [classOf_succ_eq_zero_iff b n f.val f.property]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, congrArg (fun (x : cocycles (K := K) (L := L) (M := M) (n+1)) => x.val) h⟩
  · rintro ⟨g, h⟩
    exact ⟨g, Subtype.ext h⟩

/-- Positive-degree ordinary Lie algebra cohomology is the native enveloping Ext group. -/
def extEquivSucc (n : ℕ) : Cohomology (K := K) (L := L) (M := M) (n+1) ≃ₗ[K]
    Ext (ModuleCat.of U K) (ModuleCat.of U M) (n+1) :=
  (Submodule.quotEquivOfEq _ _ (boundaries_succ_eq_ker (M := M) b n)).trans
    (LinearMap.quotKerEquivOfSurjective _ (classMap_surjective b (n+1)))

attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero a closed cochain factors uniquely through the augmentation. -/
def zeroHomEquiv : (ModuleCat.of U K ⟶ ModuleCat.of U M) ≃ₗ[K]
    cocycles (K := K) (L := L) (M := M) 0 := by
  let R := freeProjectiveResolution b
  let decode : (R.complex.X 0 ⟶ ModuleCat.of U M) →ₗ[K] (C 0) :=
    { toFun := fun f => cochainEquiv 0 f.hom
      map_add' := fun f g => (cochainEquiv 0).map_add f.hom g.hom
      map_smul' := by
        intro r f
        apply LinearMap.ext
        intro v
        change (algebraMap K U r) • f.hom ((1 : U) ⊗ₜ[K] v) = r • f.hom ((1 : U) ⊗ₜ[K] v)
        rw [algebraMap_smul] }
  have decode_cochain (f : R.complex.X 0 ⟶ ModuleCat.of U M) : cochainHom 0 (decode f) = f := by
    apply ModuleCat.hom_ext
    exact (cochainEquiv 0).symm_apply_apply f.hom
  have cochain_decode (f : C 0) : decode (cochainHom 0 f) = f :=
    (cochainEquiv 0).apply_symm_apply f
  let pullback : (ModuleCat.of U K ⟶ ModuleCat.of U M) →ₗ[K]
      (R.complex.X 0 ⟶ ModuleCat.of U M) :=
    { toFun := fun f => R.π.f 0 ≫ f
      map_add' := fun f g => Preadditive.comp_add _ _ _ (R.π.f 0) f g
      map_smul' := fun r f => Linear.comp_smul _ _ _ (R.π.f 0) r f }
  let intoClosed := (decode.comp pullback).codRestrict
    (cocycles (K := K) (L := L) (M := M) 0) (fun f => by
      change differential 0 (decode (pullback f)) = 0
      apply (cochainHom_bijective (K := K) (L := L) (M := M) 1).injective
      rw [← cochainHom_d, decode_cochain, cochainHom_zero]
      change R.complex.d 1 0 ≫ R.π.f 0 ≫ f = 0
      rw [← Category.assoc, R.complex_d_comp_π_f_zero, Limits.zero_comp])
  apply LinearEquiv.ofBijective intoClosed
  constructor
  · intro f g hfg
    have hh : decode (pullback f) = decode (pullback g) := congrArg Subtype.val hfg
    have hfg' : cochainHom 0 (decode (pullback f)) = cochainHom 0 (decode (pullback g)) :=
      congrArg (cochainHom 0) hh
    rw [decode_cochain, decode_cochain] at hfg'
    exact (cancel_epi (R.π.f 0)).mp hfg'
  · intro f
    let c := CokernelCofork.ofπ (cochainHom 0 f.val) (closed_morphism b 0 f.val f.property)
    refine ⟨R.isColimitCokernelCofork.desc c, Subtype.ext ?_⟩
    change decode (R.π.f 0 ≫ R.isColimitCokernelCofork.desc c) = f.val
    have hc : R.π.f 0 ≫ R.isColimitCokernelCofork.desc c = cochainHom 0 f.val :=
      R.isColimitCokernelCofork.fac c WalkingParallelPair.one
    rw [hc, cochain_decode]

/-- The comparison with native enveloping Ext in all degrees, including degree zero. -/
def extEquiv (n : ℕ) : Cohomology (K := K) (L := L) (M := M) n ≃ₗ[K]
    Ext (ModuleCat.of U K) (ModuleCat.of U M) n := by
  cases n with
  | zero =>
    exact (Submodule.quotEquivOfEqBot _ rfl).trans
      ((zeroHomEquiv (M := M) b).symm.trans (Ext.linearEquiv₀ (R := K)).symm)
  | succ n => exact extEquivSucc b n

end BGG.CEFreeCohomology

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
