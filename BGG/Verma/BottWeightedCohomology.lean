import BGG.Verma.BottWeightedComparison
import BGG.Verma.BottNegativeCohomology
import BGG.Enveloping.TensorCECochains

/-! An actual comparison of BGG cochains with ordinary negative Lie algebra cohomology. -/

noncomputable section

namespace BGG.Verma.BottWeightedCohomology

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation CEFreeCohomology
open scoped ModuleCat.Algebra
attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
attribute [local instance] freeTrivialModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "T" => ModuleCat.of V K
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X
local notation "P" => BottNegativeExt.resolution H Δ lam hlam
local notation "Q" => BottWeightedComparison.tensorResolution H Δ lam
local notation "cmp" => BottWeightedComparison.comparison H Δ lam hlam
local notation "C" => freeChainComplex (K := K) (L := nNeg H Δ)

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private theorem tensor_chain_d (n : ℕ) : (Q).complex.d (n+1) n =
    (EnvelopingTensorHom.tensorFunctor (K := K) (L := nNeg H Δ) X).map ((C).d (n+1) n) := rfl

/-- Pull a BGG cochain back to the actual tensored CE complex and then evaluate it. -/
def compareMap (n : ℕ) : ((P).complex.X n ⟶ T) →ₗ[K] ((⋀[K]^n (nNeg H Δ)) →ₗ[K] D) :=
  (EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X n).toLinearMap.comp
    (Linear.leftComp K T ((cmp).inv.f n))

/-- The pulled-back cochain is closed because all cochains on the BGG side are closed. -/
def representative (n : ℕ) : ((P).complex.X n ⟶ T) →ₗ[K]
    cocycles (K := K) (L := nNeg H Δ) (M := D) n :=
  (compareMap H Δ lam hlam n).codRestrict _ (fun f => by
    change CEFreeCochains.differential n (EnvelopingTensorCochains.cochainEquiv
      (K := K) (L := nNeg H Δ) X n ((cmp).inv.f n ≫ f)) = 0
    rw [← EnvelopingTensorCochains.cochainEquiv_d, ← tensor_chain_d H Δ lam n,
      ← Category.assoc, ← (cmp).inv.comm (n+1) n, Category.assoc,
      BottNegativeExt.hom_closed H Δ lam hlam n f, comp_zero, map_zero])

/-- Send a BGG cochain to the corresponding class in the ordinary CE quotient. -/
def classMap (n : ℕ) : ((P).complex.X n ⟶ T) →ₗ[K]
    EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) X n :=
  (boundaries n).mkQ.comp (representative H Δ lam hlam n)

private theorem recover (n : ℕ) (f : (P).complex.X n ⟶ T) :
    (cmp).hom.f n ≫ (cmp).inv.f n ≫ f = f := by
  let J := (cmp).homotopyHomInvId
  have hx : dNext n J.hom ≫ f = 0 := by
    rw [dNext_nat, Category.assoc]
    cases n with
    | zero =>
      rw [(P).complex.shape 0 0 (by simp), zero_comp]
    | succ n =>
      simpa only [Nat.succ_sub_one] using
        BottNegativeExt.hom_closed H Δ lam hlam n (J.hom n (n+1) ≫ f)
  have hy : prevD n J.hom ≫ f = 0 := by
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp), Category.assoc,
      BottNegativeExt.hom_closed H Δ lam hlam n f, comp_zero]
  rw [← Category.assoc]
  change (((cmp).hom ≫ (cmp).inv).f n) ≫ f = f
  rw [J.comm n, Preadditive.add_comp, Preadditive.add_comp, hx, hy]
  simp

/-- If the representative is a boundary, its precomposition with the inverse lift is zero. -/
theorem classMap_injective (n : ℕ) : Function.Injective (classMap H Δ lam hlam n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hb : representative H Δ lam hlam n f ∈ boundaries n :=
    (Submodule.Quotient.mk_eq_zero _).mp hf
  cases n with
  | zero =>
    have hzero : representative H Δ lam hlam 0 f = 0 := by
      simpa only [boundaries, Submodule.mem_bot] using hb
    have hc := congrArg Subtype.val hzero
    let a := EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X 0
    change a ((cmp).inv.f 0 ≫ f) = 0 at hc
    have hz := a.injective (hc.trans a.map_zero.symm)
    simpa only [hz, comp_zero] using (recover H Δ lam hlam 0 f).symm
  | succ n =>
    obtain ⟨g,hg⟩ := hb
    have hc := congrArg (fun z : cocycles (K := K) (L := nNeg H Δ) (M := D) (n+1) => z.val) hg
    let a := EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X (n+1)
    let y := (EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X n).symm g
    change CEFreeCochains.differential n g = a ((cmp).inv.f (n+1) ≫ f) at hc
    have hz : (Q).complex.d (n+1) n ≫ y = (cmp).inv.f (n+1) ≫ f := by
      apply a.injective
      change EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X (n+1)
        ((Q).complex.d (n+1) n ≫ y) = _
      rw [tensor_chain_d H Δ lam n, EnvelopingTensorCochains.cochainEquiv_d]
      dsimp only [y]
      rw [LinearEquiv.apply_symm_apply]
      exact hc
    have hn := recover H Δ lam hlam (n+1) f
    rw [← hz, ← Category.assoc, (cmp).hom.comm (n+1) n, Category.assoc,
      BottNegativeExt.hom_closed H Δ lam hlam n ((cmp).hom.f n ≫ y)] at hn
    exact hn.symm

/-- The actual comparison induces a linear equivalence with ordinary CE cohomology. -/
def cohomologyEquiv (n : ℕ) : ((P).complex.X n ⟶ T) ≃ₗ[K]
    EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) X n := by
  let e := BottNegativeCohomology.coordinates H Δ lam hlam n
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  letI := Module.Finite.of_injective e.toLinearMap e.injective
  exact LinearEquiv.ofInjectiveOfFinrankEq (classMap H Δ lam hlam n) (classMap_injective H Δ lam hlam n)
    ((BottNegativeExt.homCoordinates H Δ lam hlam n).finrank_eq.trans e.finrank_eq.symm)

end BGG.Verma.BottWeightedCohomology

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
