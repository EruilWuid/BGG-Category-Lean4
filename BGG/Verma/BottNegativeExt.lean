import BGG.Verma.BottNegativeHom
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
namespace BGG.Verma.BottNegativeExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule NegativeHomTrivial.trivialComm
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "N" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X" => Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ModuleCat.of (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ lam))

theorem chain_d (n : ℕ) : (BottNegativeResolution.chain H Δ lam hlam).d (n+1) n =
    BottNegativeResolution.differential H Δ lam hlam n := by
  simp [BottNegativeResolution.chain, ChainComplex.of.d]

def resolutionMap : BottNegativeResolution.chain H Δ lam hlam ⟶ (ChainComplex.single₀ (ModuleCat N)).obj X :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨BottNegativeResolution.augmentation H Δ lam hlam, by
    rw [chain_d]
    apply ModuleCat.hom_ext
    exact (BottNegativeResolution.exact_zero H Δ lam hlam).linearMap_comp_eq_zero⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def resolution : ProjectiveResolution X where
  complex := BottNegativeResolution.chain H Δ lam hlam
  projective := BottNegativeResolution.term_projective H Δ lam
  π := resolutionMap H Δ lam hlam
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        change Function.Exact ((BottNegativeResolution.chain H Δ lam hlam).d 1 0).hom
          (BottNegativeResolution.augmentation H Δ lam hlam).hom
        rw [chain_d]
        exact BottNegativeResolution.exact_zero H Δ lam hlam
      · apply (ModuleCat.epi_iff_surjective _).mpr
        exact BottNegativeResolution.augmentation_surjective H Δ lam hlam
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
      apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      change Function.Exact ((BottNegativeResolution.chain H Δ lam hlam).d (n+2) (n+1)).hom
        ((BottNegativeResolution.chain H Δ lam hlam).d (n+1) n).hom
      rw [chain_d,chain_d]
      exact BottNegativeResolution.exact_succ H Δ lam hlam n⟩

section Abstract
variable {A : Type*} [Category.{u} A] [CategoryTheory.Abelian A] [HasExt.{u} A] [Linear K A]
variable {M Y : A} (R : ProjectiveResolution M)
    (hz : ∀ n (f : R.complex.X n ⟶ Y), R.complex.d (n+1) n ≫ f = 0)

def classMap (n : ℕ) : (R.complex.X n ⟶ Y) →ₗ[K] Ext M Y n where
  toFun f := R.extMk f (n+1) rfl (hz n f)
  map_add' f g := (R.add_extMk f g _ rfl (hz n f) (hz n g)).symm
  map_smul' r f := by
    rw [Ext.smul_eq_comp_mk₀, R.extMk_comp_mk₀]
    simp [Linear.comp_smul]

def positiveEquiv (n : ℕ) : (R.complex.X (n+1) ⟶ Y) ≃ₗ[K] Ext M Y (n+1) := by
  apply LinearEquiv.ofBijective (classMap R hz (n+1))
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    obtain ⟨g,hg⟩ := (R.extMk_eq_zero_iff f _ rfl (hz _ f) n rfl).mp hf
    exact hg.symm.trans (hz n g)
  · intro a
    obtain ⟨f,hf,he⟩ := R.extMk_surjective a (n+2) rfl
    exact ⟨f,he⟩

def zeroEquiv : (R.complex.X 0 ⟶ Y) ≃ₗ[K] Ext M Y 0 := by
  let g : (M ⟶ Y) →ₗ[K] (R.complex.X 0 ⟶ Y) :=
    { toFun := fun f => R.π.f 0 ≫ f
      map_add' := fun f g => Preadditive.comp_add _ _ _ (R.π.f 0) f g
      map_smul' := fun r f => Linear.comp_smul _ _ _ (R.π.f 0) r f }
  apply (LinearEquiv.ofBijective g _).symm.trans (Ext.linearEquiv₀ (R := K)).symm
  constructor
  · intro x y h
    exact (cancel_epi (R.π.f 0)).mp h
  · intro f
    let c := CokernelCofork.ofπ f (hz 0 f)
    exact ⟨R.isColimitCokernelCofork.desc c,R.isColimitCokernelCofork.fac c WalkingParallelPair.one⟩

def homExtEquiv (n : ℕ) : (R.complex.X n ⟶ Y) ≃ₗ[K] Ext M Y n := by
  cases n with
  | zero => exact zeroEquiv R hz
  | succ n => exact positiveEquiv R hz n
end Abstract

local instance instHasExt : HasExt.{u} (ModuleCat.{u} N) := hasExt_of_enoughProjectives.{u} _

theorem hom_closed (n : ℕ) (f : (resolution H Δ lam hlam).complex.X n ⟶ ModuleCat.of N K) :
    (resolution H Δ lam hlam).complex.d (n+1) n ≫ f = 0 := by
  change (BottNegativeResolution.chain H Δ lam hlam).d (n+1) n ≫ f = 0
  rw [chain_d]
  apply ModuleCat.hom_ext
  exact DFunLike.congr_fun (BottNegativeHom.homDifferential_zero H Δ lam hlam n) f.hom

def homCoordinates (n : ℕ) :
    let T := (resolution H Δ lam hlam).complex.X n
    let Y := ModuleCat.of N K
    letI := Linear.homModule (R := K) T Y
    (T ⟶ Y) ≃ₗ[K]
      (WeakBGGCanonicalBiproduct.Layer H Δ n → K) := by
  let T := (resolution H Δ lam hlam).complex.X n
  let Y := ModuleCat.of N K
  letI := Linear.homModule (R := K) T Y
  let f : (T ⟶ Y) →ₗ[K]
      BottNegativeHom.Cochains H Δ lam n :=
    { toFun := fun g => g.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun k g => by
        apply LinearMap.ext
        intro x
        change (Center.augmentation : N →ₐ[K] K) (algebraMap K N k) * (g.hom x : K) =
          k * (g.hom x : K)
        rw [AlgHom.commutes] <;> rfl }
  exact (LinearEquiv.ofBijective f ModuleCat.hom_bijective).trans
    (BottNegativeHom.coordinates H Δ lam n)

set_option backward.isDefEq.respectTransparency false in
def extCoordinates (n : ℕ) :
    Ext X (ModuleCat.of N K) n ≃ₗ[K] (WeakBGGCanonicalBiproduct.Layer H Δ n → K) := by
  exact (homExtEquiv (K := K) (resolution H Δ lam hlam) (hom_closed H Δ lam hlam) n).symm.trans
    (homCoordinates H Δ lam hlam n)

include hlam in
theorem ext_finrank (n : ℕ) :
    finrank K (Ext X (ModuleCat.of N K) n) = Nat.card (WeakBGGCanonicalBiproduct.Layer H Δ n) := by
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  rw [(extCoordinates H Δ lam hlam n).finrank_eq,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

end BGG.Verma.BottNegativeExt
