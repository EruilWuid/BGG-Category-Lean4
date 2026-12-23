import BGG.CategoryO.DualExtHigher
import BGG.CategoryO.DualExtensionClass
import BGG.CategoryO.RestrictedDualCenter
import BGG.CategoryO.StandardFiltrationCriterion

/-! Native Ext duality in category O and symmetry for simple highest-weight modules. -/
set_option Elab.async false
noncomputable section
namespace BGG.CategoryODuality
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open Opposite CategoryTheory.Limits
open StandardFiltrationCriterion
attribute [local instance] criterion_noetherian criterion_enoughProjectives criterion_hasExt
local notation "D" => chevalleyEquivalence H Δ
local notation "dual" => obj H Δ (τ) (hτ)
local notation "S₀" => NativeVermaExtensions.simpleObj H Δ
variable (X Y : CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Restricted transpose duality is linear on the actual Hom spaces. -/
theorem map_op_smul {A B : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (a : K) (f : A ⟶ B) :
    (D).functor.map (a • f).op = a • (D).functor.map f.op := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change φ.val (algebraMap K U a • f.hom.hom x) =
    (algebraMap K U a • (map H Δ (τ) (hτ) f).hom.hom φ).val x
  rw [restricted_smul_apply,AlgHom.commutes]
  exact (congrArg φ.val (f.hom.hom.map_smul (algebraMap K U a) x)).symm

local instance dualAdditive : (D).functor.Additive := functor_additive H Δ (τ) (hτ)

/-- All Ext degrees, with no projective or injective condition on X or Y. -/
def extDual (n : ℕ) : Ext X Y n ≃ₗ[K] Ext (dual Y) (dual X) n :=
  DualExt.allEquiv K (D) (map_op_smul H Δ) X Y n

/-- In degree one the equivalence takes the given extension to its actual dual sequence. -/
theorem extDual_class {T : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hT : T.ShortExact) :
    extDual H Δ T.X₃ T.X₁ 1 hT.extClass = (hT.op.map_of_exact (D).functor).extClass :=
  DualExt.oneEquiv_extClass K (D) (map_op_smul H Δ) hT

/-- Transport both objects in the extension group along isomorphisms. -/
def changeObjects {X' Y' : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (a : X ≅ X') (b : Y ≅ Y') (n : ℕ) : Ext X Y n ≃ₗ[K] Ext X' Y' n := by
  let f := (Ext.mk₀ a.inv).precompOfLinear K Y (zero_add n)
  let g := (Ext.mk₀ a.hom).precompOfLinear K Y (zero_add n)
  have hgf (t : Ext X Y n) : g (f t) = t := by
    change (Ext.mk₀ a.hom).comp ((Ext.mk₀ a.inv).comp t (zero_add n)) (zero_add n) = t
    rw [Ext.mk₀_comp_mk₀_assoc,a.hom_inv_id,Ext.mk₀_id_comp]
  have hfg (t : Ext X' Y n) : f (g t) = t := by
    change (Ext.mk₀ a.inv).comp ((Ext.mk₀ a.hom).comp t (zero_add n)) (zero_add n) = t
    rw [Ext.mk₀_comp_mk₀_assoc,a.inv_hom_id,Ext.mk₀_id_comp]
  let p := (Ext.mk₀ b.hom).postcompOfLinear K X' (add_zero n)
  let q := (Ext.mk₀ b.inv).postcompOfLinear K X' (add_zero n)
  have hqp (t : Ext X' Y n) : q (p t) = t := by
    change (t.comp (Ext.mk₀ b.hom) (add_zero n)).comp (Ext.mk₀ b.inv) (add_zero n) = t
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,b.hom_inv_id,Ext.comp_mk₀_id]
  have hpq (t : Ext X' Y' n) : p (q t) = t := by
    change (t.comp (Ext.mk₀ b.inv) (add_zero n)).comp (Ext.mk₀ b.hom) (add_zero n) = t
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,b.inv_hom_id,Ext.comp_mk₀_id]
  exact (LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf,Function.RightInverse.surjective hfg⟩).trans
    (LinearEquiv.ofBijective p ⟨Function.LeftInverse.injective hqp,Function.RightInverse.surjective hpq⟩)

def simpleExtSymmetry (lam μ : Wt) (n : ℕ) :
    Ext (S₀ lam) (S₀ μ) n ≃ₗ[K] Ext (S₀ μ) (S₀ lam) n :=
  (extDual H Δ (S₀ lam) (S₀ μ) n).trans (changeObjects H Δ _ _
    (simpleDualIso H Δ (τ) (hτ) μ) (simpleDualIso H Δ (τ) (hτ) lam) n)

end BGG.CategoryODuality
