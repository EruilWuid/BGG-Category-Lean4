import BGG.Weight.IntegralSimpleSigns
import BGG.Weight.WeylFacetStabilizer
import BGG.Weight.IntegralPartDot
import BGG.Weight.RootCosetPointStabilizer

/-! §7.4 exercise. The integral Weyl subgroup is realized in the ambient
Weyl group. In shifted coordinates the projected point and its rational
facet have the same pointwise stabilizer, also after taking weak closure. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.IntegralFacet
open Module LieAlgebra.IsKilling Verma.FiniteSimpleRationalNorm
open RationalIntegralSubsystem RootCosetSubsystemLift RootCosetIntegralPart FacetSigns
open scoped Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "S" => RootPairing.rootSpan (integralRootPairing H (ξ)) ℚ
local notation "P" => system H (ξ)
local notation "G" => rootCosetStabilizer H (ξ)
local notation "A" => WeylFacet.walls (P) (base H Δ (ξ))
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

local instance finiteIndices (x : H →ₗ[K] K) : Fintype {a : H.root // IntegralRoot H x a} :=
  Fintype.ofFinite _

def point : S := ⟨(project H (ξ) (ξ)).val,project_mem_rational H (ξ) Δ⟩

theorem point_coroot (i : {a : H.root // IntegralRoot H (ξ) a}) :
    algebraMap ℚ K ((P).coroot' i (point H Δ lam)) = (ξ) ((rootSystem H).coroot i.val) := by
  rw [coroot_eq,cast_coroot]
  exact project_coroot H (ξ) (ξ) i

theorem point_fixed_iff (g : G) :
    Center.dotAction H Δ g.val lam = lam ↔
      g.val • (point H Δ lam).val = (point H Δ lam).val := by
  rw [Center.dotAction,sub_eq_iff_eq_add]
  exact fixes_iff H (ξ) g (ξ)

theorem pointwise_weak (g : G) :
    Center.dotAction H Δ g.val lam = lam ↔
      ∀ y ∈ weak (A) (point H Δ lam), g.val • y.val = y.val := by
  obtain ⟨w,hw⟩ := exists_lift H (ξ) g
  have he (y : S) : g.val • y.val = y.val ↔ w • y = y := by
    have h : (w • y).val = g.val • y.val := hw y
    exact ⟨fun hy => Subtype.ext (h.trans hy),fun hy => h.symm.trans (congrArg Subtype.val hy)⟩
  rw [point_fixed_iff,he,WeylFacet.fixes_weak_iff (P) (base H Δ (ξ)) w]
  exact forall_congr' (fun y => forall_congr' (fun _ => (he y).symm))

theorem pointwise_facet (g : G) :
    Center.dotAction H Δ g.val lam = lam ↔
      ∀ y ∈ facet (A) (point H Δ lam), g.val • y.val = y.val := by
  constructor
  · exact fun hg y hy => (pointwise_weak H Δ lam g).mp hg y
      (upper_subset_weak _ _ (facet_subset_upper _ _ hy))
  · exact fun h => (point_fixed_iff H Δ lam g).mpr (h _ (mem_facet _ _))

def unshift (y : S) : H →ₗ[K] K := y.val - (project H (ξ) (ρ)).val

theorem unshift_point : unshift H Δ lam (point H Δ lam) = integralPart H lam := by
  change (project H (ξ) (lam+ρ)).val - (project H (ξ) (ρ)).val = _
  rw [map_add,AddMemClass.coe_add,add_sub_cancel_right]
  exact project_same_subsystem H Δ (integral_add_rho H Δ lam) lam

theorem shift_to_original (y : S) (g : G) :
    Center.dotAction H Δ g.val (unshift H Δ lam y) = unshift H Δ lam y ↔
      g.val • y.val = y.val := by
  have he : unshift H Δ lam y + ρ = y.val + (ρ-(project H (ξ) (ρ)).val) := by
    unfold unshift; abel
  rw [Center.dotAction,sub_eq_iff_eq_add,he]
  change g.val • (y.val + (ρ-(project H (ξ) (ρ)).val)) = _ ↔ _
  rw [smul_add,remainder_fixed H (ξ) (ρ) g,add_left_inj]

theorem pointwise_dot (g : G) :
    Center.dotAction H Δ g.val lam = lam ↔
      ∀ y ∈ facet (A) (point H Δ lam),
        Center.dotAction H Δ g.val (unshift H Δ lam y) = unshift H Δ lam y := by
  simp only [shift_to_original]
  exact pointwise_facet H Δ lam g

theorem pointwise_dot_closure (g : G) :
    Center.dotAction H Δ g.val lam = lam ↔
      ∀ y ∈ weak (A) (point H Δ lam),
        Center.dotAction H Δ g.val (unshift H Δ lam y) = unshift H Δ lam y := by
  simp only [shift_to_original]
  exact pointwise_weak H Δ lam g

end BGG.Weight.IntegralFacet
