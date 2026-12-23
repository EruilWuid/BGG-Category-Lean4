import BGG.CategoryO.TranslationRootCosetFaceSign
import BGG.Weight.RootCosetPointStabilizer

/-! A face-closure translation is a well-defined map on orbit weights. -/

noncomputable section

namespace BGG.TranslationRootCosetFaceSign

open LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open Weight.RationalIntegralSubsystem Weight.RootCosetIntegralPart Weight.RootCosetPointStabilizer
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm TranslationRootCosetFacet

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "W" => RootPairing.weylGroup (rootSystem H)

local instance faceStabilizerFintype : Fintype {a : H.root // IntegralRoot H ξ a} := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

/-- The actual shifted point stabilizer can only grow upon passing to a face closure. -/
theorem fixes_target_of_source (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : rootCosetStabilizer H ξ) (hg : g.val • ξ = ξ) : g.val • (mu+ρ) = mu+ρ := by
  let x : RootPairing.rootSpan (integralRootPairing H ξ) ℚ :=
    ⟨(project H ξ ξ).val,project_mem_rational H ξ Δ⟩
  have hcor (i : C.support) :
      algebraMap ℚ K ((P).coroot' i x) = (lam+ρ) ((rootSystem H).coroot i.val.val) := by
    rw [coroot_eq,cast_coroot]
    exact project_coroot H ξ ξ i.val
  have hx : Closed (P) C x := by
    intro i
    obtain ⟨n,hn⟩ := hf.1 i
    have he : (P).coroot' i x = (n:ℚ) := FaithfulSMul.algebraMap_injective ℚ K
      (by rw [hcor,hn,map_natCast])
    rw [he]
    positivity
  have hG := (fixes_iff_mem_wallSubgroup H ξ C x rfl hx g).mp hg
  clear hg
  induction hG using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    have hs : (lam+ρ) ((rootSystem H).coroot i.val.val.val) = 0 := by
      have he := hcor i.val
      rw [i.property,map_zero] at he
      exact he.symm
    have ht := hf.2.2 i.val hs
    change (rootSystem H).reflection i.val.val.val (mu+ρ) = mu+ρ
    rw [RootPairing.reflection_apply]
    change mu+ρ-(mu+ρ) ((rootSystem H).coroot i.val.val.val) •
      (rootSystem H).root i.val.val.val = mu+ρ
    rw [ht,zero_smul,sub_zero]
  | one => exact one_smul _ _
  | mul a b _ _ ha hb => rw [Subgroup.coe_mul,mul_smul,hb,ha]
  | inv a _ ha =>
    change a.val⁻¹ • (mu+ρ) = mu+ρ
    calc
      _ = a.val⁻¹ • (a.val • (mu+ρ)) := congrArg (fun z : H →ₗ[K] K => a.val⁻¹ • z) ha.symm
      _ = _ := inv_smul_smul a.val (mu+ρ)

/-- Equal source labels translate to equal target labels, including singular sources. -/
theorem dot_eq_target_of_source (C : (P).Base) (hf : InFace H Δ lam mu C)
    (w v : W) (he : Center.dotAction H Δ w.val lam = Center.dotAction H Δ v.val lam) :
    Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu := by
  have hξ : w.val • ξ = v.val • ξ := sub_left_inj.mp he
  let d := v⁻¹*w
  have hd : d.val • ξ = ξ := by
    change (v.val⁻¹*w.val) • ξ = ξ
    rw [mul_smul,hξ,inv_smul_smul]
  let g : rootCosetStabilizer H ξ := ⟨d.val,d.property,by
    change d.val • ξ-ξ ∈ rootLattice H
    rw [hd,sub_self]
    exact (rootLattice H).zero_mem⟩
  have hg := fixes_target_of_source H Δ lam mu C hf g hd
  have hμ : w.val • (mu+ρ) = v.val • (mu+ρ) := by
    change (v.val⁻¹*w.val) • (mu+ρ) = mu+ρ at hg
    rw [mul_smul] at hg
    have hv := congrArg (fun z : H →ₗ[K] K => v.val • z) hg
    rwa [smul_inv_smul] at hv
  exact congrArg (fun z : H →ₗ[K] K => z-ρ) hμ

end BGG.TranslationRootCosetFaceSign

