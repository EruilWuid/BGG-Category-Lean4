import BGG.Examples.Sl3.JantzenWalls
import BGG.Weight.DominantDotBruhat
import BGG.Weight.RootPairingWords

/-! Humphreys 4.3: the nonsimple reflection from the alpha translate in the actual Sl3 orbit. -/

noncomputable section

namespace BGG.Examples.Sl3

open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight BGG.Verma
open scoped Classical

local notation "Φ" => rootSystem cartan
local notation "Δ" => standardBase
local notation "λ[" lam "," i "]" => orbitWeight lam i
private def nonsimpleRoot : cartan.root := (positiveRootIndex 2).val
local notation "γ" => nonsimpleRoot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

theorem nonsimple_reflection_on_alpha : positiveReflection 2 * weylElement 1 = weylElement 3 := by
  rw [positiveReflection_mul_element]
  rfl

theorem nonsimple_dot_on_alpha (lam : cartan →ₗ[ℂ] ℂ) :
    BGG.Center.dotAction cartan Δ (positiveReflection 2).val λ[lam,1] = λ[lam,3] := by
  change BGG.Center.dotAction cartan Δ (positiveReflection 2).val
    (BGG.Center.dotAction cartan Δ (weylElement 1).val lam) =
      BGG.Center.dotAction cartan Δ (weylElement 3).val lam
  have he : (positiveReflection 2).val * (weylElement 1).val = (weylElement 3).val :=
    congrArg (fun w : Weyl => w.val) nonsimple_reflection_on_alpha
  rw [← BGG.Center.dotAction_mul,he]

/-- The nonsimple wall at the alpha translate has the positive shifted beta value at the original weight. -/
theorem nonsimple_wall_alpha_coroot (lam : cartan →ₗ[ℂ] ℂ) (hlam : DominantIntegral cartan Δ lam) :
    ∃ n : ℕ, 0 < n ∧ (λ[lam,1]+BGG.Center.rho cartan Δ) ((Φ).coroot γ) = (n:ℂ) := by
  have hb : (Φ).coroot (positiveRootIndex 1).val = (generatorBasis cartan Δ).h' (simpleIndex 1) :=
    (Subtype.ext (generatorBasis_h cartan Δ (simpleIndex 1))).symm
  have hperm : (Φ).weylGroupToPerm (weylElement 1)⁻¹ γ = (positiveRootIndex 1).val := by
    change (Φ).weylGroupToPerm (simpleWeyl 0)⁻¹ (matrixRoot 0 2 (by decide)) = matrixRoot 1 2 (by decide)
    rw [simpleWeyl_inv]
    exact reflection_matrixRoot 0 1 0 2 (by decide) (by decide)
  have he := BGG.RootWords.coroot_smul (Φ) (weylElement 1) (lam+BGG.Center.rho cartan Δ) γ
  rw [hperm] at he
  change ((weylElement 1).val.weightEquiv (lam+BGG.Center.rho cartan Δ)) ((Φ).coroot γ) =
    (lam+BGG.Center.rho cartan Δ) ((Φ).coroot (positiveRootIndex 1).val) at he
  obtain ⟨k,hk⟩ := hlam (simpleIndex 1)
  refine ⟨k+1,by omega,?_⟩
  rw [orbitWeight,BGG.Center.dotAction,sub_add_cancel,he,hb,LinearMap.add_apply,hk,
    BGG.Center.rho_coroot,Nat.cast_succ]

/-- The nonsimple reflection decreases the alpha translate and supplies the actual Verma embedding. -/
theorem nonsimple_embedding_through_alpha (lam : cartan →ₗ[ℂ] ℂ) (hlam : DominantIntegral cartan Δ lam) :
    StrongLinkageStep cartan Δ λ[lam,3] λ[lam,1] ∧ Embeds cartan Δ λ[lam,3] λ[lam,1] := by
  obtain ⟨n,hn,hval⟩ := nonsimple_wall_alpha_coroot lam hlam
  have hweight : λ[lam,3] = λ[lam,1] - (n:ℂ) • (Φ).root γ := by
    rw [← nonsimple_dot_on_alpha lam]
    change BGG.Center.dotAction cartan Δ (RootPairing.Equiv.reflection (Φ) γ) λ[lam,1] = _
    rw [rootDotWeight_eq,hval]
  have h : StrongLinkageStep cartan Δ λ[lam,3] λ[lam,1] :=
    ⟨γ,(positiveRootIndex 2).property,n,hn,hval,hweight⟩
  exact ⟨h,(embeds_iff_strongLinkage cartan Δ _ _).mpr (Relation.ReflTransGen.single h)⟩

/-- The two simple steps through the beta translate also give the indicated genuine embeddings. -/
theorem embedding_chain_through_beta (lam : cartan →ₗ[ℂ] ℂ) (hlam : DominantIntegral cartan Δ lam) :
    Embeds cartan Δ λ[lam,3] λ[lam,2] ∧ Embeds cartan Δ λ[lam,2] lam := by
  have hb (i j : Fin 6) (h : sixLength i < sixLength j) : Embeds cartan Δ λ[lam,j] λ[lam,i] := by
    apply (embeds_iff_strongLinkage cartan Δ _ _).mpr
    exact (dominant_strongLinkage_iff_weylBruhatLE cartan Δ hlam (weylElement j) (weylElement i)).mpr
      ((weylBruhatLE_element_iff i j).mpr (Or.inr h))
  exact ⟨hb 2 3 (by decide),by simpa [orbitWeight,weylElement] using hb 0 2 (by decide)⟩

/-- No single simple reflection from the alpha translate can be the second step in that two-step chain. -/
theorem no_simple_step_through_alpha (lam : cartan →ₗ[ℂ] ℂ) (hlam : DominantIntegral cartan Δ lam)
    (i : (Δ).support) : BGG.Center.dotAction cartan Δ (weylSimple cartan Δ i).val λ[lam,1] ≠ λ[lam,3] := by
  intro h
  change BGG.Center.dotAction cartan Δ (weylSimple cartan Δ i).val
    (BGG.Center.dotAction cartan Δ (weylElement 1).val lam) = _ at h
  rw [← BGG.Center.dotAction_mul] at h
  have hh : weylSimple cartan Δ i * weylElement 1 = weylElement 3 :=
    dominant_weylDot_injective cartan Δ hlam h
  rcases weylSimple_cases i with hi | hi
  · rw [hi,simpleWeyl_mul_element] at hh
    have hn : (0 : Fin 6) = 3 := weylElement_injective hh
    exact (by decide : (0 : Fin 6) ≠ 3) hn
  · rw [hi,simpleWeyl_mul_element] at hh
    have hn : (4 : Fin 6) = 3 := weylElement_injective hh
    exact (by decide : (4 : Fin 6) ≠ 3) hn

end BGG.Examples.Sl3
