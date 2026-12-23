import BGG.Examples.Sl4.ExtraPrimitive
import BGG.Examples.Sl4.SingularLinkage
import BGG.Verma.MultiplicityFreeMaximal
import BGG.Verma.NonintegralDominant

/-! The failure of generation of the maximal submodule by embedded
Verma modules, and the resulting obstruction to a Verma resolution
starting with the canonical simple quotient in §6.5. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4.Singular
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical
local notation "Δ" => standardBase
local notation "Φ" => rootSystem cartan
local notation "ρ" => Center.rho cartan standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "aₛ" => simpleRoot
local notation "dot" => Center.dotAction cartan standardBase
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open BGG.Verma
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "G" => generatorBasis cartan standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "M" => Space cartan standardBase
local notation "v" => generator cartan standardBase
local notation "J" => simpleLabel
local notation "eₛ" => fun i : Fin 3 => LieAlgebra.Basis.e (generatorBasis cartan standardBase) (simpleLabel i)
local notation "fₛ" => fun i : Fin 3 => LieAlgebra.Basis.f (generatorBasis cartan standardBase) (simpleLabel i)
local notation "hₛ" => fun i : Fin 3 => LieAlgebra.Basis.h' (generatorBasis cartan standardBase) (simpleLabel i)

open scoped DirectSum
local notation "D" => maximalSubmodule cartan standardBase lam

theorem integral : Center.IntegralWeight cartan Δ lam := by
  intro i
  obtain ⟨j,rfl⟩ := label_exhaustive i
  refine ⟨![-1,0,-1] j,?_⟩
  rw [lam_coordinates]
  fin_cases j <;> norm_num

theorem shifted_dominant : ShiftedDominant cartan Δ lam := by
  intro a ha z hz he
  obtain ⟨p,q,hpq,rfl⟩ := root_exhaustive a
  have hp := (matrixRoot_isPos_iff p q hpq).mp ha
  rw [lam,sub_add_cancel,rootSystem_coroot_apply,coroot_matrixRoot] at he
  have hh := congrArg Complex.re he
  fin_cases p <;> fin_cases q <;> try (exfalso; revert hp; decide)
  all_goals norm_num [omegaTwo,matrixCoroot,SpecialLinear.val_singleSubSingle,Matrix.single_apply] at hh
  all_goals have hh' : (z:ℝ) < 0 := by exact_mod_cast hz
  all_goals linarith

theorem singular : ∃ i : standardBase.support, (lam+ρ) ((Φ).coroot i.val) = 0 := by
  refine ⟨J 0,?_⟩
  rw [show (Φ).coroot (J 0).val = (hₛ) 0 from (Subtype.ext (generatorBasis_h cartan Δ _)).symm,
    LinearMap.add_apply,lam_coordinates,simple_coroot,rho_simpleCoroot]
  norm_num

theorem smaller : embed.range < (D) :=
  lt_of_le_not_ge embed_le (fun h => primitive_outside (h primitive_mem))

theorem sum_eq : properVermaSum cartan Δ lam = embed.range := by
  apply le_antisymm
  · refine iSup_le fun ν => iSup_le fun hν => iSup_le fun f => iSup_le fun hf => ?_
    have he : f ≠ 0 := by
      intro hz
      apply generator_ne_zero cartan Δ ν
      apply hf
      rw [hz];rfl
    apply submodule_le_embed ⟨ν,f,he,rfl⟩
    exact ne_top_of_le_ne_top (maximalSubmodule_isCoatom cartan Δ lam).ne_top
      (hom_range_le_maximal_of_ne cartan Δ f hf hν)
  · exact le_iSup_of_le midWeight (le_iSup_of_le midWeight_ne
      (le_iSup_of_le embed (le_iSup_of_le embed_injective le_rfl)))

theorem proper_sum_strict : properVermaSum cartan Δ lam < (D) := by
  rw [sum_eq]
  exact smaller

theorem radical_not_generated : ¬ generatedByVermaSubmodules cartan Δ lam (D) := by
  intro h
  apply smaller.not_ge
  change sSup _ = (D) at h
  rw [← h]
  apply sSup_le
  exact fun _ hx => submodule_le_embed hx.2
    (ne_top_of_le_ne_top (maximalSubmodule_isCoatom cartan Δ lam).ne_top hx.1)

theorem repeated_factor :
    ∃ μ : Wt, 1 < characterMultiplicity cartan Δ (isInCategoryO cartan Δ lam) μ := by
  by_contra! h
  exact proper_sum_strict.ne (properVermaSum_eq_maximal cartan Δ lam h)

theorem no_first_differential {I : Type*} [DecidableEq I] (a : I → Wt)
    (f : (⨁ i, M (a i)) →ₗ[U] M lam) :
    ¬ Function.Exact f (D).mkQ := by
  intro he
  have hsub (x : ⨁ i, M (a i)) : f x ∈ (D) :=
    (Submodule.Quotient.mk_eq_zero _).mp ((he _).mpr ⟨x,rfl⟩)
  have hr (x : ⨁ i, M (a i)) : f x ∈ embed.range := by
    refine DirectSum.induction_on x (motive:=fun z => f z ∈ embed.range) ?_ ?_ ?_
    · rw [map_zero];exact Submodule.zero_mem _
    · intro i z
      let g := f.comp (DirectSum.lof U I (fun k => M (a k)) i)
      change g z ∈ embed.range
      by_cases hg : g = 0
      · rw [hg];exact Submodule.zero_mem _
      have hle : g.range ≤ (D) := by rintro _ ⟨y,rfl⟩;exact hsub _
      exact submodule_le_embed ⟨a i,g,hg,rfl⟩
        (ne_top_of_le_ne_top (maximalSubmodule_isCoatom cartan Δ lam).ne_top hle) ⟨z,rfl⟩
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  obtain ⟨x,hx⟩ := (he primitive).mp ((Submodule.Quotient.mk_eq_zero _).mpr primitive_mem)
  exact primitive_outside (hx ▸ hr x)

end BGG.Examples.Sl4.Singular
