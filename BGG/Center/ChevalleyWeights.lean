import BGG.Center.DotOrbit
import BGG.Weight.WeylBound

/-! Finite Weyl-saturated lower sets of weights over an arbitrary split characteristic-zero field. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The sum of the ordinary Weyl translates of any Cartan weight is zero. -/
theorem simpleReflectionGroup_sum_smul (μ : H →ₗ[K] K) :
    letI := Fintype.ofFinite (simpleReflectionGroup H Δ)
    ∑ g : simpleReflectionGroup H Δ, g • μ = 0 := by
  classical
  letI := Fintype.ofFinite (simpleReflectionGroup H Δ)
  let s : H →ₗ[K] K := ∑ g : simpleReflectionGroup H Δ, g • μ
  have hfix (g : simpleReflectionGroup H Δ) : g • s = s := by
    dsimp [s]
    rw [Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun w : simpleReflectionGroup H Δ => w • μ)
  change s = 0
  apply (cartanBasis H Δ).ext
  intro i
  let g : simpleReflectionGroup H Δ :=
    ⟨RootPairing.Equiv.reflection (rootSystem H) i,
      Subgroup.subset_closure (Set.mem_range_self i)⟩
  have hg := hfix g
  change (RootPairing.Equiv.reflection (rootSystem H) i) • s = s at hg
  rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply] at hg
  have hz : (rootSystem H).coroot' i s = 0 :=
    (smul_eq_zero.mp (sub_eq_self.mp hg)).resolve_right (Δ.linearIndepOn_root.ne_zero i.property)
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  simpa only [cartanBasis_apply, RootPairing.coroot', LinearMap.flip_apply,
    rootSystem_toLinearMap_apply, hc, LinearMap.zero_apply] using hz

/-- Weights whose every ordinary Weyl translate lies below a fixed highest weight
form a finite set. This is the combinatorial finiteness step for integrable highest-weight modules. -/
theorem finite_weyl_bounded_weights (μ : H →ₗ[K] K) :
    {ν : H →ₗ[K] K | ∀ g : simpleReflectionGroup H Δ,
      WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) (g • ν) μ}.Finite := by
  classical
  letI := Fintype.ofFinite (simpleReflectionGroup H Δ)
  let T : simpleReflectionGroup H Δ → (H →ₗ[K] K) →ₗ[K] (H →ₗ[K] K) :=
    fun g => (RootPairing.Equiv.weightHom (rootSystem H) g.val).toLinearMap
  apply finite_of_weightLE_zero_average Δ.linearIndepOn_root T 1
  · rfl
  · exact simpleReflectionGroup_sum_smul H Δ

end BGG.Center


