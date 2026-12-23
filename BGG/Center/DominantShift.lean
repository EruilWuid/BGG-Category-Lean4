import BGG.Center.DominantShiftCone
import BGG.Center.FiniteSimpleTrace

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The fundamental weights dual to the actual simple-coroot basis. -/
def fundamentalWeight (i : Δ.support) : H →ₗ[K] K := by
  classical
  exact (cartanBasis H Δ).dualBasis i

@[simp] theorem fundamentalWeight_coroot (i j : Δ.support) :
    fundamentalWeight H Δ i ((generatorBasis H Δ).h' j) = @ite K (i = j) (Classical.propDecidable _) 1 0 := by
  classical
  rw [← cartanBasis_apply]
  change (cartanBasis H Δ).dualBasis i ((cartanBasis H Δ) j) = _
  have he := (cartanBasis H Δ).dualBasis_apply_self i j
  by_cases hij : i = j
  · subst j; simpa only [if_pos rfl] using he
  · simpa only [if_neg hij, if_neg (Ne.symm hij)] using he

 theorem rho_dominantIntegral : DominantIntegral H Δ (rho H Δ) :=
  fun i => ⟨1, by simp⟩

 theorem rho_add_fundamentalWeight_dominantIntegral (i : Δ.support) :
    DominantIntegral H Δ (rho H Δ + fundamentalWeight H Δ i) := by
  classical
  intro j
  by_cases hij : i = j
  · exact ⟨2, by simp [LinearMap.add_apply, hij]; norm_num⟩
  · exact ⟨1, by simp [LinearMap.add_apply, hij]⟩

 theorem rho_sub_fundamentalWeight_dominantIntegral (i : Δ.support) :
    DominantIntegral H Δ (rho H Δ - fundamentalWeight H Δ i) := by
  classical
  intro j
  by_cases hij : i = j
  · exact ⟨0, by simp [LinearMap.sub_apply, hij]⟩
  · exact ⟨1, by simp [LinearMap.sub_apply, hij]⟩

/-- A Weyl element fixing rho fixes every K-valued weight. This uses the two
dominant integral test weights rho plus/minus each fundamental weight. -/
theorem weyl_fixes_all_of_fixes_rho (g : simpleReflectionGroup H Δ)
    (hg : g • rho H Δ = rho H Δ) (μ : H →ₗ[K] K) : g • μ = μ := by
  classical
  let T := (RootPairing.Equiv.weightHom (rootSystem H) g.val).toLinearMap
  have hgr : T (rho H Δ) = rho H Δ := hg
  have hb (i : Δ.support) : T (fundamentalWeight H Δ i) = fundamentalWeight H Δ i := by
    obtain ⟨c,hc⟩ := dominantIntegral_weylBounded H Δ _
      (rho_add_fundamentalWeight_dominantIntegral H Δ i) g
    obtain ⟨d,hd⟩ := dominantIntegral_weylBounded H Δ _
      (rho_sub_fundamentalWeight_dominantIntegral H Δ i) g
    change rho H Δ + fundamentalWeight H Δ i - T (rho H Δ + fundamentalWeight H Δ i) = _ at hc
    change rho H Δ - fundamentalWeight H Δ i - T (rho H Δ - fundamentalWeight H Δ i) = _ at hd
    rw [map_add, hgr] at hc
    rw [map_sub, hgr] at hd
    apply weightLE_antisymm Δ.linearIndepOn_root
    · refine ⟨c, ?_⟩
      convert hc using 1 <;> abel
    · refine ⟨d, ?_⟩
      convert hd using 1 <;> abel
  have he : T = LinearMap.id := (cartanBasis H Δ).dualBasis.ext hb
  exact LinearMap.congr_fun he μ

/-- Every arbitrary K-valued weight becomes Weyl-orbit maximal after all
sufficiently large natural shifts by rho. Integrality of μ is not assumed. -/
theorem exists_eventually_weyl_maximal_shift (μ : H →ₗ[K] K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : simpleReflectionGroup H Δ,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
        (μ + n • rho H Δ) (g • (μ + n • rho H Δ)) →
      μ + n • rho H Δ = g • (μ + n • rho H Δ) := by
  classical
  letI := Fintype.ofFinite (simpleReflectionGroup H Δ)
  exact exists_maximal_nsmul_shift (fun i : Δ.support => (rootSystem H).root i)
    Δ.linearIndepOn_root (fun g : simpleReflectionGroup H Δ =>
      (RootPairing.Equiv.weightHom (rootSystem H) g.val).toLinearMap) (rho H Δ)
    (dominantIntegral_weylBounded H Δ _ (rho_dominantIntegral H Δ))
    (weyl_fixes_all_of_fixes_rho H Δ) μ

/-- Eventual dot-orbit maximality for every weight, over an arbitrary split
characteristic-zero field. -/
theorem exists_eventually_dot_maximal_shift (μ : H →ₗ[K] K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : simpleReflectionGroup H Δ,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
        (μ + n • rho H Δ) (dotAction H Δ g (μ + n • rho H Δ)) →
      μ + n • rho H Δ = dotAction H Δ g (μ + n • rho H Δ) := by
  obtain ⟨N,hN⟩ := exists_eventually_weyl_maximal_shift H Δ (μ + rho H Δ)
  refine ⟨N, ?_⟩
  intro n hn g hle
  have hle' := weightLE_add_right hle (rho H Δ)
  have he : μ + n • rho H Δ + rho H Δ = μ + rho H Δ + n • rho H Δ := by abel
  have hd : dotAction H Δ g (μ + n • rho H Δ) + rho H Δ =
      g • (μ + rho H Δ + n • rho H Δ) := by
    dsimp [dotAction]
    rw [sub_add_cancel, he]
    rfl
  rw [he, hd] at hle'
  have hz := hN n hn g hle'
  apply add_right_cancel (b := rho H Δ)
  rw [he, hd]
  exact hz




/-- The shift used above is itself a dominant integral highest weight. -/
theorem nsmul_rho_dominantIntegral (n : ℕ) : DominantIntegral H Δ (n • rho H Δ) := by
  intro i
  refine ⟨n, ?_⟩
  simp

/-- A single usable natural shift for the finite-dimensional tensor construction. -/
theorem exists_dot_maximal_shift (μ : H →ₗ[K] K) :
    ∃ n : ℕ, ∀ g : simpleReflectionGroup H Δ,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
        (μ + n • rho H Δ) (dotAction H Δ g (μ + n • rho H Δ)) →
      μ + n • rho H Δ = dotAction H Δ g (μ + n • rho H Δ) := by
  obtain ⟨N,hN⟩ := exists_eventually_dot_maximal_shift H Δ μ
  exact ⟨N,hN N le_rfl⟩
end BGG.Center


