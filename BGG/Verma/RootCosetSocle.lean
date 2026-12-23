import BGG.Verma.DominantRootCoset
import BGG.Verma.Socle
import BGG.Verma.OrbitSimplicity
import BGG.CategoryO.BlockLinkage

/-! Common Verma embeddings for all weights in a joint central and root-coset fiber. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Two weights comparable in the integral root order belong to the same root-lattice coset. -/
theorem coset_eq_of_weightLE {μ ν : H →ₗ[K] K}
    (h : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ ν) :
    rootCosetOf H ν = rootCosetOf H μ := by
  obtain ⟨c,hc⟩ := h
  let f := (rootCosetOf H).comp (positiveCombination (k := K) (fun i : Δ.support => (rootSystem H).root i))
  have hz : f = 0 := by
    apply Finsupp.addHom_ext
    intro i n
    change rootCosetOf H (positiveCombination (k := K) (fun i : Δ.support => (rootSystem H).root i)
      (Finsupp.single i n)) = 0
    rw [positiveCombination_single, Nat.cast_smul_eq_nsmul, map_nsmul, rootCosetOf_root, nsmul_zero]
  have hf : rootCosetOf H (ν - μ) = 0 := by
    rw [hc]
    exact DFunLike.congr_fun hz c
  exact sub_eq_zero.mp (by simpa only [map_sub] using hf)

/-- The joint central-character and root-coset fiber is exactly a dot orbit of the root-coset stabilizer. -/
theorem central_and_coset_eq_iff_stabilizer_dot (μ lam : H →ₗ[K] K) :
    (Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam ∧ rootCosetOf H μ = rootCosetOf H lam) ↔
      ∃ g : (rootSystem H).Aut, g ∈ rootCosetStabilizer H lam ∧ Center.dotAction H Δ g lam = μ := by
  constructor
  · rintro ⟨hχ,hcoset⟩
    obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp hχ
    have hρ := weyl_rho_sub_mem_rootLattice H Δ w.val w.property
    have hd := (rootCosetOf_eq_iff H μ lam).mp hcoset
    have he : w.val.weightEquiv lam - lam =
        (μ - lam) - (w.val.weightEquiv (Center.rho H Δ) - Center.rho H Δ) := by
      rw [← hw]
      change _ = (w.val.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ - lam) - _
      rw [map_add]
      abel
    refine ⟨w.val, ⟨w.property, ?_⟩, hw⟩
    rw [he]
    exact (rootLattice H).sub_mem hd hρ
  · rintro ⟨g,hg,rfl⟩
    have hρ := weyl_rho_sub_mem_rootLattice H Δ g hg.1
    refine ⟨AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ ⟨g,hg.1⟩ lam),
      (rootCosetOf_eq_iff H _ _).mpr ?_⟩
    change g.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ - lam ∈ rootLattice H
    rw [map_add]
    have he : g.weightEquiv lam + g.weightEquiv (Center.rho H Δ) - Center.rho H Δ - lam =
        (g.weightEquiv lam - lam) + (g.weightEquiv (Center.rho H Δ) - Center.rho H Δ) := by abel
    rw [he]
    exact (rootLattice H).add_mem hg.2 hρ

/-- Each joint fiber contains an actual shifted dominant weight. -/
theorem exists_shiftedDominant_in_joint_fiber (lam : H →ₗ[K] K) :
    ∃ ν : H →ₗ[K] K, ShiftedDominant H Δ ν ∧
      Center.centralCharacter H Δ ν = Center.centralCharacter H Δ lam ∧ rootCosetOf H ν = rootCosetOf H lam := by
  letI : PartialOrder (H →ₗ[K] K) := rootWeightOrder Δ
  let S := {ν : H →ₗ[K] K | Center.centralCharacter H Δ ν = Center.centralCharacter H Δ lam ∧
    rootCosetOf H ν = rootCosetOf H lam}
  have hS : S.Finite := (Center.centralCharacter_fiber_finite H Δ
    (Center.harishChandraInvariantHom_surjective H Δ) lam).subset fun _ h => h.1
  obtain ⟨ν,hν,hmax⟩ := hS.exists_maximal (show S.Nonempty from ⟨lam,rfl,rfl⟩)
  refine ⟨ν, ?_, hν.1, hν.2⟩
  intro a ha z hz he
  let g := RootPairing.Equiv.reflection (rootSystem H) a
  let ν' := Center.dotAction H Δ g ν
  have hg : g ∈ rootCosetStabilizer H ν := by
    rw [← rootCosetStabilizer_add_rho H Δ ν]
    exact integralReflection_mem_rootCosetStabilizer H (ν + Center.rho H Δ) a ⟨z,he⟩
  have h' := (central_and_coset_eq_iff_stabilizer_dot H Δ ν' ν).mpr ⟨g,hg,rfl⟩
  have hν' : ν' ∈ S := ⟨h'.1.trans hν.1,h'.2.trans hν.2⟩
  have hc : (((-z).toNat : ℕ) : K) = -(z : K) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
  have hdiff : ν' - ν = (((-z).toNat : ℕ) : K) • (rootSystem H).root a := by
    change Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) ν - ν = _
    rw [rootDotWeight_eq,he,hc]
    module
  have hle : ν ≤ ν' := weightLE_of_sub_eq_nat_root H Δ a ha (-z).toNat hdiff
  have hsame : ν' = ν := le_antisymm (hmax hν' hle) hle
  rw [hsame,sub_self,hc] at hdiff
  have hz0 : -(z : K) = 0 := (smul_eq_zero.mp hdiff.symm).resolve_right ((rootSystem H).ne_zero a)
  have hzint : z = 0 := by exact_mod_cast (neg_eq_zero.mp hz0)
  omega

/-- Any two weights in a joint fiber embed into a common actual Verma module. -/
theorem exists_common_verma_of_central_and_coset (μ lam : H →ₗ[K] K)
    (hχ : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam)
    (hcoset : rootCosetOf H μ = rootCosetOf H lam) :
    ∃ ν : H →ₗ[K] K, Embeds H Δ μ ν ∧ Embeds H Δ lam ν := by
  obtain ⟨ν,hdom,hνχ,hνq⟩ := exists_shiftedDominant_in_joint_fiber H Δ lam
  have lift (η : H →ₗ[K] K) (hηχ : Center.centralCharacter H Δ η = Center.centralCharacter H Δ lam)
      (hηq : rootCosetOf H η = rootCosetOf H lam) : Embeds H Δ η ν := by
    obtain ⟨g,hg,rfl⟩ := (central_and_coset_eq_iff_stabilizer_dot H Δ η ν).mp
      ⟨hηχ.trans hνχ.symm,hηq.trans hνq.symm⟩
    exact embeds_dominant_rootCosetStabilizer_orbit H Δ ν hdom g hg
  exact ⟨ν,lift μ hχ hcoset,lift lam rfl rfl⟩

/-- Every simple Verma module embeds in each Verma module in its joint fiber. -/
theorem embeds_of_simple_of_central_and_coset (μ lam : H →ₗ[K] K)
    (hS : IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ lam))
    (hχ : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam)
    (hcoset : rootCosetOf H μ = rootCosetOf H lam) : Embeds H Δ lam μ := by
  obtain ⟨ν,⟨f,hf⟩,⟨g,hg⟩⟩ := exists_common_verma_of_central_and_coset H Δ μ lam hχ hcoset
  obtain ⟨S,hAtom,hLeast⟩ := exists_least_simple_submodule H Δ ν
  letI := hS
  let e := LinearEquiv.ofInjective g hg
  have ha : IsAtom g.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  have hf0 : f.range ≠ ⊥ := by
    intro hrange
    have hgen := LinearMap.mem_range_self f (generator H Δ μ)
    rw [hrange,Submodule.mem_bot] at hgen
    exact generator_ne_zero H Δ μ (hf (hgen.trans f.map_zero.symm))
  have he : S = g.range := (ha.le_iff_eq hAtom.ne_bot).mp (hLeast _ ha.ne_bot)
  have hs : g.range ≤ f.range := he ▸ hLeast _ hf0
  let i := g.codRestrict f.range (fun x => hs (LinearMap.mem_range_self g x))
  exact ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.comp i,
    (LinearEquiv.ofInjective f hf).symm.injective.comp (fun x y h => hg (congrArg Subtype.val h))⟩

/-- The joint fiber gives actual connectivity through the heads of indecomposable Verma modules. -/
theorem indecomposableLinkage_of_central_and_coset (μ lam : H →ₗ[K] K)
    (hχ : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam)
    (hcoset : rootCosetOf H μ = rootCosetOf H lam) : CategoryO.IndecomposableLinkage H Δ μ lam := by
  obtain ⟨ν,⟨f,hf⟩,⟨g,hg⟩⟩ := exists_common_verma_of_central_and_coset H Δ μ lam hχ hcoset
  exact (CategoryO.linkage_of_verma_embedding H Δ f hf).symm.trans
    (CategoryO.linkage_of_verma_embedding H Δ g hg)

/-- A joint fiber contains exactly one highest weight with simple Verma module. -/
theorem existsUnique_simple_in_joint_fiber (lam : H →ₗ[K] K) :
    ∃! ν : H →ₗ[K] K, Center.centralCharacter H Δ ν = Center.centralCharacter H Δ lam ∧
      rootCosetOf H ν = rootCosetOf H lam ∧ IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ ν) := by
  letI : PartialOrder (H →ₗ[K] K) := rootWeightOrder Δ
  let S := {ν : H →ₗ[K] K | Center.centralCharacter H Δ ν = Center.centralCharacter H Δ lam ∧
    rootCosetOf H ν = rootCosetOf H lam}
  have hS : S.Finite := (Center.centralCharacter_fiber_finite H Δ
    (Center.harishChandraInvariantHom_surjective H Δ) lam).subset fun _ h => h.1
  obtain ⟨ν,hν,hmin⟩ := hS.exists_minimal (show S.Nonempty from ⟨lam,rfl,rfl⟩)
  have hsimple : IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ ν) := by
    apply simple_of_dot_minimal H Δ ν
    intro w hle
    have hm : Center.dotAction H Δ w ν ∈ S :=
      ⟨(AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w ν)).trans hν.1,
        (coset_eq_of_weightLE H Δ hle).symm.trans hν.2⟩
    exact le_antisymm hle (hmin hm hle)
  refine ⟨ν,⟨hν.1,hν.2,hsimple⟩,?_⟩
  rintro η ⟨hηχ,hηq,hη⟩
  obtain ⟨f,hf⟩ := embeds_of_simple_of_central_and_coset H Δ η ν hsimple
    (hηχ.trans hν.1.symm) (hηq.trans hν.2.symm)
  letI := hη
  have hf0 : f ≠ 0 := by
    intro he
    apply generator_ne_zero H Δ ν
    apply hf
    simp [he]
  exact (highestWeight_eq_of_equiv H Δ
    (LinearEquiv.ofBijective f ⟨hf,LinearMap.surjective_of_ne_zero hf0⟩)).symm

end BGG.Verma
