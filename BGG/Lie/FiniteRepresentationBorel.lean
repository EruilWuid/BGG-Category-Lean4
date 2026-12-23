import BGG.Lie.BorelFlag
import Mathlib.Algebra.Lie.LieTheorem

/-! Finite-dimensional Borel representations over an algebraically closed field
have canonical character filtrations, without a Cartan weight-semisimplicity hypothesis.
This does not assert complete reducibility or ordinary Cartan weight decomposition. -/
noncomputable section
namespace BGG.BorelFlag
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (bPos H Δ) M] [LieModule K (bPos H Δ) M]
theorem exists_character_vector_of_isAlgClosed [Module.Finite K M] [Nontrivial M]
    [IsAlgClosed K] :
    ∃ μ : H →ₗ[K] K, ∃ v : M, v ≠ 0 ∧
      ∀ x : bPos H Δ, ⁅x, v⁆ = Verma.borelCharacter H Δ μ x • v := by
  classical
  let := LieRingModule.compLieHom M (cartanInclusion H Δ)
  let := LieModule.compLieHom M (cartanInclusion H Δ)
  let b := generatorBasis H Δ
  let e : Δ.support → bPos H Δ := fun i =>
    positiveInclusion H Δ ⟨b.e i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
  let E : Δ.support → M →ₗ[K] M := fun i => LieModule.toEnd K (bPos H Δ) M (e i)
  have he (i : Δ.support) (h : H) :
      ⁅cartanInclusion H Δ h, e i⁆ = (rootSystem H).root i h • e i := by
    apply Subtype.ext
    change ⁅(h : L), b.e i⁆ = (rootSystem H).root i h • b.e i
    simpa only [b, generatorBasis_baseSupp,
      LieSubalgebra.coe_bracket_of_module] using (b.baseSupp_apply_smul_e i h).symm
  have hshift (i : Δ.support) (χ : H →ₗ[K] K) (v : M)
      (hv : v ∈ LieModule.weightSpace M χ) :
      E i v ∈ LieModule.weightSpace M (χ + (rootSystem H).root i) := by
    rw [LieModule.mem_weightSpace] at hv ⊢
    intro h
    change ⁅cartanInclusion H Δ h, ⁅e i, v⁆⁆ = (χ h + (rootSystem H).root i h) • ⁅e i, v⁆
    change ∀ h : H, ⁅cartanInclusion H Δ h, v⁆ = χ h • v at hv
    rw [leibniz_lie, he, smul_lie, hv h, lie_smul]
    simp [add_smul, add_comm]
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K H M
  let := hχ
  obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace M χ)
  have hv : (w : M) ∈ LieModule.weightSpace M χ := w.property
  have hv0 : (w : M) ≠ 0 := fun he => hw (Subtype.ext he)
  let v : M := w
  obtain ⟨μ, v, hv0, hv, hkill⟩ := exists_weight_vector_killed_by_raising
    (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root E hshift
    ⟨χ, (LieModule.weightSpace M χ).toSubmodule.ne_bot_iff.mpr ⟨v, hv, hv0⟩⟩
  have hn (n : nPos H Δ) : ⁅positiveInclusion H Δ n, v⁆ = 0 := by
    let := LieRingModule.compLieHom M (positiveInclusion H Δ)
    let := LieModule.compLieHom M (positiveInclusion H Δ)
    let f : Δ.support → nPos H Δ := fun i =>
      ⟨b.e i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
    have ht : LieSubalgebra.lieSpan K (nPos H Δ) (Set.range f) = ⊤ := by
      rw [← LieSubalgebra.comap_lieSpan_range_eq]
      change (nPos H Δ).comap (nPos H Δ).incl = ⊤
      ext x
      simp [LieSubalgebra.mem_comap, x.property]
    have hk : ∀ i, ⁅f i, v⁆ = 0 := hkill
    exact lie_eq_zero_of_mem_lieSpan_generators f v hk (by rw [ht]; trivial)
  refine ⟨μ, v, hv0, ?_⟩
  intro x
  obtain ⟨⟨h,n⟩, rfl⟩ := (BGG.Lie.Triangular.borelEquiv b).surjective x
  rw [Verma.borelCharacter, BGG.Lie.Triangular.borelCharacter_borelEquiv]
  have heq : BGG.Lie.Triangular.borelEquiv b (h,n) =
      cartanInclusion H Δ h + positiveInclusion H Δ n := Subtype.ext rfl
  rw [heq]
  rw [add_lie, hn, add_zero]
  exact (LieModule.mem_weightSpace μ v).mp hv h

omit [LieRingModule (bPos H Δ) M] [LieModule K (bPos H Δ) M]
section Enveloping
variable [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K M]
theorem exists_character_equiv_of_isAlgClosed [Module.Finite K M]
    [IsSimpleModule (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
    [IsAlgClosed K] :
    ∃ μ : H →ₗ[K] K,
      Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] CharacterSpace H Δ μ) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  have := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K (bPos H Δ)) M
  obtain ⟨μ, v, hv0, hv⟩ := exists_character_vector_of_isAlgClosed H Δ (M := M)
  let f := characterVectorMap H Δ μ v hv
  have hf : f ≠ 0 := by
    intro hf
    have h := LinearMap.congr_fun hf (1 : K)
    change (1 : K) • v = 0 at h
    exact hv0 (by simpa using h)
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro r hr
    change K at r
    change r • v = 0 at hr
    have : (r : K) = 0 := (smul_eq_zero.mp hr).resolve_right hv0
    exact this
  exact ⟨μ, ⟨(LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_ne_zero hf⟩).symm⟩⟩

omit [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K M] in
/-- Every finite-dimensional Borel module over an algebraically closed field has a finite filtration
by canonical one-dimensional Borel characters. Neither a flag nor triangularizability of
this module is assumed. -/
theorem exists_standardFiltration_of_isAlgClosed [Module.Finite K M]
    [IsAlgClosed K] :
    Nonempty (StandardFiltration (A := UniversalEnvelopingAlgebra K (bPos H Δ))
      (CharacterSpace H Δ) M) := by
  classical
  let UB := UniversalEnvelopingAlgebra K (bPos H Δ)
  let : IsNoetherian UB M := isNoetherian_of_tower K inferInstance
  let : IsArtinian UB M := isArtinian_of_tower K inferInstance
  obtain ⟨s, hs0, hs1⟩ := exists_compositionSeries_of_isNoetherian_isArtinian UB M
  let step : ℕ → Submodule UB M := fun n => s ⟨min n s.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmono : Monotone step := fun a b hab =>
    s.strictMono.monotone (show min a s.length ≤ min b s.length from min_le_min_right _ hab)
  have hcov (i : Fin s.length) : step i.val ⋖ step (i.val + 1) := by
    have ha : step i.val = s i.castSucc := by
      apply congrArg s
      apply Fin.ext
      exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
    have hb : step (i.val + 1) = s i.succ := by
      apply congrArg s
      apply Fin.ext
      exact Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)
    rw [ha, hb]
    exact s.step i
  have hfactor (i : Fin s.length) : ∃ μ : H →ₗ[K] K,
      Nonempty (((step (i.val + 1)) ⧸ (step i.val).comap (step (i.val + 1)).subtype)
        ≃ₗ[UB] CharacterSpace H Δ μ) := by
    let := (covBy_iff_quot_is_simple (hmono (Nat.le_succ i.val))).mp (hcov i)
    let : Module.Finite K (step (i.val + 1)) :=
      Module.Finite.of_injective ((step (i.val + 1)).subtype.restrictScalars K)
        (step (i.val + 1)).subtype_injective
    let Q := (step i.val).comap (step (i.val + 1)).subtype
    let : Module.Finite K ((step (i.val + 1)) ⧸ Q) :=
      Module.Finite.of_surjective (Q.mkQ.restrictScalars K) Q.mkQ_surjective
    exact exists_character_equiv_of_isAlgClosed H Δ
  choose μ hμ using hfactor
  exact ⟨{
    length := s.length
    step := step
    monotone := hmono
    zero := by simpa [step, RelSeries.head] using hs0
    exhaustive := by simpa [step, RelSeries.last, Fin.last] using hs1
    label := μ
    factor := fun i => (hμ i).some }⟩

end Enveloping
end BGG.BorelFlag




