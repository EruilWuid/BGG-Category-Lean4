import BGG.CategoryO.HighestWeight
import BGG.Verma.InductionCharacter
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.FiniteLength
import BGG.CategoryO.StandardFiltration

/-! Highest-weight lines in finite dimensional modules for the actual positive Borel.
Ordinary Cartan weight semisimplicity remains an explicit hypothesis. -/
noncomputable section
namespace BGG.BorelFlag
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

def cartanInclusion : H →ₗ⁅K⁆ bPos H Δ :=
  { toFun := fun h => ⟨h, Submodule.mem_sup_left h.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_lie' := rfl }

def positiveInclusion : nPos H Δ →ₗ⁅K⁆ bPos H Δ :=
  { toFun := fun n => ⟨n, Submodule.mem_sup_right n.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_lie' := rfl }

variable {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (bPos H Δ) M] [LieModule K (bPos H Δ) M]

/-- The ordinary weight condition on a Borel module, via its actual Cartan inclusion. -/
def HasWeights : Prop :=
  let := LieRingModule.compLieHom M (cartanInclusion H Δ)
  let := LieModule.compLieHom M (cartanInclusion H Δ)
  WeightSemisimple K H M

/-- A nonzero finite Borel weight module contains a nonzero vector on which the entire
Borel acts by the canonical character attached to an ordinary Cartan weight. -/
theorem exists_character_vector [Module.Finite K M] [Nontrivial M]
    (hw : HasWeights H Δ (M := M)) :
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
  obtain ⟨χ, v, hv, hv0⟩ := WeightSemisimple.exists_nonzero_weightVector hw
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

/-- A distinct carrier for every one-dimensional Borel character. -/
def CharacterSpace (_Δ : (rootSystem H).Base) (_μ : H →ₗ[K] K) := K

instance characterAddCommGroup (μ : H →ₗ[K] K) : AddCommGroup (CharacterSpace H Δ μ) :=
  inferInstanceAs (AddCommGroup K)
instance characterModuleK (μ : H →ₗ[K] K) : Module K (CharacterSpace H Δ μ) :=
  inferInstanceAs (Module K K)
instance characterModuleUB (μ : H →ₗ[K] K) :
    Module (UniversalEnvelopingAlgebra K (bPos H Δ)) (CharacterSpace H Δ μ) :=
  CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
instance characterTower (μ : H →ₗ[K] K) :
    IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) (CharacterSpace H Δ μ) :=
  CharacterQuotient.characterScalarTower (Verma.borelCharacter H Δ μ)
instance characterComm (μ : H →ₗ[K] K) :
    SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K (CharacterSpace H Δ μ) := by
  constructor
  intro a r v
  change K at v
  change CharacterQuotient.character (Verma.borelCharacter H Δ μ) a * (r * v) =
    r * (CharacterQuotient.character (Verma.borelCharacter H Δ μ) a * v)
  ring
instance characterFinite (μ : H →ₗ[K] K) : Module.Finite K (CharacterSpace H Δ μ) :=
  inferInstanceAs (Module.Finite K K)

def characterEquiv (μ : H →ₗ[K] K) :
    letI := CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
    CharacterSpace H Δ μ ≃ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] K :=
  LinearEquiv.refl _ _

omit [LieRingModule (bPos H Δ) M] [LieModule K (bPos H Δ) M]
section Enveloping
variable [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K M]

/-- Explicit ordinary Cartan weight condition on a U(b)-module. -/
def HasEnvelopingWeights : Prop :=
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  HasWeights H Δ (M := M)

/-- Lie eigencharacter equations extend to the complete enveloping algebra. -/
theorem character_smul (μ : H →ₗ[K] K) (v : M)
    (hv : ∀ x : bPos H Δ, UniversalEnvelopingAlgebra.ι K x • v =
      Verma.borelCharacter H Δ μ x • v)
    (a : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    a • v = CharacterQuotient.character (Verma.borelCharacter H Δ μ) a • v := by
  induction a using enveloping_induction with
  | hscalar r => simp [CharacterQuotient.character, AlgHom.commutes]
  | hadd a b ha hb => simp [add_smul, ha, hb]
  | hmul a b ha hb =>
    rw [mul_smul, hb, smul_comm, ha, map_mul, mul_smul, smul_comm]
  | hlie x => simpa only [CharacterQuotient.character_iota] using hv x

/-- The actual U(b)-linear map from a character to a character vector. -/
def characterVectorMap (μ : H →ₗ[K] K) (v : M)
    (hv : ∀ x : bPos H Δ, UniversalEnvelopingAlgebra.ι K x • v =
      Verma.borelCharacter H Δ μ x • v) :
    CharacterSpace H Δ μ →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] M := by
  letI := CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
  change K →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] M
  exact {
    toFun := fun r => r • v
    map_add' := fun r s => add_smul r s v
    map_smul' := fun a r => by
      change (CharacterQuotient.character (Verma.borelCharacter H Δ μ) a * r) • v = a • (r • v)
      rw [mul_smul, smul_comm a r v, character_smul H Δ μ v hv a, smul_comm] }
/-- Ordinary Cartan weights are preserved by arbitrary U(b)-submodules. -/
theorem HasEnvelopingWeights.submodule (hw : HasEnvelopingWeights H Δ (M := M))
    (N : Submodule (UniversalEnvelopingAlgebra K (bPos H Δ)) M) :
    HasEnvelopingWeights H Δ (M := N) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := LieRingModule.compLieHom M (cartanInclusion H Δ)
  let := LieModule.compLieHom M (cartanInclusion H Δ)
  let S : LieSubmodule K H M :=
    { N.restrictScalars K with
      lie_mem := fun {x m} hm => N.smul_mem (UniversalEnvelopingAlgebra.ι K (cartanInclusion H Δ x)) hm }
  exact WeightSemisimple.submodule hw S

/-- Ordinary Cartan weights descend to arbitrary U(b)-quotients. -/
theorem HasEnvelopingWeights.quotient (hw : HasEnvelopingWeights H Δ (M := M))
    (N : Submodule (UniversalEnvelopingAlgebra K (bPos H Δ)) M) :
    HasEnvelopingWeights H Δ (M := M ⧸ N) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := LieRingModule.compLieHom M (cartanInclusion H Δ)
  let := LieModule.compLieHom M (cartanInclusion H Δ)
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M ⧸ N)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M ⧸ N)
  let := LieRingModule.compLieHom (M ⧸ N) (cartanInclusion H Δ)
  let := LieModule.compLieHom (M ⧸ N) (cartanInclusion H Δ)
  let q : M →ₗ⁅K,H⁆ M ⧸ N :=
    { N.mkQ.restrictScalars K with
      map_lie' := fun {x m} => N.mkQ.map_smul (UniversalEnvelopingAlgebra.ι K (cartanInclusion H Δ x)) m }
  exact WeightSemisimple.of_surjective hw q N.mkQ_surjective

/-- Simple finite Borel weight modules really are the canonical one-dimensional characters. -/
theorem exists_character_equiv [Module.Finite K M]
    [IsSimpleModule (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
    (hw : HasEnvelopingWeights H Δ (M := M)) :
    ∃ μ : H →ₗ[K] K,
      Nonempty (M ≃ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] CharacterSpace H Δ μ) := by
  let := lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
  have := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K (bPos H Δ)) M
  obtain ⟨μ, v, hv0, hv⟩ := exists_character_vector H Δ hw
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

/-- Every finite-dimensional ordinary-weight Borel module has an actual finite filtration
by canonical one-dimensional Borel characters. Neither a flag nor triangularizability of
this module is assumed. -/
theorem exists_standardFiltration [Module.Finite K M]
    (hw : HasEnvelopingWeights H Δ (M := M)) :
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
    exact exists_character_equiv H Δ
      ((hw.submodule H Δ (step (i.val + 1))).quotient H Δ _)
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










