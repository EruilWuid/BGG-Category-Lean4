import BGG.Verma.IntegralRootEmbedding
import BGG.CategoryO.Multiplicity

/-! Directed positive-root chains and the integral sufficient half of BGG linkage. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- A directed step is an actual downward positive-root reflection with positive integral shift. -/
def StrongLinkageStep (μ lam : H →ₗ[K] K) : Prop :=
  ∃ a : H.root, Δ.IsPos a ∧ ∃ n : ℕ, 0 < n ∧
    (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K) ∧
    μ = lam - (n : K) • (rootSystem H).root a

/-- Directed strong linkage, with reflexivity for an empty reflection chain. -/
def StrongLinkage : (H →ₗ[K] K) → (H →ₗ[K] K) → Prop :=
  Relation.ReflTransGen (StrongLinkageStep H Δ)

theorem strongLinkage_refl (μ : H →ₗ[K] K) : StrongLinkage H Δ μ μ := .refl

theorem strongLinkage_trans {μ ν lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ ν) (h' : StrongLinkage H Δ ν lam) :
    StrongLinkage H Δ μ lam := h.trans h'

/-- Each actual reflection step decreases the usual root order. -/
theorem strongLinkageStep_weightLE {μ lam : H →ₗ[K] K}
    (h : StrongLinkageStep H Δ μ lam) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ lam := by
  obtain ⟨a,ha,n,_,_,rfl⟩ := h
  exact weightLE_of_sub_eq_nat_root H Δ a ha n (by module)

/-- Every directed chain decreases root order. -/
theorem strongLinkage_weightLE {μ lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ lam) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) μ lam := by
  induction h with
  | refl => exact weightLE_refl (k:=K) _ _
  | tail h hs ih => exact weightLE_trans ih (strongLinkageStep_weightLE H Δ hs)

/-- A reflection step preserves the integral weight lattice. -/
theorem strongLinkageStep_integral {μ lam : H →ₗ[K] K}
    (h : StrongLinkageStep H Δ μ lam) (hlam : Center.IntegralWeight H Δ lam) :
    Center.IntegralWeight H Δ μ := by
  obtain ⟨a,_,n,_,hn,rfl⟩ := h
  have hi := CategoryO.integralWeight_dotAction H Δ (rootReflectionGroup H Δ a) lam hlam
  simpa only [rootReflectionGroup, rootDotWeight_eq, hn] using hi

/-- On integral weights a directed positive-root step gives an actual injective Verma map. -/
theorem strongLinkageStep_embeds_of_integral {μ lam : H →ₗ[K] K}
    (h : StrongLinkageStep H Δ μ lam) (hlam : Center.IntegralWeight H Δ lam) :
    Embeds H Δ μ lam := by
  obtain ⟨a,ha,n,_,hn,rfl⟩ := h
  exact embeds_positive_root_of_integral H Δ lam hlam a ha n hn

/-- The sufficient BGG implication for actual integral highest weights and arbitrary root chains. -/
theorem strongLinkage_embeds_of_integral {μ lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ lam) (hlam : Center.IntegralWeight H Δ lam) :
    Embeds H Δ μ lam := by
  induction h with
  | refl => exact Embeds.refl H Δ _
  | tail h hs ih =>
    exact (ih (strongLinkageStep_integral H Δ hs hlam)).trans H Δ
      (strongLinkageStep_embeds_of_integral H Δ hs hlam)

/-- An actual Verma embedding forces positive multiplicity of its simple head. -/
theorem characterMultiplicity_pos_of_embeds {μ lam : H →ₗ[K] K}
    (h : Embeds H Δ μ lam) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ := by
  classical
  obtain ⟨f,hf⟩ := h
  have hμ := isInCategoryO H Δ μ
  have hlam := isInCategoryO H Δ lam
  have hhead := characterMultiplicity_submodule_add_quotient H Δ hμ (maximalSubmodule H Δ μ)
  have hheadμ := congrArg (fun a => a μ) hhead
  have hsimple := congrArg (fun a => a μ) (characterMultiplicity_simple H Δ μ)
  simp only [Finsupp.add_apply] at hheadμ
  simp only [Finsupp.single_eq_same] at hsimple
  have hn := characterMultiplicity_nonneg H Δ (hμ.submodule (maximalSubmodule H Δ μ)) μ
  have hμpos : 0 < characterMultiplicity H Δ hμ μ := by
    change characterMultiplicity H Δ (hμ.quotient (maximalSubmodule H Δ μ)) μ = 1 at hsimple
    omega
  have he : characterMultiplicity H Δ hμ =
      characterMultiplicity H Δ (hlam.submodule f.range) := by
    unfold characterMultiplicity
    congr 1
    exact Subtype.ext (formalCharacter_eq_of_equiv (H:=H) (LinearEquiv.ofInjective f hf))
  have hsum := congrArg (fun a => a μ)
    (characterMultiplicity_submodule_add_quotient H Δ hlam f.range)
  have hquot := characterMultiplicity_nonneg H Δ (hlam.quotient f.range) μ
  simp only [Finsupp.add_apply] at hsum
  rw [he] at hμpos
  omega

/-- Integral directed strong linkage gives positive actual composition multiplicity. -/
theorem characterMultiplicity_pos_of_strongLinkage_integral {μ lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ lam) (hlam : Center.IntegralWeight H Δ lam) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ :=
  characterMultiplicity_pos_of_embeds H Δ (strongLinkage_embeds_of_integral H Δ h hlam)

end BGG.Verma
