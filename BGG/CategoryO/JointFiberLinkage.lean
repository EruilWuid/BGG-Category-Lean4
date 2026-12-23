import BGG.Verma.RootCosetSocle
import BGG.Center.RootCosetCompatibility
import BGG.CategoryO.CentralBlockClosure
import BGG.Center.SimpleCharacter
import BGG.Verma.SimplicityCriterion

/-! Indecomposable linkage is exactly the joint central-character and root-coset relation. -/
noncomputable section
namespace BGG.CategoryO
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 3200000

section Module
variable {M : Type (max u v)} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- An indecomposable object of O belongs to a single joint component. -/
theorem indecomposable_joint_component (hO : IsInCategoryO K L H (nPos H Δ) M)
    (hind : ModuleIndecomposable U M) : ∃ p, Center.rootCentralComponent (M := M) H p = ⊤ := by
  letI : Nontrivial M := hind.1
  let F := Center.rootCentralComponent (M := M) H
  have ht : (⨆ p, F p) = ⊤ := Center.rootCentralComponent_iSup_eq_top H Δ hO
  obtain ⟨p,hp⟩ : ∃ p, F p ≠ ⊥ := by
    by_contra! h
    exact bot_ne_top ((iSup_eq_bot.mpr h).symm.trans ht)
  let Q := ⨆ q, ⨆ _ : q ≠ p, F q
  have hsup : F p ⊔ Q = ⊤ := by
    apply top_unique
    rw [← ht]
    apply iSup_le
    intro q
    by_cases h : q = p
    · subst q
      exact le_sup_left
    · have hq : F q ≤ Q := le_iSup_of_le q (le_iSup (fun _ : q ≠ p => F q) h)
      exact hq.trans le_sup_right
  have hdis : Disjoint (F p) Q := Center.rootCentralComponent_independent (M := M) H p
  have hbot : Q = ⊥ := (hind.2 _ _ ⟨hdis,codisjoint_iff.mpr hsup⟩).resolve_left hp
  exact ⟨p, by simpa only [hbot,sup_bot_eq] using hsup⟩

private theorem pair_of_simple_subquotient
    (hO : IsInCategoryO K L H (nPos H Δ) M)
    {p : RootCoset H × (Subalgebra.center K U →ₐ[K] K)}
    (hp : Center.rootCentralComponent (M := M) H p = ⊤) (μ : H →ₗ[K] K)
    (hμ : OccursAsSubquotient U (Verma.SimpleQuotient H Δ μ) M) :
    (rootCosetOf H μ, Center.centralCharacter H Δ μ) = p := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  have hq : rootCosetSubmodule (M := M) H p.1 = ⊤ :=
    top_unique (hp ▸ inf_le_left)
  have hc : Center.centralCharacterSpace (M := M) p.2 = ⊤ :=
    top_unique (hp ▸ inf_le_right)
  obtain ⟨S,f,hf⟩ := hμ
  have hMχ := (hasGeneralizedCentralCharacter_iff_space_eq_top (M := M) p.2).mpr hc
  have hSχ := HasGeneralizedCentralCharacter.submodule p.2 hMχ S
  have hχ := HasGeneralizedCentralCharacter.of_surjective p.2 f hf hSχ
  letI := Verma.simpleQuotient_isSimple H Δ μ
  letI : Nontrivial (Verma.SimpleQuotient H Δ μ) := IsSimpleModule.nontrivial U _
  refine Prod.ext ?_ (scalar_character_eq_of_generalized p.2 _ hχ (Center.central_smul_simpleQuotient H Δ μ))
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := S)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := S)
  let G := Verma.SimpleQuotient H Δ μ
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := G)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := G)
  let y := Verma.simpleGenerator H Δ μ
  have hy : y ∈ LieModule.weightSpace G μ :=
    (LieModule.mem_weightSpace _ _).mpr (fun h => Verma.simpleGenerator_weight H Δ μ h)
  obtain ⟨x,hx,hxy⟩ := exists_weight_preimage (hO.submodule S).2.1
    ((envelopingLinearMapToLie f).restrictLie H) hf μ hy
  have hx0 : x.val ≠ 0 := by
    intro hz
    have hz' : x = 0 := Subtype.ext hz
    exact Verma.simpleGenerator_ne_zero H Δ μ (by simpa [hz'] using hxy.symm)
  let incl := (envelopingLinearMapToLie S.subtype).restrictLie H
  have hxM : x.val ∈ LieModule.weightSpace M μ := (weightSpaceMap incl μ ⟨x,hx⟩).property
  have hxq : x.val ∈ rootCosetSubmodule (M := M) H (rootCosetOf H μ) :=
    weightSpace_le_rootCosetWeightSpace H μ hxM
  by_contra hn
  have hd := (rootCosetSubmodule_independent (M := M) H).pairwiseDisjoint hn
  change Disjoint (rootCosetSubmodule (M := M) H (rootCosetOf H μ))
    (rootCosetSubmodule (M := M) H p.1) at hd
  rw [hq, disjoint_iff_inf_le, inf_top_eq] at hd
  exact hx0 (by simpa only [Submodule.mem_bot] using hd hxq)

end Module

/-- Connectivity by actual indecomposable objects of O is the joint fiber relation,
also for nonintegral and singular highest weights. -/
theorem indecomposableLinkage_iff_central_and_coset (μ ν : H →ₗ[K] K) :
    IndecomposableLinkage H Δ μ ν ↔
      Center.centralCharacter H Δ μ = Center.centralCharacter H Δ ν ∧ rootCosetOf H μ = rootCosetOf H ν := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl,rfl⟩
    | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2⟩
    | witness hO hind hμ hν =>
      obtain ⟨p,hp⟩ := indecomposable_joint_component H Δ hO hind
      have he := (pair_of_simple_subquotient H Δ hO hp _ hμ).trans
        (pair_of_simple_subquotient H Δ hO hp _ hν).symm
      exact ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩
  · rintro ⟨hχ,hq⟩
    exact Verma.indecomposableLinkage_of_central_and_coset H Δ μ ν hχ hq

/-- Each indecomposable linkage class has a unique antidominant representative. -/
theorem existsUnique_antidominant_linked (lam : H →ₗ[K] K) :
    ∃! ν : H →ₗ[K] K, IndecomposableLinkage H Δ ν lam ∧
      ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
        (ν + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) := by
  obtain ⟨ν,⟨hχ,hq,hs⟩,hu⟩ := Verma.existsUnique_simple_in_joint_fiber H Δ lam
  refine ⟨ν, ⟨(indecomposableLinkage_iff_central_and_coset H Δ ν lam).mpr ⟨hχ,hq⟩,
    (Verma.simple_iff_no_positive_wall H Δ ν).mp hs⟩, ?_⟩
  rintro η ⟨hl,ha⟩
  obtain ⟨hc,hcoset⟩ := (indecomposableLinkage_iff_central_and_coset H Δ η lam).mp hl
  exact hu η ⟨hc,hcoset,(Verma.simple_iff_no_positive_wall H Δ η).mpr ha⟩

end BGG.CategoryO
