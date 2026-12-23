import BGG.Verma.Indecomposable
import BGG.Verma.SimpleCharacter
import BGG.CategoryO.FiniteWeights

/-! Humphreys §1.2. The top line and simple head of any cyclic highest-weight
module, including all intermediate quotients of the Verma module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.HighestQuotient
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
  {M : Type w} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => Space H Δ lam
local notation "v₀" => generator H Δ lam
local notation "N" => maximalSubmodule H Δ lam
local notation "HW" => HighestWeightQuotient.IsHighestWeight H (nPos H Δ)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

omit [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] in
theorem presentation {v : M} (hv : HW lam v) (hc : Submodule.span U {v} = ⊤) :
    ∃ f : V →ₗ[U] M, Function.Surjective f ∧ f v₀ = v := by
  let f : V →ₗ[U] M := HighestWeightQuotient.lift H (nPos H Δ) lam hv
  have he : f v₀ = v := HighestWeightQuotient.lift_generator _ _ _ _
  refine ⟨f,?_,he⟩
  intro y
  obtain ⟨a,ha⟩ := (Submodule.span_singleton_eq_top_iff U _).mp hc y
  exact ⟨a • v₀,by rw [map_smul,he,ha]⟩

variable [Nontrivial M] (f : Space H Δ lam →ₗ[UniversalEnvelopingAlgebra K L] M)
  (hf : Function.Surjective f)
include hf

omit [Module K M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] in
theorem top_generator_ne_zero : f v₀ ≠ 0 := by
  intro hz
  obtain ⟨y,hy⟩ := exists_ne (0 : M)
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨a,rfl⟩ := RelationQuotient.exists_smul_generator (highestWeightRelations H (nPos H Δ) lam) x
  exact hy (by rw [map_smul]; change _ • f v₀ = 0; rw [hz,smul_zero])

omit [Nontrivial M] in
theorem top_line :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
    (LieModule.weightSpace M lam).toSubmodule = Submodule.span K {f v₀} := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let := Verma.lieRingModule H Δ lam
  let := Verma.lieModule H Δ lam
  let g := (envelopingLinearMapToLie f).restrictLie H
  have h := congrArg LieSubmodule.toSubmodule
    (map_weightSpace_eq_of_surjective (weightSemisimple H Δ lam) g hf lam)
  change Submodule.map g.toLinearMap (LieModule.weightSpace V lam).toSubmodule = _ at h
  rw [highestWeightSpace_eq_span, Submodule.map_span, Set.image_singleton] at h
  exact h.symm

theorem top_rank :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
    finrank K (LieModule.weightSpace M lam) = 1 := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  change finrank K (LieModule.weightSpace M lam).toSubmodule = _
  rw [top_line H Δ lam f hf,finrank_span_singleton (top_generator_ne_zero H Δ lam f hf)]

theorem end_scalar (p : M →ₗ[U] M) : ∃! c : K, p = c • LinearMap.id := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  have hm : p (f v₀) ∈ (LieModule.weightSpace M lam).toSubmodule := by
    refine (LieModule.mem_weightSpace lam _).mpr ?_
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • p (f v₀) = _
    rw [← map_smul,← map_smul,HighestWeightQuotient.cartan_generator]
    exact ((p.comp f).restrictScalars K).map_smul (lam h) v₀
  rw [top_line H Δ lam f hf] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c,?_,?_⟩
  · have he : p.comp f = (c • LinearMap.id : M →ₗ[U] M).comp f :=
      HighestWeightQuotient.hom_ext H (nPos H Δ) lam hc.symm
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := hf x
    exact LinearMap.congr_fun he v
  · intro d hd
    apply smul_left_injective K (top_generator_ne_zero H Δ lam f hf)
    exact (LinearMap.congr_fun hd (f v₀)).symm.trans hc.symm

theorem lower_proper (ν : H →ₗ[K] K) {w : M}
    (hw : HW ν w) (hne : ν ≠ lam) : Submodule.span U {w} ≠ ⊤ := by
  intro hc
  obtain ⟨g,hg,hgv⟩ := presentation H Δ ν hw hc
  have hw0 : w ≠ 0 := hgv ▸ top_generator_ne_zero H Δ ν g hg
  have h₁ := weight_le_highest_of_surjective H Δ lam f hf hw.2 hw0
  have h₂ := weight_le_highest_of_surjective H Δ ν g hg (χ := lam) (v := f v₀)
    (fun h => by
      rw [← map_smul, HighestWeightQuotient.cartan_generator]
      exact (f.restrictScalars K).map_smul (lam h) v₀)
    (top_generator_ne_zero H Δ lam f hf)
  let := rootWeightOrder Δ
  exact hne (le_antisymm h₁ h₂)

omit [Nontrivial M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] in
theorem spanning :
    Submodule.span K (Set.range fun i => f (monomialBasis H Δ lam i)) = ⊤ := by
  let g := f.restrictScalars K
  have he := congrArg (Submodule.map g) (monomialBasis H Δ lam).span_eq
  rw [Submodule.map_span,← Set.range_comp',Submodule.map_top,LinearMap.range_eq_top.mpr
    (show Function.Surjective g from hf)] at he
  exact he

omit [Nontrivial M] [Module K M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] in
theorem further_quotient {P : Type*} [AddCommGroup P] [Module K P] [Module U P]
    [IsScalarTower K U P] [Nontrivial P] (q : M →ₗ[U] P) (hq : Function.Surjective q) :
    q (f v₀) ≠ 0 ∧ HW lam (q (f v₀)) ∧ Submodule.span U {q (f v₀)} = ⊤ := by
  let g := q.comp f
  have hg : Function.Surjective g := hq.comp hf
  refine ⟨top_generator_ne_zero H Δ lam g hg,?_,?_⟩
  · exact (HighestWeightQuotient.homEquiv H (nPos H Δ) lam g).property
  · apply (Submodule.span_singleton_eq_top_iff U _).mpr
    intro x
    obtain ⟨u,rfl⟩ := hg x
    obtain ⟨a,rfl⟩ := RelationQuotient.exists_smul_generator (highestWeightRelations H (nPos H Δ) lam) u
    exact ⟨a,(g.map_smul a v₀).symm⟩

omit [Module K M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

omit [Nontrivial M] in
theorem preimage_proper (P : Submodule U M) (hP : P ≠ ⊤) :
    P.comap f ≤ N := by
  apply proper_le_maximalSubmodule H Δ lam
  intro h
  exact hP (Submodule.comap_injective_of_surjective hf (by simpa only [Submodule.comap_top] using h))

theorem image_maximal :
    IsCoatom ((N).map f) ∧ (∀ P : Submodule U M, P ≠ ⊤ → P ≤ (N).map f) := by
  have hker : f.ker ≤ N := preimage_proper H Δ lam f hf ⊥ bot_ne_top
  have hne : (N).map f ≠ ⊤ := by
    intro h
    have e := congrArg (Submodule.comap f) h
    rw [Submodule.comap_map_eq_self hker, Submodule.comap_top] at e
    exact (maximalSubmodule_isCoatom H Δ lam).ne_top e
  have bound (P : Submodule U M) (hP : P ≠ ⊤) : P ≤ (N).map f := by
    rw [← Submodule.map_comap_eq_of_surjective hf P]
    exact Submodule.map_mono (preimage_proper H Δ lam f hf P hP)
  refine ⟨⟨hne,?_⟩,bound⟩
  intro P hp
  exact by_contra fun h => hp.not_ge (bound _ h)

theorem unique_maximal : ∃! P : Submodule U M, IsCoatom P := by
  obtain ⟨hc,hle⟩ := image_maximal H Δ lam f hf
  exact ⟨_,hc,fun P hp => ((hp.le_iff_eq hc.ne_top).mp (hle P hp.ne_top)).symm⟩

theorem head_equiv : Nonempty ((M ⧸ (N).map f) ≃ₗ[U] SimpleQuotient H Δ lam) := by
  let p := ((N).map f).mkQ.comp f
  have hs : Function.Surjective p := ((N).map f).mkQ_surjective.comp hf
  have hk : p.ker = N := by
    rw [show p.ker = ((N).map f).comap f from by
          ext x; exact (Submodule.Quotient.mk_eq_zero _)]
    exact Submodule.comap_map_eq_self (show f.ker ≤ N from
      preimage_proper H Δ lam f hf ⊥ bot_ne_top)
  exact ⟨(p.quotKerEquivOfSurjective hs).symm.trans (Submodule.quotEquivOfEq _ _ hk)⟩

end BGG.Verma.HighestQuotient
