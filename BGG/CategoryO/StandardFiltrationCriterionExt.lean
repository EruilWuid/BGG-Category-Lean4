import BGG.CategoryO.SimpleHeadWeights
import BGG.CategoryO.StandardFiltrationDualExt
import BGG.CategoryO.SimpleSelfExt
import BGG.Verma.MaximalHom
import BGG.CategoryO.DualityCharacter

/-! Weight bounds and covariant finite-length Ext induction for the converse criterion. -/
noncomputable section
namespace BGG.StandardFiltrationCriterion
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {M : Type u} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- A predicate holds at every actual nonzero weight of a module. -/
def WeightsSatisfy (p : (H →ₗ[K] K) → Prop) : Prop :=
  ∀ (ν : H →ₗ[K] K) (v : M), v ≠ 0 →
    (∀ h : H, UniversalEnvelopingAlgebra.ι K (h : L) • v = ν h • v) → p ν

/-- Actual weight bounds pass to submodules. -/
theorem weightsSatisfy_submodule (p : (H →ₗ[K] K) → Prop)
    (hp : WeightsSatisfy (M := M) H p)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    WeightsSatisfy (M := Q) H p := by
  intro ν v hv hw
  apply hp ν v.val
  · intro he
    exact hv (Subtype.ext he)
  · intro h
    exact congrArg Subtype.val (hw h)

/-- Semisimplicity of the Cartan action makes actual weight bounds pass to quotients. -/
theorem weightsSatisfy_quotient (p : (H →ₗ[K] K) → Prop)
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hp : WeightsSatisfy (M := M) H p)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    WeightsSatisfy (M := M ⧸ Q) H p := by
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M ⧸ Q)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := M ⧸ Q)
  intro ν v hv hw
  have hvw : v ∈ LieModule.weightSpace (M ⧸ Q) ν :=
    (LieModule.mem_weightSpace _ _).mpr hw
  obtain ⟨x, hx, hxq⟩ := exists_weight_preimage hM.2.1
    ((envelopingLinearMapToLie Q.mkQ).restrictLie H) Q.mkQ_surjective ν hvw
  apply hp ν x
  · intro he
    apply hv
    rw [← hxq, he, map_zero]
  · exact (LieModule.mem_weightSpace _ _).mp hx

/-- Every actual weight of the maximal proper Verma submodule is strictly below
its highest weight. Neither composition factors nor an Ext criterion are assumed. -/
theorem maximal_weights_strict (μ : H →ₗ[K] K) :
    WeightsSatisfy (M := Verma.maximalSubmodule H Δ μ) H
      (fun ν => WeightLE (k := K)
        (fun a : Δ.support => (rootSystem H).root a) ν μ ∧ ν ≠ μ) := by
  letI := Verma.lieRingModule H Δ μ
  letI := Verma.lieModule H Δ μ
  intro ν v hv hw
  have hv0 : (v : Verma.Space H Δ μ) ≠ 0 := fun he => hv (Subtype.ext he)
  have hw' : v.val ∈ LieModule.weightSpace (Verma.Space H Δ μ) ν := by
    apply (LieModule.mem_weightSpace _ _).mpr
    intro h
    exact congrArg Subtype.val (hw h)
  refine ⟨Verma.weight_le_highest H Δ μ hw' hv0, ?_⟩
  intro he
  subst ν
  exact hv0 (CyclicWeight.proper_weight_eq_zero
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (Verma.highestWeightSpace_eq_span H Δ μ) (Verma.maximalSubmodule H Δ μ)
    (Verma.maximalSubmodule_isCoatom H Δ μ).ne_top v.property hw')

/-- Bundle an actual category-O module while retaining its actual underlying module. -/
@[reducible] def criterionObj (hM : IsInCategoryO K L H (nPos H Δ) M) :
    CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) M,
    CategoryODuality.property_of_membership H (nPos H Δ) hM⟩

local instance criterionExt_noetherian :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- The actual inclusion-quotient sequence of a submodule in category O. -/
@[reducible] def submoduleSequence (hM : IsInCategoryO K L H (nPos H Δ) M)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  ShortComplex.mk
    (ObjectProperty.homMk (ModuleCat.ofHom Q.subtype) :
      criterionObj H Δ (hM.submodule Q) ⟶ criterionObj H Δ hM)
    (ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ) :
      criterionObj H Δ hM ⟶ criterionObj H Δ (hM.quotient Q)) (by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        ext x
        exact (Submodule.Quotient.mk_eq_zero Q).mpr x.property)

/-- The inclusion-quotient sequence is genuinely short exact in the native category. -/
theorem submoduleSequence_shortExact (hM : IsInCategoryO K L H (nPos H Δ) M)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M) :
    (submoduleSequence H Δ hM Q).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (categoryOInclusion K L H (nPos H Δ))
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact Q.subtype Q.mkQ
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero Q).mp hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero Q).mpr y.property
  · exact Q.subtype_injective
  · exact Q.mkQ_surjective

/-- The label of an actual simple quotient satisfies any bound on all its weights. -/
theorem weight_predicate_of_simple_equiv (p : (H →ₗ[K] K) → Prop)
    (hp : WeightsSatisfy (M := M) H p) (ν : H →ₗ[K] K)
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν) : p ν := by
  apply hp ν (e.symm (Verma.simpleGenerator H Δ ν))
  · intro he
    apply Verma.simpleGenerator_ne_zero H Δ ν
    have h := congrArg e he
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using h
  · intro h
    rw [← map_smul, Verma.simpleGenerator_weight]
    exact (e.symm.toLinearMap.restrictScalars K).map_smul _ _

/-- Bundling preserves bounds despite the canonical scalar-restriction instance. -/
theorem weightsSatisfy_criterionObj (p : (H →ₗ[K] K) → Prop)
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hp : WeightsSatisfy (M := M) H p) :
    WeightsSatisfy (M := (criterionObj H Δ hM).obj) H p := by
  intro ν v hv hw
  apply hp ν v hv
  intro h
  -- The active compatible scalar instance is already the original one here.
  -- No algebra-map transport is required for this statement.
  -- Keeping the equation unchanged avoids a second scalar-action elaboration.
  exact hw h

/-- Equal characters transfer actual weight bounds between native objects of O. -/
theorem weightsSatisfy_of_character_eq
    (A B : CategoryO.{u,u,u} K L H (nPos H Δ))
    (he : formalCharacter H A.obj = formalCharacter H B.obj)
    (p : (H →ₗ[K] K) → Prop) (hp : WeightsSatisfy (M := B.obj) H p) :
    WeightsSatisfy (M := A.obj) H p := by
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := A.obj)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := A.obj)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := B.obj)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := B.obj)
  intro ν v hv hw
  letI := A.property.weightSpace_finite H Δ ν
  letI := B.property.weightSpace_finite H Δ ν
  have hvw : v ∈ LieModule.weightSpace A.obj ν := (LieModule.mem_weightSpace _ _).mpr hw
  have hpos : 0 < Module.finrank K (LieModule.weightSpace A.obj ν) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hvw⟩, fun hz => hv (congrArg Subtype.val hz)⟩
  have hdim : Module.finrank K (LieModule.weightSpace A.obj ν) =
      Module.finrank K (LieModule.weightSpace B.obj ν) := by
    have hcast : (Module.finrank K (LieModule.weightSpace A.obj ν) : ℤ) =
        (Module.finrank K (LieModule.weightSpace B.obj ν) : ℤ) := congrFun he ν
    exact_mod_cast hcast
  rw [hdim] at hpos
  obtain ⟨w, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact hp ν w.val (fun hz => hw0 (Subtype.ext hz))
    ((LieModule.mem_weightSpace _ _).mp w.property)

/-- Actual native duality preserves every predicate on occurring weights. -/
theorem weightsSatisfy_dual (τ : LieAntiInvolution K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h)
    (A : CategoryO.{u,u,u} K L H (nPos H Δ))
    (p : (H →ₗ[K] K) → Prop) (hp : WeightsSatisfy (M := A.obj) H p) :
    WeightsSatisfy (M := (CategoryODuality.obj H Δ τ hτ A).obj) H p :=
  weightsSatisfy_of_character_eq H Δ _ A
    (CategoryODuality.formalCharacter_obj H Δ τ hτ A) p hp

/-- The target after the dual Verma in the dualized simple-head sequence has
only strictly lower weights. It is the actual dual of the maximal Verma submodule. -/
theorem dual_maximal_weights_strict (τ : LieAntiInvolution K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h) (μ : H →ₗ[K] K) :
    WeightsSatisfy
      (M := (CategoryODuality.obj H Δ τ hτ (SimpleSelfExt.maximalObj H Δ μ)).obj) H
      (fun ν => WeightLE (k := K)
        (fun a : Δ.support => (rootSystem H).root a) ν μ ∧ ν ≠ μ) := by
  apply weightsSatisfy_dual H Δ τ hτ (SimpleSelfExt.maximalObj H Δ μ)
  exact weightsSatisfy_criterionObj H Δ _
    ((Verma.isInCategoryO H Δ μ).submodule (Verma.maximalSubmodule H Δ μ))
    (maximal_weights_strict H Δ μ)
/-- The native dual of a simple highest-weight object is actually isomorphic to it. -/
noncomputable def simpleDualIso (τ : LieAntiInvolution K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h) (μ : H →ₗ[K] K) :
    CategoryODuality.obj H Δ τ hτ (NativeVermaExtensions.simpleObj H Δ μ) ≅
      NativeVermaExtensions.simpleObj H Δ μ := by
  letI := Verma.simpleLieRingModule H Δ μ
  letI := Verma.simpleLieModule H Δ μ
  letI := τ.dualLieRingModule (M := Verma.SimpleQuotient H Δ μ)
  letI := τ.dualLieModule (M := Verma.SimpleQuotient H Δ μ)
  letI := τ.weightDualEnvelopingModule (M := Verma.SimpleQuotient H Δ μ)
    H (adjoint_weightSemisimple H)
  let e := Classical.choice (Verma.simpleQuotient_dual_equiv H Δ τ hτ μ)
  exact ObjectProperty.isoMk _ e.toModuleIso
section Ext
variable [HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))]

/-- Vanishing on simple targets satisfying a weight predicate propagates to all
actual finite-length targets whose weights satisfy that predicate. -/
theorem target_ext_subsingleton_of_weight_predicate
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ)
    (p : (H →ₗ[K] K) → Prop)
    (hsimple : ∀ ν, p ν → Subsingleton (Ext X (NativeVermaExtensions.simpleObj H Δ ν) n))
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hp : WeightsSatisfy (M := M) H p) :
    Subsingleton (Ext X (criterionObj H Δ hM) n) := by
  have aux : ∀ {Y : Type u} [AddCommGroup Y] [Module (UniversalEnvelopingAlgebra K L) Y],
      IsFiniteLength (UniversalEnvelopingAlgebra K L) Y →
      ∀ [Module K Y] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y]
        [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y],
      ∀ hY : IsInCategoryO K L H (nPos H Δ) Y,
        WeightsSatisfy (M := Y) H p →
        Subsingleton (Ext X (criterionObj H Δ hY) n) := by
    intro Y _ _ hY
    induction hY with
    | of_subsingleton =>
      intro _ _ _ hY hpY
      apply StandardFiltration.target_ext_subsingleton_of_id_eq_zero
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      exact Subsingleton.elim _ _
    | @of_simple_quotient Y _ _ Q _ hQ ih =>
      intro _ _ _ hY hpY
      letI := ih (hY.submodule Q) (weightsSatisfy_submodule H p hpY Q)
      obtain ⟨ν, ⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
      have hpQ := weightsSatisfy_quotient H Δ p hY hpY Q
      have hν := weight_predicate_of_simple_equiv H Δ p hpQ ν e
      letI := hsimple ν hν
      let iso : criterionObj H Δ (hY.quotient Q) ≅ NativeVermaExtensions.simpleObj H Δ ν :=
        ObjectProperty.isoMk _ e.toModuleIso
      letI : Subsingleton (Ext X (criterionObj H Δ (hY.quotient Q)) n) :=
        StandardFiltration.target_ext_subsingleton_of_iso X iso.symm n
      exact StandardFiltration.target_ext_subsingleton_of_ends X
        (submoduleSequence_shortExact H Δ hY Q) n
  exact aux (hM.isFiniteLength H Δ) hM hp

/-- Hom vanishing on the last target and Ext-one vanishing on the middle target
force Ext-one vanishing on the first target of an actual short exact sequence. -/
theorem target_ext_one_of_middle_and_hom
    (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    [Subsingleton (X ⟶ S.X₃)] [Subsingleton (Ext X S.X₂ 1)] :
    Subsingleton (Ext X S.X₁ 1) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ X hS e (Subsingleton.elim _ _) rfl
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X S.X₃).2 z
  rw [Subsingleton.elim g 0, Ext.mk₀_zero, Ext.zero_comp] at hz
  exact hz.symm

/-- Under vanishing against every dual Verma, excluding strictly lower simple
heads forces Ext-one vanishing against simple targets below the head cutoff. -/
theorem ext_one_simple_of_lower_head_exclusion
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (lam : H →ₗ[K] K)
    (hhead : ∀ ν, WeightLE (k := K)
      (fun a : Δ.support => (rootSystem H).root a) ν lam → ν ≠ lam →
      ∀ g : X.obj →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν, g = 0)
    (hExt : ∀ ν, Subsingleton (Ext X (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1))
    (μ : H →ₗ[K] K)
    (hμ : WeightLE (k := K) (fun a : Δ.support => (rootSystem H).root a) μ lam) :
    Subsingleton (Ext X (NativeVermaExtensions.simpleObj H Δ μ) 1) := by
  let D := (CategoryODuality.equivalence H Δ τ hτ).functor
  let S := SimpleSelfExt.simpleQuotientSequence H Δ μ
  let T := S.op.map D
  have hT : T.ShortExact := (SimpleSelfExt.simpleQuotientSequence_shortExact H Δ μ).op.map_of_exact D
  letI : Subsingleton (Ext X T.X₂ 1) := hExt μ
  have hhom (f : X ⟶ T.X₃) : f = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply hom_eq_zero_of_simple_head_exclusion H Δ T.X₃.property
    intro ν hv
    obtain ⟨v, hv0, hvw⟩ := hv
    have hn := dual_maximal_weights_strict H Δ τ hτ μ ν v hv0 hvw
    apply hhead ν (weightLE_trans hn.1 hμ)
    intro he
    have hlamμ : WeightLE (k := K)
        (fun a : Δ.support => (rootSystem H).root a) lam μ := he ▸ hn.1
    have hμlam := weightLE_antisymm Δ.linearIndepOn_root hμ hlamμ
    exact hn.2 (he.trans hμlam.symm)
  letI : Subsingleton (X ⟶ T.X₃) := ⟨fun f g => (hhom f).trans (hhom g).symm⟩
  have hzero : Subsingleton (Ext X T.X₁ 1) := target_ext_one_of_middle_and_hom H Δ X hT
  letI : Subsingleton (Ext X (CategoryODuality.obj H Δ τ hτ
      (NativeVermaExtensions.simpleObj H Δ μ)) 1) := hzero
  exact StandardFiltration.target_ext_subsingleton_of_iso X
    (simpleDualIso H Δ τ hτ μ) 1

/-- A vanishing Ext-one obstruction lifts actual morphisms along the last map. -/
theorem hom_lift_of_target_ext_one
    (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    {S : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ))} (hS : S.ShortExact)
    [Subsingleton (Ext X S.X₁ 1)] (f : X ⟶ S.X₃) :
    ∃ g : X ⟶ S.X₂, g ≫ S.g = f := by
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ f) rfl
    (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X S.X₂).2 z
  refine ⟨g, (Ext.mk₀_bijective X S.X₃).1 ?_⟩
  simpa only [Ext.mk₀_comp_mk₀] using hz

/-- The converse criterion's key existence step: a nonzero object orthogonal in
Ext-one to every dual Verma admits an actual epimorphism onto a Verma module. -/
theorem exists_verma_quotient_of_ext_one_vanish
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) [Nontrivial X.obj]
    (hExt : ∀ ν, Subsingleton (Ext X (HighestWeightDuality.dualVermaObj H Δ τ hτ ν) 1)) :
    ∃ μ : H →ₗ[K] K, ∃ f : X ⟶ CategoryO.vermaObject H Δ μ,
      Function.Surjective f.hom := by
  obtain ⟨μ, ⟨f, hf⟩, hhead⟩ := exists_minimal_simple_head H Δ X.property
  let p : (H →ₗ[K] K) → Prop := fun ν => WeightLE (k := K)
    (fun a : Δ.support => (rootSystem H).root a) ν μ ∧ ν ≠ μ
  have hsimp (ν : H →ₗ[K] K) (hν : p ν) :
      Subsingleton (Ext X (NativeVermaExtensions.simpleObj H Δ ν) 1) :=
    ext_one_simple_of_lower_head_exclusion H Δ τ hτ X μ hhead hExt ν hν.1
  let hN := (Verma.isInCategoryO H Δ μ).submodule (Verma.maximalSubmodule H Δ μ)
  letI : Subsingleton (Ext X (SimpleSelfExt.maximalObj H Δ μ) 1) :=
    target_ext_subsingleton_of_weight_predicate H Δ X 1 p hsimp hN
      (maximal_weights_strict H Δ μ)
  let f₀ : X ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom f)
  obtain ⟨g, hg⟩ := hom_lift_of_target_ext_one H Δ X
    (SimpleSelfExt.simpleQuotientSequence_shortExact H Δ μ) f₀
  refine ⟨μ, g, ?_⟩
  apply LinearMap.range_eq_top.mp
  by_contra hn
  have hr := Verma.proper_le_maximalSubmodule H Δ μ g.hom.hom.range hn
  obtain ⟨x, hx⟩ := hf (Verma.simpleGenerator H Δ μ)
  have hz : (Verma.maximalSubmodule H Δ μ).mkQ (g.hom.hom x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hr (LinearMap.mem_range_self g.hom.hom x))
  have he := congrArg (fun t : X ⟶ NativeVermaExtensions.simpleObj H Δ μ => t.hom.hom x) hg
  change (Verma.maximalSubmodule H Δ μ).mkQ (g.hom.hom x) = f x at he
  rw [hz, hx] at he
  exact Verma.simpleGenerator_ne_zero H Δ μ he.symm
end Ext
end BGG.StandardFiltrationCriterion





