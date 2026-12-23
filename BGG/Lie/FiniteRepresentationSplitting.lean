import BGG.Lie.FiniteRepresentationSemisimple
import BGG.Lie.ChevalleyExistence
import BGG.Weight.RestrictedDualSimple
import BGG.CategoryO.RestrictedDualClosure
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.RootSystem.BaseExists

noncomputable section
namespace BGG.FiniteRepresentation
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module.Finite K M]

/-- A finite nonzero module has a weight with no simple-root successor. -/
lemma exists_top_weight [Nontrivial M] :
    ∃ μ : H →ₗ[K] K, (LieModule.weightSpace M μ).toSubmodule ≠ ⊥ ∧
      ∀ i : Δ.support,
        (LieModule.weightSpace M (μ + (rootSystem H).root i)).toSubmodule = ⊥ := by
  classical
  let α := fun i : Δ.support => (rootSystem H).root i
  let := weightOrder α Δ.linearIndepOn_root
  let W : Set (H →ₗ[K] K) := {χ | (LieModule.weightSpace M χ).toSubmodule ≠ ⊥}
  have hfinite : W.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (weightSpaces_iSupIndep K H M)
  obtain ⟨χ,v,hv,hv0⟩ := (weightSemisimple (M := M) H).exists_nonzero_weightVector
  have hn : W.Nonempty := ⟨χ, (LieModule.weightSpace M χ).toSubmodule.ne_bot_iff.mpr ⟨v,hv,hv0⟩⟩
  obtain ⟨μ,hμ,hmax⟩ := hfinite.exists_maximal hn
  refine ⟨μ,hμ,fun i => ?_⟩
  by_contra he
  have hle : μ ≤ μ + α i := weightLE_add_simpleRoot α μ i
  have heq : μ + α i = μ := le_antisymm (hmax he hle) hle
  exact Δ.linearIndepOn_root.ne_zero i.property (add_left_cancel (heq.trans (add_zero μ).symm))

/-- An entire top weight space is killed by the positive nilpotent algebra. -/
lemma top_weight_killed (μ : H →ₗ[K] K)
    (htop : ∀ i : Δ.support,
      (LieModule.weightSpace M (μ + (rootSystem H).root i)).toSubmodule = ⊥)
    {v : M} (hv : v ∈ LieModule.weightSpace M μ) (x : nPos H Δ) : ⁅(x : L),v⁆ = 0 := by
  let b := generatorBasis H Δ
  apply lie_eq_zero_of_mem_lieSpan_generators b.e v _ x.property
  intro i
  have he (h : H) : ⁅(h : L),b.e i⁆ = (rootSystem H).root i h • b.e i := by
    simpa only [b, generatorBasis_baseSupp, LieSubalgebra.coe_bracket_of_module] using
      (b.baseSupp_apply_smul_e i h).symm
  have hm := lie_mem_weightSpace_of_root H ((rootSystem H).root i) μ (b.e i) he hv
  change ⁅b.e i,v⁆ ∈ (LieModule.weightSpace M (μ + (rootSystem H).root i)).toSubmodule at hm
  rw [htop i] at hm
  exact hm

variable (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

include hτ
/-- Chevalley transpose introduces no additional Cartan weights. -/
lemma dual_weight_eq_bot (μ : H →ₗ[K] K)
    (hm : (LieModule.weightSpace M μ).toSubmodule = ⊥) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    (LieModule.weightSpace (Module.Dual K M) μ).toSubmodule = ⊥ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  apply le_antisymm _ bot_le
  intro φ hφ
  have he := τ.weightDualExtension_restriction H hτ (weightSemisimple (M := M) H) μ φ hφ
  have hz : (LieModule.weightSpace M μ).toSubmodule.subtype.dualMap φ = 0 := by
    ext x
    have hx : x.val = 0 := by
      have hx := x.property
      change x.val ∈ (LieModule.weightSpace M μ).toSubmodule at hx
      have hh := congrArg (fun S : Submodule K M => x.val ∈ S) hm
      exact (Eq.mp hh hx)
    simp [LinearMap.dualMap_apply, hx]
  rw [hz, map_zero] at he
  exact he.symm

/-- In finite dimension the full Chevalley dual of a simple module is simple. -/
lemma fullDual_isSimple
    (hS : letI := envelopingModule (LieModule.toEnd K L M)
      IsSimpleModule (UniversalEnvelopingAlgebra K L) M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := envelopingModule (LieModule.toEnd K L (Module.Dual K M))
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Module.Dual K M) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M := M) H (adjoint_weightSemisimple H)
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K M))
  have hs := τ.weightDual_isSimpleModule H (adjoint_weightSemisimple H) hτ
    (weightSemisimple (M := M) H) hS
  let f := lieHomEnvelopingMap W.incl
  have hf : Function.Bijective f := by
    refine ⟨Subtype.val_injective, fun φ => ⟨⟨φ,?_⟩,rfl⟩⟩
    change φ ∈ ordinaryWeightPart (V := Module.Dual K M) H
    change φ ∈ ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace (Module.Dual K M) χ).toSubmodule
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (weightSemisimple (M := Module.Dual K M) H)]
    trivial
  exact (f.isSimpleModule_iff_of_bijective hf).mp hs


section Complement
variable {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K V]
  [Module.Finite K V]

omit hτ in
/-- A stable space of dual functionals restricting isomorphically to a submodule gives a complement. -/
lemma exists_complement_of_dual_iso (S : Submodule (UniversalEnvelopingAlgebra K L) V) :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := V)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := V)
    letI := τ.dualLieRingModule (M := V)
    letI := τ.dualLieModule (M := V)
    letI := envelopingModule (LieModule.toEnd K L (Module.Dual K V))
    letI := envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K V))
    ∀ T : Submodule (UniversalEnvelopingAlgebra K L) (Module.Dual K V),
      ∀ e : T ≃ₗ[K] Module.Dual K S,
        (∀ (φ : T) (v : S), e φ v = φ.val v.val) →
        ∃ P : Submodule (UniversalEnvelopingAlgebra K L) V, IsCompl S P := by
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := V)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := V)
  letI := τ.dualLieRingModule (M := V)
  letI := τ.dualLieModule (M := V)
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K V))
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K V))
  intro T e he
  letI : Module.Finite K S := Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
  let s : Module.Dual K S →ₗ[K] Module.Dual K V :=
    (T.subtype.restrictScalars K).comp e.symm.toLinearMap
  let r : V →ₗ[K] S := (Module.evalEquiv K S).symm.toLinearMap.comp
    (s.dualMap.comp (Module.Dual.eval K V))
  have hr (m : V) (φ : Module.Dual K S) : φ (r m) = s φ m := by
    exact Module.apply_evalEquiv_symm_apply K S φ _
  have hs (φ : T) : s (e φ) = φ.val := by
    change (e.symm (e φ)).val = φ.val
    rw [e.symm_apply_apply]
  let P₀ : LieSubmodule K L V := {
    carrier := {m | ∀ φ : T, φ.val m = 0}
    zero_mem' := by intro φ; exact map_zero _
    add_mem' := by intro m n hm hn φ; simp only [map_add, hm φ, hn φ, add_zero]
    smul_mem' := by intro c m hm φ; simp only [map_smul, hm φ, smul_zero]
    lie_mem := by
      intro x m hm φ
      have hh := T.smul_mem (UniversalEnvelopingAlgebra.ι K (τ.toLinearMap x)) φ.property
      change (envelopingModule _).smul _ _ ∈ T at hh
      rw [envelopingModule_ι_smul] at hh
      have hz := hm ⟨⁅τ.toLinearMap x,φ.val⁆,hh⟩
      change ⁅τ.toLinearMap x,φ.val⁆ m = 0 at hz
      rw [τ.dual_lie_apply,τ.involutive] at hz
      exact hz }
  let P := lieSubmoduleToEnveloping P₀
  refine ⟨P,?_⟩
  constructor
  · rw [disjoint_iff_inf_le]
    intro m hm
    change m = 0
    have hzero : (⟨m,hm.1⟩ : S) = 0 := by
      apply Module.eval_apply_injective K
      ext φ
      simp only [Module.Dual.eval_apply, map_zero]
      obtain ⟨ψ,rfl⟩ := e.surjective φ
      exact (he ψ ⟨m,hm.1⟩).trans (hm.2 ψ)
    exact congrArg Subtype.val hzero
  · rw [codisjoint_iff_le_sup]
    intro m _
    apply Submodule.mem_sup.mpr
    refine ⟨(r m).val,(r m).property,m-(r m).val,?_,add_sub_cancel _ _⟩
    intro φ
    rw [map_sub]
    have hh := hr m (e φ)
    rw [he,hs] at hh
    exact sub_eq_zero.mpr hh.symm


include H Δ in
omit hτ in
/-- Every nonzero finite-dimensional module has a simple direct summand. -/
lemma exists_simple_complement [Nontrivial V] :
    ∃ S P : Submodule (UniversalEnvelopingAlgebra K L) V,
      IsSimpleModule (UniversalEnvelopingAlgebra K L) S ∧ IsCompl S P := by
  classical
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := V)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := V)
  obtain ⟨μ,hμ,htop⟩ := exists_top_weight H Δ (M := V)
  obtain ⟨v,hv,hv0⟩ := (LieModule.weightSpace V μ).toSubmodule.ne_bot_iff.mp hμ
  have hvhighest : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v :=
    ⟨top_weight_killed H Δ μ htop hv, (LieModule.mem_weightSpace μ v).mp hv⟩
  let f := HighestWeightQuotient.lift H (nPos H Δ) μ hvhighest
  have hfv : f (Verma.generator H Δ μ) = v := HighestWeightQuotient.lift_generator _ _ _ _
  let S := f.range
  letI : Module.Finite K S := Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective
  let vS : S := f.rangeRestrict (Verma.generator H Δ μ)
  have hvS : vS ≠ 0 := fun hz => hv0 (hfv.symm.trans (congrArg Subtype.val hz))
  letI : Nontrivial S := ⟨⟨vS,0,hvS⟩⟩
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) S :=
    isSimple_of_verma_surjective H Δ μ f.rangeRestrict f.surjective_rangeRestrict
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := S)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := S)
  have hvSw : vS ∈ LieModule.weightSpace S μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    apply Subtype.ext
    change UniversalEnvelopingAlgebra.ι K (h : L) • f (Verma.generator H Δ μ) = μ h • f (Verma.generator H Δ μ)
    rw [hfv]
    exact (LieModule.mem_weightSpace μ v).mp hv h
  let τ := Chevalley.rootAntiInvolution H Δ
  have hτ : ∀ h : H, τ.toLinearMap h = h := Chevalley.rootAntiInvolution_cartan H Δ
  letI := τ.dualLieRingModule (M := V)
  letI := τ.dualLieModule (M := V)
  letI := τ.dualLieRingModule (M := S)
  letI := τ.dualLieModule (M := S)
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K V))
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K V))
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L (Module.Dual K V))).symm
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K S))
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K S))
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L (Module.Dual K S))).symm
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) (Module.Dual K S) :=
    fullDual_isSimple H τ hτ (by rw [envelopingModule_roundtrip]; infer_instance)
  obtain ⟨ψ₀,hψ₀⟩ := Module.Projective.exists_dual_ne_zero K hvS
  let ψ := weightDualExtension (weightSemisimple (M := S) H) μ
    ((LieModule.weightSpace S μ).toSubmodule.subtype.dualMap ψ₀)
  have hψ : ψ ∈ LieModule.weightSpace (Module.Dual K S) μ :=
    τ.weightDualExtension_mem H hτ (weightSemisimple (M := S) H) μ _
  have hψ0 : ψ ≠ 0 := by
    intro hz
    have hh := congrArg (fun φ : Module.Dual K S => φ vS) hz
    have hsame := weightProjection_same (weightSemisimple (M := S) H) μ ⟨vS,hvSw⟩
    change ψ₀ (weightProjection (weightSemisimple (M := S) H) μ vS).val = 0 at hh
    rw [hsame] at hh
    exact hψ₀ hh
  let qL := τ.transposeMap (envelopingLinearMapToLie S.subtype)
  let q := lieHomEnvelopingMap qL
  have hq : Function.Surjective qL :=
    LinearMap.dualMap_surjective_of_injective (f := S.subtype.restrictScalars K) S.subtype_injective
  obtain ⟨φ,hφ,hqφ⟩ := exists_weight_preimage (weightSemisimple (M := Module.Dual K V) H)
    (qL.restrictLie H) hq μ hψ
  have hφ0 : φ ≠ 0 := by intro hz; apply hψ0; rw [← hqφ,hz,map_zero]
  have hdualTop (i : Δ.support) :
      (LieModule.weightSpace (Module.Dual K V) (μ + (rootSystem H).root i)).toSubmodule = ⊥ :=
    dual_weight_eq_bot H τ hτ _ (htop i)
  have hφhighest : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ φ := by
    constructor
    · intro x
      change (envelopingModule _).smul _ _ = 0
      rw [envelopingModule_ι_smul]
      exact top_weight_killed H Δ μ hdualTop hφ x
    · intro h
      change (envelopingModule _).smul _ _ = _
      rw [envelopingModule_ι_smul]
      exact (LieModule.mem_weightSpace μ φ).mp hφ h
  let g := HighestWeightQuotient.lift H (nPos H Δ) μ hφhighest
  have hgv : g (Verma.generator H Δ μ) = φ := HighestWeightQuotient.lift_generator _ _ _ _
  let T := g.range
  letI : Module.Finite K T := Module.Finite.of_injective (T.subtype.restrictScalars K) T.subtype_injective
  have ht0 : g.rangeRestrict (Verma.generator H Δ μ) ≠ 0 :=
    fun hz => hφ0 (hgv.symm.trans (congrArg Subtype.val hz))
  letI : Nontrivial T := ⟨⟨_,0,ht0⟩⟩
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) T :=
    isSimple_of_verma_surjective H Δ μ g.rangeRestrict g.surjective_rangeRestrict
  let qt := q.comp T.subtype
  have hqt : qt ≠ 0 := by
    intro hz
    have hh := LinearMap.congr_fun hz (g.rangeRestrict (Verma.generator H Δ μ))
    change qL (g (Verma.generator H Δ μ)) = 0 at hh
    rw [hgv] at hh
    exact hψ0 (hqφ.symm.trans hh)
  let e := LinearEquiv.ofBijective qt ⟨LinearMap.injective_of_ne_zero hqt,LinearMap.surjective_of_ne_zero hqt⟩
  obtain ⟨P,hP⟩ := exists_complement_of_dual_iso τ S T (e.restrictScalars K) (fun _ _ => rfl)
  exact ⟨S,P,inferInstance,hP⟩


include H Δ in
omit hτ in
/-- Weyl complete reducibility for every finite-dimensional enveloping-algebra module. -/
theorem isSemisimpleModule : IsSemisimpleModule (UniversalEnvelopingAlgebra K L) V := by
  classical
  induction hn : Module.finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · letI := hV
      exact (isSemisimpleModule_iff _ _).mpr Subsingleton.instComplementedLattice
    letI := hV
    obtain ⟨S,P,hS,hSP⟩ := exists_simple_complement H Δ (V := V)
    letI := hS
    letI : Module.Finite K P := Module.Finite.of_injective (P.subtype.restrictScalars K) P.subtype_injective
    have hP : P ≠ ⊤ := by
      intro he
      have hh := hSP.disjoint
      rw [he, disjoint_top] at hh
      exact (Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K L) S)) hh
    have hPK : P.restrictScalars K ≠ ⊤ := by
      intro he
      apply hP
      ext v
      change v ∈ P.restrictScalars K ↔ v ∈ (⊤ : Submodule (UniversalEnvelopingAlgebra K L) V)
      rw [he]
      simp
    have hdim : Module.finrank K P < n := by
      rw [← hn]
      exact Submodule.finrank_lt hPK
    have hsemiP := ih (Module.finrank K P) hdim (V := P) rfl
    have hsemi := IsSemisimpleModule.sup (inferInstance : IsSemisimpleModule (UniversalEnvelopingAlgebra K L) S) hsemiP
    rw [hSP.sup_eq_top] at hsemi
    exact (Submodule.topEquiv.isSemisimpleModule_iff).mp hsemi


omit hτ in
/-- Weyl complete reducibility, with Cartan and root base chosen by proved existence theorems. -/
theorem isSemisimpleModule_of_finite :
    IsSemisimpleModule (UniversalEnvelopingAlgebra K L) V := by
  obtain ⟨x,hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  letI := hx
  obtain ⟨Δ⟩ := (rootSystem (LieSubalgebra.engel K x)).nonempty_base
  exact isSemisimpleModule (LieSubalgebra.engel K x) Δ

end Complement

omit hτ in
/-- Complete reducibility for a finite Lie module, under its induced enveloping action. -/
theorem enveloping_isSemisimpleModule :
    letI := envelopingModule (LieModule.toEnd K L M)
    IsSemisimpleModule (UniversalEnvelopingAlgebra K L) M := by
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L M)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L M)).symm
  exact isSemisimpleModule_of_finite (V := M)

end BGG.FiniteRepresentation

