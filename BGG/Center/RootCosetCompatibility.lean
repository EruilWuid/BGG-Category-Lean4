import BGG.Center.RootCosetBlocks

noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
private theorem independent_pair_inf {R V : Type*} {A B : Type u} [Ring R] [AddCommGroup V] [Module R V]
    {f : A → Submodule R V} {g : B → Submodule R V} (hf : iSupIndep f) (hg : iSupIndep g) :
    iSupIndep (fun p : A × B => f p.1 ⊓ g p.2) := by
  let T : Bool → Type _ := fun b => if b then B else A
  let F : (b : Bool) → T b → Submodule R V := fun b => match b with | false => f | true => g
  have hF : ∀ b, iSupIndep (F b) := by intro b; cases b; exact hf; exact hg
  let enc : A × B → ((b : Bool) → T b) := fun p b => match b with | false => p.1 | true => p.2
  have hi : Function.Injective enc := by
    intro p r h
    exact Prod.ext (congrFun h false) (congrFun h true)
  have hh := (iSupIndep.iInf F hF).comp hi
  simpa only [iInf_bool_eq, F, enc, Function.comp_def, inf_comm] using hh
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Generalized central characters restrict exactly to every invariant submodule. -/
theorem centralCharacterSpace_comap_subtype (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    centralCharacterSpace (M:=Q) χ = (centralCharacterSpace (M:=M) χ).comap Q.subtype := by
  ext v
  rw [mem_centralCharacterSpace, Submodule.mem_comap, mem_centralCharacterSpace]
  have hp (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (n : ℕ) :
      (((centralAction (M:=Q) z - algebraMap K (Module.End K Q) (χ z)) ^ n) v : M) =
      ((centralAction (M:=M) z - algebraMap K (Module.End K M) (χ z)) ^ n) (v : M) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply]
      change z.val • (((centralAction (M:=Q) z - algebraMap K (Module.End K Q) (χ z)) ^ n) v : M) -
        χ z • (((centralAction (M:=Q) z - algebraMap K (Module.End K Q) (χ z)) ^ n) v : M) = _
      rw [ih]
      rfl
  constructor
  · intro h z
    obtain ⟨n,hn⟩ := h z
    exact ⟨n, (hp z n).symm.trans (congrArg Subtype.val hn)⟩
  · intro h z
    obtain ⟨n,hn⟩ := h z
    exact ⟨n, Subtype.ext ((hp z n).trans hn)⟩
 theorem centralCharacterSpace_map_subtype (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    (centralCharacterSpace (M:=Q) χ).map Q.subtype = centralCharacterSpace (M:=M) χ ⊓ Q := by
  rw [centralCharacterSpace_comap_subtype, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]

variable (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The simultaneous root-coset and generalized-central-character component. -/
def rootCentralComponent (p : RootCoset H ×
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)) :
    Submodule (UniversalEnvelopingAlgebra K L) M :=
  rootCosetSubmodule H p.1 ⊓ centralCharacterSpace p.2

 theorem rootCentralComponent_iSup_right (hO : IsInCategoryO K L H (nPos H Δ) M)
    (q : RootCoset H) : ⨆ χ, rootCentralComponent (M:=M) H (q,χ) = rootCosetSubmodule H q := by
  have ht := centralCharacterSpace_iSup_eq_top H Δ (rootCosetSubmodule_isInCategoryO H Δ hO q)
  have hm := congrArg (Submodule.map (rootCosetSubmodule (M:=M) H q).subtype) ht
  simpa only [Submodule.map_iSup, centralCharacterSpace_map_subtype, Submodule.map_top,
    Submodule.range_subtype, rootCentralComponent, inf_comm] using hm

 theorem rootCentralComponent_iSup_eq_top (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ⨆ p, rootCentralComponent (M:=M) H p = ⊤ := by
  rw [iSup_prod]
  simp_rw [rootCentralComponent_iSup_right H Δ hO]
  exact rootCosetSubmodule_iSup_eq_top H hO.2.1

 theorem rootCentralComponent_independent : iSupIndep (rootCentralComponent (M:=M) H) := by
  exact independent_pair_inf (rootCosetSubmodule_independent H) centralCharacterSpace_independent
 theorem rootCentralComponent_finite_decomposition (hO : IsInCategoryO K L H (nPos H Δ) M) :
    letI := Classical.decEq (RootCoset H × (Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K))
    DirectSum.IsInternal (rootCentralComponent (M:=M) H) ∧
      {p | rootCentralComponent (M:=M) H p ≠ ⊥}.Finite ∧
      ∀ p, IsInCategoryO K L H (nPos H Δ) (rootCentralComponent (M:=M) H p) := by
  letI := Classical.decEq (RootCoset H × (Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K))
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  let : Module.Finite (UniversalEnvelopingAlgebra K L) M := hO.1
  let : WellFoundedGT (Submodule (UniversalEnvelopingAlgebra K L) M) := IsNoetherian.wf inferInstance
  exact ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (rootCentralComponent_independent H) (rootCentralComponent_iSup_eq_top H Δ hO),
    WellFoundedGT.finite_ne_bot_of_iSupIndep (rootCentralComponent_independent H),
    fun p => hO.submodule _⟩

end BGG.Center




