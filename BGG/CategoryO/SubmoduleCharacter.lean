import BGG.CategoryO.Character

/-! The actual weight character of an enveloping submodule as an intersection weight space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Swapping two actual submodule memberships identifies the weight part of a submodule. -/
def submoduleWeightEquiv (Q : Submodule (UniversalEnvelopingAlgebra K L) M) (χ : H →ₗ[K] K) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
    LieModule.weightSpace Q χ ≃ₗ[K]
      ((Q.restrictScalars K).comap (LieModule.weightSpace M χ).toSubmodule.subtype) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  exact {
  toFun x := ⟨⟨x.val.val, by
    change (x.val.val : M) ∈ LieModule.weightSpace M χ
    rw [LieModule.mem_weightSpace]
    intro h
    exact congrArg Subtype.val ((LieModule.mem_weightSpace χ x.val).mp x.property h)⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,by
    rw [LieModule.mem_weightSpace]
    intro h
    apply Subtype.ext
    exact ((LieModule.mem_weightSpace χ x.val.val).mp x.val.property) h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

/-- The submodule character coefficient is the dimension of its actual intersection with a weight space. -/
theorem formalCharacter_submodule_weightSpace (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
    (χ : H →ₗ[K] K) :
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
    formalCharacter H Q χ =
      (Module.finrank K ((Q.restrictScalars K).comap (LieModule.weightSpace M χ).toSubmodule.subtype) : ℤ) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  change (Module.finrank K (LieModule.weightSpace Q χ) : ℤ) = _
  exact_mod_cast (submoduleWeightEquiv H Q χ).finrank_eq

end BGG
