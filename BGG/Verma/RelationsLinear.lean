import BGG.Verma.Relations

/-!
# Linear descent from relation quotients

A linear map satisfying the relations after arbitrary left multiplication
descends to the cyclic relation quotient, even when its target has no A-action.
-/

namespace BGG
variable {k A I M : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M]
variable (η : I → A × k) (P : A →ₗ[k] M)
  (hP : ∀ (a : A) (i : I), P (a * (η i).1) = (η i).2 • P a)

include hP in
theorem relationIdeal_restrictScalars_le_ker :
    (relationIdeal η).restrictScalars k ≤ LinearMap.ker P := by
  intro x hx
  have hh : ∀ a : A, P (a * x) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro a
      simp only [mul_sub, map_sub, hP]
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, sub_self]
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; simp only [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      intro c
      change P (c * (a * x)) = 0
      rw [← mul_assoc]
      exact hx (c * a)
  simpa only [one_mul, LinearMap.mem_ker] using hh 1

/-- A linear map on A descends if it satisfies each relation in every left context. -/
def RelationQuotient.linearDesc :
    RelationQuotient η →ₗ[k] M :=
  ((relationIdeal η).restrictScalars k).liftQ P
    (relationIdeal_restrictScalars_le_ker η P hP)

@[simp] theorem RelationQuotient.linearDesc_mk (a : A) :
    linearDesc η P hP (Submodule.Quotient.mk a) = P a := rfl

@[simp] theorem RelationQuotient.linearDesc_generator :
    linearDesc η P hP (generator η) = P 1 := rfl

include hP in
/-- A linear descent nonzero on 1 certifies that the quotient generator is nonzero. -/
theorem RelationQuotient.generator_ne_zero_of_linearDesc (h1 : P 1 ≠ 0) :
    generator η ≠ 0 := by
  intro hz
  apply h1
  rw [← linearDesc_generator η P hP, hz, map_zero]

end BGG
