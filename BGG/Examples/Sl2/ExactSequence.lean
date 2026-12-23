import BGG.Examples.Sl2.Quotient
import BGG.Examples.Sl2.FiniteQuotient

noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The singular-vector embedding intertwines every element of the standard matrix Lie algebra. -/
theorem shift_representation (m : ℕ) (x : Algebra) (w : Space) :
    shift m (representation (-(m : ℂ) - 2) x w) =
      representation (m : ℂ) x (shift m w) := by
  have hh := LinearMap.congr_fun (shift_cartan m) w
  have he := LinearMap.congr_fun (shift_raise m) w
  have hf := LinearMap.congr_fun (shift_lower m) w
  simp only [Module.End.mul_apply] at hh he hf
  rw [BGG.Sl2.decompose x]
  simp only [map_add, map_smul, representation_h, representation_e, representation_f,
    LinearMap.add_apply, LinearMap.smul_apply, hh, he, hf]

/-- The embedding of the Verma module of reflected highest weight. -/
def inclusion (m : ℕ) : Delta (-(m : ℂ) - 2) →ₗ[ℂ] Delta (m : ℂ) :=
  (quotientEquiv (m : ℂ)).symm.toLinearMap.comp
    ((shift m).comp (quotientEquiv (-(m : ℂ) - 2)).toLinearMap)

/-- Projection from the actual Verma quotient onto its finite simple quotient model. -/
def projection (m : ℕ) : Delta (m : ℂ) →ₗ[ℂ] FiniteSpace m :=
  (truncate m).comp (quotientEquiv (m : ℂ)).toLinearMap

@[simp] theorem quotientEquiv_inclusion (m : ℕ) (q : Delta (-(m : ℂ) - 2)) :
    quotientEquiv (m : ℂ) (inclusion m q) =
      shift m (quotientEquiv (-(m : ℂ) - 2) q) := by
  simp [inclusion]

@[simp] theorem projection_apply (m : ℕ) (q : Delta (m : ℂ)) :
    projection m q = truncate m (quotientEquiv (m : ℂ) q) := rfl

theorem inclusion_injective (m : ℕ) : Function.Injective (inclusion m) := by
  intro a b hab
  apply (quotientEquiv (-(m : ℂ) - 2)).injective
  apply shift_injective m
  simpa only [quotientEquiv_inclusion] using congrArg (quotientEquiv (m : ℂ)) hab

theorem projection_surjective (m : ℕ) : Function.Surjective (projection m) :=
  (truncate_surjective m).comp (quotientEquiv (m : ℂ)).surjective

/-- Exactness of the rank-one BGG short exact sequence. -/
theorem range_inclusion_eq_ker_projection (m : ℕ) :
    LinearMap.range (inclusion m) = LinearMap.ker (projection m) := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    change truncate m (quotientEquiv (m : ℂ) (inclusion m p)) = 0
    rw [quotientEquiv_inclusion]
    have hm : shift m (quotientEquiv (-(m : ℂ) - 2) p) ∈ LinearMap.range (shift m) :=
      ⟨_, rfl⟩
    rw [← ker_truncate] at hm
    exact hm
  · intro hq
    have hm : quotientEquiv (m : ℂ) q ∈ LinearMap.range (shift m) := by
      rw [← ker_truncate]
      exact hq
    obtain ⟨w, hw⟩ := hm
    refine ⟨(quotientEquiv (-(m : ℂ) - 2)).symm w, ?_⟩
    apply (quotientEquiv (m : ℂ)).injective
    simpa only [quotientEquiv_inclusion, LinearEquiv.apply_symm_apply] using hw

theorem inclusion_ι_smul (m : ℕ) (x : Algebra) (q : Delta (-(m : ℂ) - 2)) :
    inclusion m (ι x • q) = ι x • inclusion m q := by
  apply (quotientEquiv (m : ℂ)).injective
  simp only [quotientEquiv_inclusion, quotientEquiv_ι_smul, shift_representation]

@[simp] theorem inclusion_generator (m : ℕ) :
    inclusion m (generator (-(m : ℂ) - 2)) = monomial (m : ℂ) (m + 1) := by
  apply (quotientEquiv (m : ℂ)).injective
  simp only [quotientEquiv_inclusion, quotientEquiv_generator,
    quotientEquiv_monomial, shift_v, zero_add]

theorem projection_e (m : ℕ) (q : Delta (m : ℂ)) :
    projection m (ι e • q) = finiteRaise m (projection m q) := by
  simp only [projection_apply, quotientEquiv_ι_smul, representation_e, truncate_raise]

theorem projection_f (m : ℕ) (q : Delta (m : ℂ)) :
    projection m (ι f • q) = finiteLower m (projection m q) := by
  simp only [projection_apply, quotientEquiv_ι_smul, representation_f, truncate_lower]

theorem projection_h (m : ℕ) (q : Delta (m : ℂ)) :
    projection m (ι h • q) = finiteCartan m (projection m q) := by
  simp only [projection_apply, quotientEquiv_ι_smul, representation_h, truncate_cartan]

end BGG.Sl2.Verma

#print axioms BGG.Sl2.Verma.range_inclusion_eq_ker_projection
#print axioms BGG.Sl2.Verma.inclusion_ι_smul
