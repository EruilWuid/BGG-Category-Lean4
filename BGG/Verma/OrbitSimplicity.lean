import BGG.Verma.ShapovalovMatrix
import BGG.CategoryO.CentralVermaChain

/-! Orbit-minimal simplicity and actual nonvanishing of every universal Shapovalov determinant.
The full antidominant criterion and the determinant product formula are not assumed. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule

/-- A dot-orbit-minimal highest weight has a simple actual Verma module.
Minimality only concerns comparable orbit points in the integral root order. -/
theorem simple_of_dot_minimal (μ : H →ₗ[K] K)
    (hmin : ∀ g : (rootSystem H).weylGroup,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
        (Center.dotAction H Δ g μ) μ → Center.dotAction H Δ g μ = μ) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ μ) := by
  apply (maximalSubmodule_eq_bot_iff_simple H Δ μ).mp
  by_contra hQ
  letI := enveloping_isNoetherianRing (K:=K) (L:=L)
  let Q := maximalSubmodule H Δ μ
  letI : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hQ
  obtain ⟨ν,v,hv,hhighest⟩ := ((isInCategoryO H Δ μ).submodule Q).exists_highestWeightVector H Δ
  let f := HighestWeightQuotient.lift H (nPos H Δ) ν hhighest
  let g := Q.subtype.comp f
  have hggen : g (generator H Δ ν) = (v : Space H Δ μ) :=
    congrArg Subtype.val (HighestWeightQuotient.lift_generator H (nPos H Δ) ν hhighest)
  have hgv : g (generator H Δ ν) ≠ 0 := by
    rw [hggen]
    exact fun he => hv (Subtype.ext he)
  have hg : g ≠ 0 := by
    intro he
    exact hgv (by rw [he]; rfl)
  have hc := CategoryO.centralCharacter_eq_of_verma_embedding H Δ g (hom_injective H Δ g hg)
  obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ν μ).mp hc.symm
  have hle := highestWeight_le_of_hom_ne_zero H Δ g hg
  have heq : ν = μ := hw.symm.trans (hmin w (hw.symm ▸ hle))
  have hvweight : (v : Space H Δ μ) ∈ LieModule.weightSpace (Space H Δ μ) μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h:L) • (v : Space H Δ μ) = μ h • (v : Space H Δ μ)
    have he := congrArg Q.subtype (hhighest.2 h)
    simpa only [map_smul, LinearMap.map_smul_of_tower, Submodule.subtype_apply, heq] using he
  have hz := CyclicWeight.proper_weight_eq_zero
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ (highestWeightSpace_eq_span H Δ μ)
    Q (maximalSubmodule_isCoatom H Δ μ).ne_top v.property hvweight
  exact hv (Subtype.ext hz)

/-- The dot orbit of -rho is a singleton, directly from the translated action. -/
@[simp] theorem dotAction_neg_rho (g : (rootSystem H).Aut) :
    Center.dotAction H Δ g (-Center.rho H Δ) = -Center.rho H Δ := by
  simp [Center.dotAction]

/-- In particular M(-rho) is simple, without invoking a general antidominant theorem. -/
theorem neg_rho_isSimple :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ (-Center.rho H Δ)) :=
  simple_of_dot_minimal H Δ _ (fun g _ => dotAction_neg_rho H Δ g)

/-- Each actual universal weight determinant has nonzero evaluation at -rho. -/
theorem shapovalovDeterminant_neg_rho (ν : H →ₗ[K] K) :
    Center.cartanEvaluation H Δ (-Center.rho H Δ) (shapovalovDeterminant H Δ ν) ≠ 0 :=
  (simple_iff_shapovalovDeterminants H Δ _).mp (neg_rho_isSimple H Δ) ν

/-- Nonvanishing in U(h) follows from one genuinely nonvanishing specialization. -/
theorem shapovalovDeterminant_ne_zero (ν : H →ₗ[K] K) : shapovalovDeterminant H Δ ν ≠ 0 := by
  intro hz
  have h := shapovalovDeterminant_neg_rho H Δ ν
  rw [hz, map_zero] at h
  exact h rfl

end BGG.Verma

