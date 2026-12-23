import BGG.Examples.Sl2.TensorCentralFlags
import BGG.Examples.Sl2.TensorString

/-! Isomorphism types of every central component in the example after §3.6. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 2600000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory BGG.ProjectiveClassification
open scoped ModuleCat.Algebra
local notation "VM" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "Pr" => ProjectiveClassification.P H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)
set_option backward.isDefEq.respectTransparency false
local notation "Lₘ" => BGG.Verma.SimpleQuotient H Δ (hiWt)
local notation "Eₘ" => Verma.FiniteSpace m
open BGG.TranslationFunctors BGG.CategoryO
open scoped TensorProduct
local notation "CharZ" => Subalgebra.center ℂ U →ₐ[ℂ] ℂ
local notation "m₀" => VM 0

theorem upper_projective_terms :
    vermaMultiplicity H Δ (Pr (hiWt)).property = Finsupp.single (hiWt) 1 := by
  obtain ⟨e⟩ := projective_verma_iso_cover H Δ (hiWt) (verma_projective_nat m)
  let a : (Pr (hiWt)).obj ≃ₗ[U] BGG.Verma.Space H Δ (hiWt) :=
    ((categoryOInclusion ℂ Algebra H (nPos H Δ)).mapIso e.symm).toLinearEquiv
  let G : VermaFiltration (M := (Pr (hiWt)).obj) H Δ := StandardFiltration.single (hiWt) a
  rw [G.vermaMultiplicity_eq_vector H Δ _]
  change (∑ _ : Fin 1, Finsupp.single (hiWt) (1:ℤ)) = _
  simp

theorem lower_projective_terms :
    vermaMultiplicity H Δ (Pr (loWt)).property =
      Finsupp.single (hiWt) 1 + Finsupp.single (loWt) 1 := by
  obtain ⟨G⟩ := P_has_vermaFiltration H Δ (loWt)
  rw [G.vermaMultiplicity_eq_vector H Δ _]
  ext η
  rw [G.multiplicityVector_apply,BGG.Verma.antidominantIntegral_projective_flag H Δ (loWt)
      (lower_integral m) ((regular_pair m).no_wall H Δ) G, (regular_pair m).fiber]
  by_cases h : η = hiWt
  · subst η
    simp [linked_ne m]
  by_cases h' : η = loWt
  · subst η
    simp [linked_ne m]
  simp [h,h']

/-- A singleton retained string weight gives precisely its Verma module. -/
theorem singleton_component (z : ℂ) (hz : ∃ i, stringWeight m i = w z)
    (hu : ∀ η, cc η = cc (w z) → (∃ i, stringWeight m i = η) → η = w z) :
    Nonempty (tensorComponent m (cc (w z)) ≅ VM (w z)) := by
  obtain ⟨G,hG⟩ := tensorComponent_flag m (cc (w z))
  have ho (η : H →ₗ[ℂ] ℂ) (h : η ≠ w z) : G.multiplicity η = 0 := by
    rw [hG]
    exact ite_eq_right (fun he => h (hu _ he.1 he.2))
  obtain ⟨a⟩ := TranslationVermaFiltration.singletonFlag G (w z)
    ((hG _).trans (ite_eq_left ⟨rfl,hz⟩)) ho
  exact ⟨ObjectProperty.isoMk _ a.toModuleIso⟩

theorem top_component : Nonempty (tensorComponent m (cc (hiWt)) ≅ VM (hiWt)) := by
  apply singleton_component m m (top_in_string m)
  intro η he hη
  rcases (central_fiber m η).mp he with h|h
  · exact h
  · exact (reflected_top_absent m (h ▸ hη)).elim

theorem singular_component (a : ℕ) (ha : m = 2*a+1) :
    Nonempty (tensorComponent m (cc (w (-1))) ≅ VM (w (-1))) := by
  apply singleton_component m (-1) (singular_in_string m a ha)
  intro η he _
  have h := (central_fiber (-1) η).mp he
  rwa [show -(-1 : ℂ)-2 = -1 by norm_num,or_self] at h

/-- Every reflected pair belongs to one indecomposable projective cover. -/
theorem paired_component (k j : ℕ) (hj : 0 < j) (he : m = k + 2*j) :
    Nonempty (tensorComponent m (cc (w k)) ≅ Pr (w (-(k:ℂ)-2))) := by
  let A := tensorComponent m (cc (w k))
  let : Projective A := tensorComponent_projective m _
  have hm : vermaMultiplicity H Δ A.property =
      Finsupp.single (w k) 1 + Finsupp.single (w (-(k:ℂ)-2)) 1 := by
    obtain ⟨hs,ht⟩ := pair_in_string m k j hj he
    ext η
    rw [tensorComponent_character,central_fiber]
    by_cases h : η = w k
    · subst η
      simp [linked_ne k,hs]
    by_cases h' : η = w (-(k:ℂ)-2)
    · subst η
      simp [linked_ne k,ht]
    simp [h,h']
  obtain ⟨a⟩ := projective_equiv_of_two_standard_terms H Δ A _ _ (linked_ne k).symm
    (upper_projective_terms k) (lower_projective_terms k) hm
  exact ⟨ObjectProperty.isoMk _ a.toModuleIso⟩

theorem unrepresented_component (ψ : CharZ) (hn : ¬ ∃ i, cc (stringWeight m i) = ψ) :
    Subsingleton (tensorComponent m ψ).obj := by
  apply subsingleton_of_vermaMultiplicity_eq_zero H Δ
  ext η
  rw [tensorComponent_character,Finsupp.zero_apply]
  apply ite_eq_right
  rintro ⟨he,i,rfl⟩
  exact hn ⟨i,he⟩

theorem component_nontrivial (ψ : CharZ) :
    Nontrivial (tensorComponent m ψ).obj ↔ ∃ i, cc (stringWeight m i) = ψ := by
  constructor
  · intro hn
    by_contra h
    exact (not_subsingleton_iff_nontrivial.mpr hn) (unrepresented_component m ψ h)
  · rintro ⟨i,hi⟩
    apply not_subsingleton_iff_nontrivial.mp
    intro hz
    let A := tensorComponent m ψ
    have he := tensorComponent_character m ψ (stringWeight m i)
    rw [ite_eq_left ⟨hi,i,rfl⟩] at he
    have hx : (⟨formalCharacter H A.obj,A.property.formalCharacter_mem_characterLattice H Δ⟩ :
        characterLattice H Δ) = 0 :=
      Subtype.ext ((A.property.formalCharacter_eq_zero_iff H Δ).mpr hz)
    unfold vermaMultiplicity at he
    rw [hx,map_zero,Finsupp.zero_apply] at he
    exact zero_ne_one he

/-- The central projections constitute the entire internal direct sum.
The preceding isomorphisms identify each nonzero summand. -/
theorem tensorZero_decomposition :
    DirectSum.IsInternal (Center.centralCharacterSpace (K := ℂ) (L := Algebra)
      (M := (tensorZero m).obj)) ∧
    ∀ ψ : CharZ, Nontrivial (tensorComponent m ψ).obj ↔
      cc (hiWt) = ψ ∨ (∃ a : ℕ, m = 2*a+1 ∧ cc (w (-1)) = ψ) ∨
        ∃ k j : ℕ, 0 < j ∧ m = k+2*j ∧ cc (w k) = ψ :=
  ⟨(Center.centralCharacterSpace_finite_decomposition H Δ (tensorZero m).property).1,
    fun ψ => (component_nontrivial m ψ).trans (string_central_iff m ψ)⟩

end BGG.Sl2
