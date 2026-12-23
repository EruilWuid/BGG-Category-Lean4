import BGG.Weight.StabilizerQuotient
import BGG.CategoryO.TranslationReturnCharacter

/-! The character and the multiplicity-one flag of a reverse-translated
Verma module indexed by the actual left cosets of dot stabilizers. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationFiber
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "X" => characterLattice H Δ
local notation "J" => centralCategoryToO H Δ
local notation "ch" => objCharacter H Δ
open TranslationRootCosetFaceSign TranslationExercises
local notation "st" => MulAction.stabilizer (RootPairing.weylGroup (rootSystem H))
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
variable (lam mu : H →ₗ[K] K)
variable (h : Center.IntegralWeight H Δ (mu-lam)) (hr : Center.IntegralWeight H Δ (lam-mu))
local notation "T" => translation H Δ lam mu h
local notation "R" => translation H Δ mu lam hr
local notation "N" => index H Δ lam mu

local notation "Q" => FiberQuot (RootPairing.weylGroup (rootSystem H)) (lam+Center.rho H Δ) (mu+Center.rho H Δ)
local notation "fwt" => fiberWeight (RootPairing.weylGroup (rootSystem H)) (lam+Center.rho H Δ) (mu+Center.rho H Δ)


omit [IsAlgClosed K] in
theorem cosets_finite : Finite (Q) := by
  let := Center.rootAutomorphism_finite (rootSystem H)
  infer_instance

@[instance_reducible] def cosetFintype : Fintype (Q) := by
  let := cosets_finite H Δ lam mu
  exact Fintype.ofFinite _

def cosetWeight (w : W) (z : Q) : Wt := fwt w z - ρ

omit [IsAlgClosed K] in
theorem cosetWeight_mk (w : W) (u : st (mu+ρ)) :
    cosetWeight H Δ lam mu w (u : Q) = dot (w*u.val).val lam := by
  rw [cosetWeight,fiberWeight_mk]
  rfl

omit [IsAlgClosed K] in
theorem cosetWeight_injective (w : W) : Function.Injective (cosetWeight H Δ lam mu w) :=
  fun _ _ he => fiberWeight_injective _ _ _ w (sub_left_inj.mp he)

omit [IsAlgClosed K] in
theorem cosetWeight_range (w : W) (ν : Wt) :
    (∃ z : Q, cosetWeight H Δ lam mu w z = ν) ↔
      ∃ u : st (mu+ρ), dot (w*u.val).val lam = ν := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨u,(cosetWeight_mk H Δ lam mu w u).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,cosetWeight_mk H Δ lam mu w u⟩

include h in
theorem reverse_coset_flag (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    let A := (R).obj (V mu w)
    ∃ (F : VermaFiltration (M:=A.obj) H Δ) (e : Fin F.length ≃ (Q)),
      ∀ i, F.label i = cosetWeight H Δ lam mu w (e i) := by
  obtain ⟨F,f,hl,ht,hi,hf',_⟩ := reverse_labels H Δ lam mu h hr C hf w
  let a := fun i => F.label i + ρ
  have ha : Function.Injective a := fun i j he => hi (add_right_cancel he)
  have he (i : Fin F.length) : a i = f i • (lam+ρ) := by
    rw [show a i = F.label i + ρ from rfl,hl,Center.dotAction,sub_add_cancel]
    rfl
  have hs (t : Wt) : (∃ i, a i = t) ↔ ∃ v : W, v • (mu+ρ) = w • (mu+ρ) ∧ v • (lam+ρ) = t := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,(dot_eq_iff H Δ _ _ _).mp (ht i),(he i).symm⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,hi'⟩ := hf' v ((dot_eq_iff H Δ _ _ _).mpr hv)
      refine ⟨i,?_⟩
      rw [show a i = F.label i + ρ from rfl,hi',Center.dotAction,sub_add_cancel]
      rfl
  obtain ⟨e,he'⟩ := fiberWeight_equiv (W) (lam+ρ) (mu+ρ) w a ha hs
  refine ⟨F,e,fun i => ?_⟩
  rw [cosetWeight,← he']
  exact (add_sub_cancel_right _ _).symm

include h in
theorem reverse_coset_character (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) (w : W) :
    letI := cosetFintype H Δ lam mu
    ch ((J (χ lam)).obj ((R).obj (V mu w))) =
      ∑ z : Q, vermaCharacterBasis H Δ (cosetWeight H Δ lam mu w z) := by
  let := cosetFintype H Δ lam mu
  obtain ⟨F,e,he⟩ := reverse_coset_flag H Δ lam mu h hr C hf w
  have he' : ch ((J (χ lam)).obj ((R).obj (V mu w))) =
      ∑ i : Fin F.length, vermaCharacterBasis H Δ (F.label i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [vermaCharacterBasis_val]
    exact F.verma_character H Δ ((R).obj (V mu w)).property.1
  rw [he']
  exact Fintype.sum_equiv e _ _ (fun i => by rw [he])

end BGG.TranslationFiber
