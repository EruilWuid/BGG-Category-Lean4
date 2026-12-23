import BGG.Verma.AntidominantIntegralFlag
import BGG.CategoryO.ProjectiveMultiplicity
import BGG.CategoryO.StandardFiltrationCharacter
import BGG.Weight.DotBruhat

/-! Endomorphism dimensions of integral antidominant projective covers. -/

noncomputable section

namespace BGG.AntidominantEndomorphism

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO BGG.Verma BGG.Weight
open scoped Classical ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K)

local notation "P" => ProjectiveClassification.P H Δ lam

/-- The central fiber is the set of distinct labels in the Weyl dot orbit. -/
abbrev CentralOrbit := {μ : H →ₗ[K] K // Center.centralCharacter H Δ μ = Center.centralCharacter H Δ lam}

variable (hl : Center.IntegralWeight H Δ lam)
  (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
    (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))

include hl ha in
private theorem label_central (F : VermaFiltration (M := (P).obj) H Δ) (i : Fin F.length) :
    Center.centralCharacter H Δ (F.label i) = Center.centralCharacter H Δ lam := by
  have : Nonempty {j : Fin F.length // F.label j = F.label i} := ⟨⟨i,rfl⟩⟩
  have hpos : 0 < F.multiplicity (F.label i) := Nat.card_pos
  rw [antidominantIntegral_projective_flag H Δ lam hl ha] at hpos
  split_ifs at hpos with hc
  · exact hc
  · omega

/-- Each section of any actual flag identifies with a unique central orbit label. -/
def flagIndexEquiv (F : VermaFiltration (M := (P).obj) H Δ) : Fin F.length ≃ CentralOrbit H Δ lam := by
  let f : Fin F.length → CentralOrbit H Δ lam := fun i => ⟨F.label i, label_central H Δ lam hl ha F i⟩
  have hone (μ : CentralOrbit H Δ lam) : ∃! i : Fin F.length, F.label i = μ.val := by
    have hm : Nat.card {i : Fin F.length // F.label i = μ.val} = 1 := by
      change F.multiplicity μ.val = 1
      exact (antidominantIntegral_projective_flag H Δ lam hl ha F μ.val).trans (if_pos μ.property)
    obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hm
    exact ⟨i.val, i.property, fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    obtain ⟨k, hk, huniq⟩ := hone (f i)
    exact (huniq i rfl).trans (huniq j (congrArg Subtype.val hij).symm).symm
  · intro μ
    obtain ⟨i, hi, _⟩ := hone μ
    exact ⟨i, Subtype.ext hi⟩

include hl ha in
/-- The endomorphism dimension is the number of distinct orbit labels, also for singular weights. -/
theorem finrank_end_eq_card_orbit : finrank K (P ⟶ P) = Nat.card (CentralOrbit H Δ lam) := by
  obtain ⟨F⟩ := ProjectiveClassification.P_has_vermaFiltration H Δ lam
  have hsum : (⟨formalCharacter H (P).obj, (P).property.formalCharacter_mem_characterLattice H Δ⟩ :
      characterLattice H Δ) = ∑ i : Fin F.length, vermaCharacterBasis H Δ (F.label i) := by
    apply Subtype.ext
    change formalCharacter H (P).obj = (characterLattice H Δ).subtype _
    rw [map_sum]
    simpa only [Submodule.subtype_apply, vermaCharacterBasis_val] using F.verma_character H Δ (P).property
  have hval (i : Fin F.length) : (simpleCharacterBasis H Δ).coord lam (vermaCharacterBasis H Δ (F.label i)) = 1 := by
    let μ := F.label i
    let hμ := Verma.isInCategoryO H Δ μ
    have he : vermaCharacterBasis H Δ μ =
        (⟨formalCharacter H (Space H Δ μ), hμ.formalCharacter_mem_characterLattice H Δ⟩ :
          characterLattice H Δ) := Subtype.ext (vermaCharacterBasis_val H Δ μ)
    change (simpleCharacterBasis H Δ).coord lam (vermaCharacterBasis H Δ μ) = 1
    rw [he]
    change characterMultiplicity H Δ hμ lam = 1
    obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp
      (label_central H Δ lam hl ha F i)
    let c := fun ν : H →ₗ[K] K => characterMultiplicity H Δ (Verma.isInCategoryO H Δ ν) lam
    change c μ = 1
    rw [← hw]
    exact antidominantIntegral_multiplicity_eq_one H Δ lam hl ha w
  have hcoeff := congrArg ((simpleCharacterBasis H Δ).coord lam) hsum
  rw [map_sum] at hcoeff
  change characterMultiplicity H Δ (P).property lam = _ at hcoeff
  simp_rw [hval] at hcoeff
  have hc : characterMultiplicity H Δ (P).property lam = (F.length : ℤ) := by simpa using hcoeff
  have he : (finrank K (P ⟶ P) : ℤ) = (F.length : ℤ) :=
    (ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ lam P).trans hc
  have he' : finrank K (P ⟶ P) = F.length := by exact_mod_cast he
  rw [he', ← Nat.card_fin F.length, Nat.card_congr (flagIndexEquiv H Δ lam hl ha F)]

/-- Humphreys 4.10 exercise: in the regular case the dimension is the order of the Weyl group. -/
theorem finrank_end_regular (hr : RegularAntidominantIntegral H Δ lam) :
    finrank K (P ⟶ P) = Nat.card (rootSystem H).weylGroup := by
  have ha (a : H.root) (hp : Δ.IsPos a) (n : ℕ) (hn : 0 < n) :
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) := by
    obtain ⟨m,hm,he⟩ := hr.positive_coroot H Δ a hp
    rw [he]
    intro e
    have : -(m : ℤ) = (n : ℤ) := by exact_mod_cast e
    omega
  let f : (rootSystem H).weylGroup → CentralOrbit H Δ lam := fun w =>
    ⟨Center.dotAction H Δ w.val lam, AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)⟩
  let e := Equiv.ofBijective f ⟨fun _ _ h => weylDot_injective H Δ hr (congrArg Subtype.val h), fun μ => by
    obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ.val lam).mp μ.property
    exact ⟨w, Subtype.ext hw⟩⟩
  exact (finrank_end_eq_card_orbit H Δ lam (hr.integral H Δ) ha).trans (Nat.card_congr e).symm

end BGG.AntidominantEndomorphism
