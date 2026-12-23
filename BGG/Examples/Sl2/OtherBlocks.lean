import BGG.Examples.Sl2.RegularBlock

/-! The fixed central fibre and nonintegral rank-one central fibres (§3.12). -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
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
set_option backward.isDefEq.respectTransparency false

/-- A negative integral shifted pairing would make the reflected label a natural number. -/
theorem shifted_dominant_of_no_reflected_nat (z : ℂ) (hz : ∀ n : ℕ, -z-2 ≠ (n:ℂ)) :
    BGG.Verma.ShiftedDominant H Δ (w z) := by
  intro a ha k hk he
  rw [pos_eq_alpha a ha,coroot_alpha,LinearMap.add_apply,diagonalWeight_h,rho_h] at he
  apply hz (-k-1).toNat
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_one,Int.cast_neg,← he]
  ring

theorem simple_projective (z : ℂ) (hz : ∀ n : ℕ, z ≠ (n:ℂ))
    (hr : ∀ n : ℕ, -z-2 ≠ (n:ℂ)) : Projective (S (w z)) := by
  let := Verma.delta_isSimple_of_not_nat z hz
  let : IsSimpleModule U (BGG.Verma.Space H Δ (w z)) := IsSimpleModule.congr (vermaComparison z)
  let q := (BGG.Verma.maximalSubmodule H Δ (w z)).mkQ
  have hn : q ≠ 0 := fun he =>
    BGG.Verma.simpleGenerator_ne_zero H Δ (w z) (LinearMap.congr_fun he (BGG.Verma.generator H Δ (w z)))
  let a : VM (w z) ≅ S (w z) := ObjectProperty.isoMk _ (LinearEquiv.ofBijective q
    ⟨LinearMap.injective_of_ne_zero hn,(BGG.Verma.maximalSubmodule H Δ (w z)).mkQ_surjective⟩).toModuleIso
  exact Projective.of_iso a ((CategoryO.verma_projective_iff_shiftedDominant H Δ (w z)).mpr
    (shifted_dominant_of_no_reflected_nat z hr))

theorem projective_quotient_iso (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))
    (hx : ModuleIndecomposable U X.obj) (z : ℂ)
    (p : X ⟶ S (w z)) (hp : Function.Surjective p.hom.hom) (h : Projective (S (w z))) :
    Nonempty (X ≅ S (w z)) := by
  let : Nontrivial (S (w z)).obj := (BGG.Verma.simpleQuotient_isSimple H Δ (w z)).nontrivial
  obtain ⟨l,hl⟩ := TwoWeight.section_of_projective (X := X) h p.hom.hom hp
  exact TwoWeight.iso_of_equiv (TwoWeight.equiv_of_retract hx l p.hom.hom hl)

theorem other_indecomposables (z : ℂ) (hz : ∀ n : ℕ, z ≠ (n:ℂ))
    (hr : ∀ n : ℕ, -z-2 ≠ (n:ℂ))
    (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc (w z)) X.obj)
    (hx : ModuleIndecomposable U X.obj) :
    Nonempty (X ≅ S (w z)) ∨ Nonempty (X ≅ S (w (-z-2))) := by
  let : Nontrivial X.obj := hx.1
  obtain ⟨η,f,hf,hη⟩ := TwoWeight.simple_quotient_in_fiber H Δ X (w z) hc
  rcases (central_fiber z η).mp hη with rfl|rfl
  · exact Or.inl (projective_quotient_iso X hx z f hf (simple_projective z hz hr))
  · have h' : ∀ n : ℕ, -(-z-2)-2 ≠ (n:ℂ) := by rwa [show -(-z-2)-2 = z by ring]
    exact Or.inr (projective_quotient_iso X hx (-z-2) f hf (simple_projective _ hr h'))

theorem singular_indecomposable (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc (w (-1))) X.obj)
    (hx : ModuleIndecomposable U X.obj) : Nonempty (X ≅ S (w (-1))) := by
  have hn : ∀ n : ℕ, (-1:ℂ) ≠ (n:ℂ) := by
    intro n he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : -(-1:ℂ)-2 = -1 := by norm_num
  have hh := other_indecomposables (-1) hn (he.symm ▸ hn) X hc hx
  rwa [he,or_self] at hh

theorem nonintegral_indecomposable (z : ℂ) (hz : ∀ n : ℤ, z ≠ (n:ℂ))
    (X : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc (w z)) X.obj)
    (hx : ModuleIndecomposable U X.obj) :
    Nonempty (X ≅ S (w z)) ∨ Nonempty (X ≅ S (w (-z-2))) := by
  apply other_indecomposables z _ _ X hc hx
  · intro n
    simpa using hz n
  · intro n he
    apply hz (-(n:ℤ)-2)
    rw [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,← he]
    ring

end BGG.Sl2
