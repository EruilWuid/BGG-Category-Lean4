import BGG.CategoryO.TranslationDeepFacet

/-! Two compatible antidominant targets on the same single wall belong
to the same relative facet. The proof uses the actual dot stabilizer. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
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

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

local notation "Φ" => rootSystem H
local notation "cr" => RootPairing.coroot (rootSystem H)
local notation "dom" => DominantIntegral H Δ
local notation "rep" => TranslationFunctors.representative H Δ
local notation "B" => Weight.RationalIntegralSubsystem.base H Δ
local notation "G" => generatorBasis H Δ

open TranslationRootCosetSingleWall Jantzen.Deformation
local notation "anti" => ShiftedAntidominant H Δ
local notation "reg" => ShiftedRegularAntidominant H Δ
local notation "Λ" => FiniteCharacter.integralLattice H Δ
local notation "idx" => RootPairing.weylGroupToPerm (rootSystem H)


omit [IsAlgClosed K] in
theorem compatible_root (x y : Wt) (h : compat (y-x)) (a : H.root)
    (hi : IntegralRoot H (x+ρ) a) : IntegralRoot H (y+ρ) a := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨z,hz⟩ := Verma.integralWeight_coroot H Δ (y-x) h a
  exact ⟨u+z,by rw [show y+ρ = (x+ρ)+(y-x) by abel,LinearMap.add_apply,hu,hz,Int.cast_add]⟩

omit [IsAlgClosed K] in
theorem anti_negative (x : Wt) (hx : anti x) (a : H.root)
    (hi : IntegralRoot H (x+ρ) a) (ha : ¬ Δ.IsPos a) :
    ∃ n : ℕ, (x+ρ) (cr a) = (n:K) := by
  obtain ⟨z,hz⟩ := hi
  have h : 0 ≤ z := by
    by_contra! hn
    let := (Φ).indexNeg
    apply hx (-a) ((RootPairing.Base.IsPos.neg_iff_not Δ a).mpr ha) (-z).toNat (by omega)
    have he : cr (-a) = -cr a := by
      change cr ((Φ).reflectionPerm a a) = _
      rw [RootPairing.coroot_reflectionPerm,(Φ).coreflection_apply_self]
    rw [he,map_neg,hz,← Int.cast_neg]
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -z)).symm
  exact ⟨z.toNat,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg h).symm)⟩

theorem anti_face (x y : Wt) (hx : anti x) (hy : anti y) (h : compat (y-x))
    (he : ∀ a : H.root, (x+ρ) (cr a) = 0 → (y+ρ) (cr a) = 0) :
    ∃ D : (system H (x+ρ)).Base, InFace H Δ x y D := by
  obtain ⟨D,hD⟩ := exists_opposite_base H Δ x
  have hn (a : D.support) := hD a.val (D.isPos_of_mem_support a.property)
  exact ⟨D,fun a => anti_negative H Δ x hx _ a.val.property (hn a),
    fun a => anti_negative H Δ y hy _ (compatible_root H Δ x y h _ a.val.property) (hn a),
    fun a => he _⟩

theorem shared_zero (lam mu ν : Wt) (h : compat (mu-lam))
    (D : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu D)
    (i : D.support) (hi : (mu+ρ) (cr i.val.val) = 0)
    (hu : ∀ j : D.support, (mu+ρ) (cr j.val.val) = 0 → j=i)
    (hi' : (ν+ρ) (cr i.val.val) = 0) (a : H.root)
    (ha : (mu+ρ) (cr a) = 0) : (ν+ρ) (cr a) = 0 := by
  have hint := compatible_root H Δ mu lam (rev lam mu h) a ⟨0,by rw [ha,Int.cast_zero]⟩
  let g : rootCosetStabilizer H (lam+ρ) :=
    ⟨RootPairing.Equiv.reflection (Φ) a,integralReflection_mem_rootCosetStabilizer H _ a hint⟩
  have ht (x : Wt) : dot g.val x = x - (x+ρ) (cr a) • (Φ).root a :=
    Verma.rootDotWeight_eq H Δ a x
  have hg : dot g.val mu = dot (1:rootCosetStabilizer H (lam+ρ)).val mu := by
    rw [ht,ha,zero_smul,sub_zero,Subgroup.coe_one,Center.dotAction_one]
  have he : dot g.val ν = ν := by
    obtain e|e := (fiber_iff H Δ lam mu h D hf i hi hu 1 g).mp hg
    · rw [e,Subgroup.coe_one,Center.dotAction_one]
    · rw [e,paired_target H Δ lam ν D i hi',Subgroup.coe_one,Center.dotAction_one]
  rw [ht,sub_eq_self] at he
  exact (smul_eq_zero.mp he).resolve_right ((Φ).ne_zero a)

end BGG.TranslationComposition
