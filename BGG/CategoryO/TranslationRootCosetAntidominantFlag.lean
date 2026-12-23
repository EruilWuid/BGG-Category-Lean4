import BGG.CategoryO.TranslationRootCosetAntidominantMultiplicity
import BGG.Weight.RationalWeylChambers
import BGG.CategoryO.BGGReciprocity

/-! Regularizing arbitrary antidominant weights and computing their Verma and flag multiplicities. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO
open Weight Weight.RationalIntegralSubsystem TranslationRootCosetFacet
open Weight.RationalWeylChambers Verma.FiniteSimpleRationalNorm
open TranslationRootCosetUpperClosure TranslationVermaFiltration TranslationFunctors
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "ρ" => Center.rho H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- A strictly positive rational weight can be scaled to an actual strictly positive ambient integral weight. -/
theorem exists_positive_integral_shift :
    ∃ η : H →ₗ[K] K, Center.IntegralWeight H Δ η ∧
      ∀ a : H.root, Δ.IsPos a → ∃ n : ℕ, 0<n ∧ η ((Φ).coroot a) = (n:K) := by
  let P := rationalPairing H
  let B := Weight.RationalRootBaseTransport.base (Φ) Δ
  obtain ⟨x,hx⟩ := exists_strictly_positive P B
  obtain ⟨D,hD,hΔ⟩ := exists_integral_scale (fun i : Δ.support => P.coroot' i x)
  let η := (D:K) • x.val
  have hint : Center.IntegralWeight H Δ η := by
    intro i
    obtain ⟨z,hz⟩ := hΔ i
    have he := congrArg (algebraMap ℚ K) hz
    rw [map_mul,map_natCast,map_intCast,cast_coroot] at he
    have hc : (Φ).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    rw [hc] at he
    exact ⟨z,he⟩
  refine ⟨η,hint,?_⟩
  intro a ha
  obtain ⟨z,hz⟩ := Verma.integralWeight_coroot H Δ η hint a
  have hq : (D:ℚ)*P.coroot' a x = (z:ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [map_mul,map_natCast,map_intCast,cast_coroot]
    exact hz
  have hp : 0 < (D:ℚ)*P.coroot' a x :=
    mul_pos (Nat.cast_pos.mpr hD) (hx a ((Weight.RationalRootBaseTransport.isPos_iff (Φ) Δ a).mpr ha))
  rw [hq] at hp
  have hzpos : 0<z := by exact_mod_cast hp
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm)⟩

/-- Subtracting a strictly positive integral shift gives a regular antidominant source,
whose integral chamber has the original antidominant target in its closure. -/
theorem exists_regular_antidominant_source (lam : H →ₗ[K] K)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      (lam+ρ) ((Φ).coroot a) ≠ (n:K)) :
    ∃ (l : H →ₗ[K] K) (_ : Center.IntegralWeight H Δ (lam-l))
      (C : (system H (l+ρ)).Base),
      InFace H Δ l lam C ∧
      (∀ j : C.support, ∃ n : ℕ, 0<n ∧ (l+ρ) ((Φ).coroot j.val.val) = (n:K)) ∧
      ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → (l+ρ) ((Φ).coroot a) ≠ (n:K) := by
  obtain ⟨η,hη,hpos⟩ := exists_positive_integral_shift H Δ
  let l := lam-η
  have shift : lam+ρ = (l+ρ)+η := by dsimp only [l]; abel
  let P := system H (l+ρ)
  letI : Fintype {a : H.root // IntegralRoot H (l+ρ) a} := Fintype.ofFinite _
  let B := Weight.RationalIntegralSubsystem.base H Δ (l+ρ)
  let w := RootWords.longest P B
  let C := B.map w.val
  have hC (i : C.support) : ¬ Δ.IsPos i.val.val := by
    let r := i.val
    have hi : r ∈ B.support.image w.val.indexEquiv :=
      (congrArg (fun T : Finset _ => r ∈ T) (B.support_map_eq w.val)).mp i.property
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    have hn : ¬ B.IsPos (P.weylGroupToPerm w j) := fun hp =>
      ((RootWords.sign_of_max_length P B w (RootWords.length_longest P B) j).mp hp)
        (B.isPos_of_mem_support hj)
    have hh : P.weylGroupToPerm w j = i.val := he
    rw [hh] at hn
    intro hp
    exact hn ((Weight.RationalRootBaseTransport.isPos_iff (integralRootPairing H (l+ρ))
        (integralAmbientBase H Δ (l+ρ)) i.val).mpr
      ((integralAmbientBase_isPos_iff H Δ (l+ρ) i.val).mpr hp))
  have hvals (i : C.support) :
      (∃ n : ℕ, 0<n ∧ (l+ρ) ((Φ).coroot i.val.val) = (n:K)) ∧
      (∃ m : ℕ, (lam+ρ) ((Φ).coroot i.val.val) = (m:K)) := by
    let a := i.val.val
    letI := (Φ).indexNeg
    have ha' := (RootPairing.Base.IsPos.neg_iff_not Δ a).mpr (hC i)
    obtain ⟨k,hk,hkval⟩ := hpos (-a) ha'
    have hneg : (Φ).coroot (-a) = -(Φ).coroot a := by
      change (Φ).coroot ((Φ).reflectionPerm a a) = _
      rw [RootPairing.coroot_reflectionPerm,(Φ).coreflection_apply_self]
    have hηval : η ((Φ).coroot a) = -(k:K) := by
      rw [hneg,map_neg] at hkval
      exact neg_eq_iff_eq_neg.mp hkval
    obtain ⟨z,hz⟩ := i.val.property
    let m := z-(k:ℤ)
    have hmval : (lam+ρ) ((Φ).coroot a) = (m:K) := by
      rw [shift,LinearMap.add_apply,show (l+ρ) ((Φ).coroot a) = (z:K) from hz,hηval]
      simp [m,Int.cast_sub,sub_eq_add_neg]
    have hm0 : 0 ≤ m := by
      by_contra! hn
      have hh : 0 < -m := by omega
      have hnegval : (lam+ρ) ((Φ).coroot (-a)) = (((-m).toNat : ℕ):K) := by
        rw [hneg,map_neg,hmval]
        exact_mod_cast (Int.toNat_of_nonneg hh.le).symm
      exact ha (-a) ha' (-m).toNat (by omega) hnegval
    have hz0 : 0<z := by dsimp only [m] at hm0; omega
    exact ⟨⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg hz0.le).symm)⟩,
      ⟨m.toNat,hmval.trans (by exact_mod_cast (Int.toNat_of_nonneg hm0).symm)⟩⟩
  have hcomp : Center.IntegralWeight H Δ (lam-l) := by
    have he : lam-l=η := by dsimp only [l]; abel
    exact he.symm ▸ hη
  have hreg (i : C.support) := (hvals i).1
  refine ⟨l,hcomp,C,⟨?_,fun i => (hvals i).2,?_⟩,hreg,?_⟩
  · intro i
    obtain ⟨n,_,hval⟩ := hreg i
    exact ⟨n,hval⟩
  · intro i hi
    obtain ⟨n,hn,hval⟩ := hreg i
    exact False.elim ((Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (hval.symm.trans hi))
  · intro a hpa n hn hval
    obtain ⟨k,hk,hηa⟩ := hpos a hpa
    apply ha a hpa (n+k) (by omega)
    rw [shift,LinearMap.add_apply,hval,hηa,Nat.cast_add]

/-- The antidominant simple has composition multiplicity one in every Verma of its
actual joint block, without regularity or integrality of the highest weight. -/
theorem antidominant_multiplicity_one (B : (rationalPairing H).Base) (lam : H →ₗ[K] K)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      (lam+ρ) ((Φ).coroot a) ≠ (n:K))
    (g : rootCosetStabilizer H (lam+ρ)) :
    characterMultiplicity H Δ
      (Verma.isInCategoryO H Δ (Center.dotAction H Δ g.val lam)) lam = 1 := by
  obtain ⟨l,h,C,hF,hreg,hl⟩ := exists_regular_antidominant_source H Δ lam ha
  have hG : rootCosetStabilizer H (l+ρ) = rootCosetStabilizer H (lam+ρ) := by
    rw [rootCosetStabilizer_add_rho H Δ,rootCosetStabilizer_add_rho H Δ,
      rootCosetStabilizer_eq_of_compatible H Δ l lam h]
  let v : rootCosetStabilizer H (l+ρ) := ⟨g.val,hG.symm ▸ g.property⟩
  let w := label H Δ l v
  let χ := Center.centralCharacter H Δ l
  let ψ := Center.centralCharacter H Δ lam
  let X := blockVerma H Δ χ (Center.dotAction H Δ v.val l)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w l))
  let T := translation H Δ l lam h
  let Y := blockVerma H Δ ψ (Center.dotAction H Δ v.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  have hm := multiplicity_preserved H Δ l lam B h C hF (1 : rootCosetStabilizer H (l+ρ))
    (unit_upperWalls H Δ l lam hl) X
  change characterMultiplicity H Δ X.property.1 (Center.dotAction H Δ 1 l) =
    characterMultiplicity H Δ (T.obj X).property.1 (Center.dotAction H Δ 1 lam) at hm
  rw [Center.dotAction_one,Center.dotAction_one] at hm
  have h1 := regular_antidominant_multiplicity_one H Δ l B C hreg hl v
  have hT := hm.symm.trans h1
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ B l lam h C hF w
  let d := (centralCategoryInclusion H Δ ψ).mapIso e
  have he := congrArg (fun a => a lam)
    (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (T.obj X).property.1 Y.property.1 d.toLinearEquiv)
  exact he.symm.trans hT

/-- BGG reciprocity gives the multiplicity-one standard flag of every actual
antidominant projective, including singular and nonintegral highest weights. -/
theorem antidominant_projective_flag (B : (rationalPairing H).Base) (lam μ : H →ₗ[K] K)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n →
      (lam+ρ) ((Φ).coroot a) ≠ (n:K))
    (F : VermaFiltration (M := (ProjectiveClassification.P H Δ lam).obj) H Δ) :
    F.multiplicity μ = if ∃ g : rootCosetStabilizer H (lam+ρ),
      Center.dotAction H Δ g.val lam = μ then 1 else 0 := by
  rw [Reciprocity.bgg_reciprocity_nat H Δ lam μ F]
  by_cases he : ∃ g : rootCosetStabilizer H (lam+ρ), Center.dotAction H Δ g.val lam = μ
  · rw [if_pos he]
    obtain ⟨g,rfl⟩ := he
    have hm := antidominant_multiplicity_one H Δ B lam ha g
    change (characterMultiplicity H Δ (Verma.isInCategoryO H Δ (Center.dotAction H Δ g.val lam)) lam).toNat = 1
    rw [hm]
    rfl
  · rw [if_neg he]
    let hO := Verma.isInCategoryO H Δ μ
    have hm : characterMultiplicity H Δ hO lam = 0 := by
      have hnn := characterMultiplicity_nonneg H Δ hO lam
      by_contra hne
      have hp : 0 < characterMultiplicity H Δ hO lam := by omega
      have hχ := (Verma.centralCharacter_eq_of_characterMultiplicity_pos H Δ μ lam hp).symm
      have hlink := Verma.strongLinkage_of_characterMultiplicity_pos H Δ μ lam hp
      have hq := Verma.coset_eq_of_weightLE H Δ (Verma.strongLinkage_weightLE H Δ hlink)
      obtain ⟨g,hg,hgm⟩ := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ μ lam).mp ⟨hχ,hq⟩
      have hg' : g ∈ rootCosetStabilizer H (lam+ρ) := by
        rwa [rootCosetStabilizer_add_rho H Δ]
      exact he ⟨⟨g,hg'⟩,hgm⟩
    change (characterMultiplicity H Δ hO lam).toNat = 0
    rw [hm]
    rfl

end BGG.TranslationRootCosetSingleWall

