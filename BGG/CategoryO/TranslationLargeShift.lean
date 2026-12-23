import BGG.CategoryO.TranslationDominantPair
import BGG.Jantzen.IntegralSubsystemLength

/-! Move a regular source sufficiently far in a direction that is
antidominant at a chosen Weyl label. All displacement weights at that
label will be dominant integral at once. -/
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
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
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


theorem rho_pos (a : H.root) (ha : Δ.IsPos a) :
    ∃ n : ℕ, 0 < n ∧ ρ (cr a) = (n:K) := by
  have h0 : dom 0 := fun i => ⟨0,by simp⟩
  simpa only [zero_add] using positive_shifted H Δ 0 h0 a ha

theorem rho_neg (a : H.root) (ha : ¬ Δ.IsPos a) :
    ∃ n : ℕ, 0 < n ∧ ρ (cr a) = -(n:K) := by
  let := (Φ).indexNeg
  obtain ⟨n,hn,he⟩ := rho_pos H Δ (-a) ((RootPairing.Base.IsPos.neg_iff_not Δ a).mpr ha)
  have he' : cr (-a) = -cr a := by
    change cr ((Φ).reflectionPerm a a) = _
    rw [RootPairing.coroot_reflectionPerm,(Φ).coreflection_apply_self]
  rw [he',map_neg] at he
  exact ⟨n,hn,neg_eq_iff_eq_neg.mp he⟩

theorem weyl_integral (δ : Wt) (hd : compat δ) (w : W) : compat (w • δ) :=
  (FiniteCharacter.lattice_weyl H Δ w δ).mpr hd

theorem large_shift (δ : Wt) (hd : compat δ) :
    ∃ n : ℕ, ∀ m ≥ n, dom (δ + m • ρ) := by
  choose z hz using hd
  let n := Finset.univ.sup (fun i => (-z i).toNat)
  refine ⟨n,fun m hm i => ?_⟩
  have hb : (-z i).toNat ≤ m :=
    (Finset.le_sup (f:=fun i => (-z i).toNat) (Finset.mem_univ i)).trans hm
  refine ⟨(z i + m).toNat,?_⟩
  rw [LinearMap.add_apply,hz,LinearMap.smul_apply,Center.rho_coroot,nsmul_eq_mul,mul_one]
  exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z i + m)).symm

def deep (lam : Wt) (v : W) (n : ℕ) : Wt := lam - v⁻¹ • (n • ρ)

theorem deep_integral (lam : Wt) (v : W) (n : ℕ) :
    compat (lam - deep H Δ lam v n) := by
  rw [deep,sub_sub_cancel]
  apply weyl_integral
  have hρ : ρ ∈ (Λ) := fun i => ⟨1,by rw [Center.rho_coroot,Int.cast_one]⟩
  exact (Λ).nsmul_mem hρ n

theorem deep_dot (lam : Wt) (v : W) (n : ℕ) :
    dot v.val (deep H Δ lam v n) = dot v.val lam - n • ρ := by
  change v • (lam - v⁻¹ • (n • ρ) + ρ) - ρ = v • (lam+ρ) - ρ - n • ρ
  simp only [smul_add,smul_sub,smul_inv_smul]
  abel

theorem deep_bottom (lam : Wt) (v : W) (hv : anti (dot v.val lam)) (n : ℕ) :
    anti (dot v.val (deep H Δ lam v n)) := by
  intro a ha k hk he
  obtain ⟨m,hm,h₀⟩ := rho_pos H Δ a ha
  apply hv a ha (k+n*m) (by omega)
  rw [deep_dot,sub_add_eq_add_sub,LinearMap.sub_apply,LinearMap.smul_apply,h₀,nsmul_eq_mul] at he
  rw [Nat.cast_add,Nat.cast_mul]
  exact sub_eq_iff_eq_add.mp he

theorem deep_difference (lam x : Wt) (v : W) (n : ℕ) :
    v • (x-deep H Δ lam v n) = v • (x-lam) + n • ρ := by
  rw [deep,show x - (lam - v⁻¹ • (n • ρ)) = x - lam + v⁻¹ • (n • ρ) by abel,smul_add,smul_inv_smul]

theorem deep_dominant (lam mu ν : Wt) (v : W) (h : compat (mu-lam)) (k : compat (ν-lam)) :
    ∃ n : ℕ, dom (v • (lam - deep H Δ lam v n)) ∧
      dom (v • (mu - deep H Δ lam v n)) ∧ dom (v • (ν - deep H Δ lam v n)) := by
  obtain ⟨m,hm⟩ := large_shift H Δ _ (weyl_integral H Δ _ h v)
  obtain ⟨r,hr⟩ := large_shift H Δ _ (weyl_integral H Δ _ k v)
  let n := max m r
  refine ⟨n,?_⟩
  rw [deep_difference,deep_difference,deep_difference,sub_self,smul_zero,zero_add]
  refine ⟨?_,hm n (le_max_left _ _),hr n (le_max_right _ _)⟩
  exact fun i => ⟨n,by rw [LinearMap.smul_apply,Center.rho_coroot,nsmul_eq_mul,mul_one]⟩

end BGG.TranslationComposition
