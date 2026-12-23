import BGG.Verma.InducedJordanSequence
import BGG.CategoryO.VermaExtensions

/-! The induced Jordan plane gives a nonsplit self-extension outside O (§3.1). -/
noncomputable section
namespace BGG.BorelJordan
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "B" => bPos H Δ
local notation "UB" => UniversalEnvelopingAlgebra K (B)
local notation "χ" => Verma.borelCharacter H Δ
local notation "C" => BorelFlag.CharacterSpace H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (μ ν : H →ₗ[K] K)
local notation "ιB" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "Vm" => Verma.Space H Δ μ
local notation "J" => Plane H Δ μ ν
local notation "v₀" => Verma.generator H Δ μ
local notation "φ" => Verma.inducedCharacterEquiv H Δ μ

attribute [local instance] Verma.lieRingModule Verma.lieModule

/-- Projecting onto the empty PBW word intertwines the Cartan action with μ. -/
theorem top_cartan (h : H) (x : Vm) :
    (Verma.monomialBasis H Δ μ).coord (Verma.emptyWord H Δ)
      (UniversalEnvelopingAlgebra.ι K (h : L) • x) =
    μ h * (Verma.monomialBasis H Δ μ).coord (Verma.emptyWord H Δ) x := by
  let c := (Verma.monomialBasis H Δ μ).coord (Verma.emptyWord H Δ)
  have he : c.comp (LieModule.toEnd K H (Vm) h) = μ h • c := by
    apply (Verma.monomialBasis H Δ μ).ext
    intro i
    change c ⁅h,Verma.monomialBasis H Δ μ i⁆ = μ h • c (Verma.monomialBasis H Δ μ i)
    rw [Verma.monomialBasis_weight,map_smul]
    by_cases hi : i = Verma.emptyWord H Δ
    · rw [(Verma.monomialWeight_eq_highest_iff H Δ μ i).mpr hi]
    · simp only [c,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,hi,smul_zero,↓reduceIte]
  exact DFunLike.congr_fun he x

theorem no_cartan_defect (h : H) (a : K) (x : Vm)
    (hx : UniversalEnvelopingAlgebra.ι K (h : L) • x = μ h • x + a • (v₀)) : a = 0 := by
  have he := top_cartan H Δ μ h x
  rw [hx,map_add,map_smul,map_smul,← Verma.monomialBasis_empty H Δ μ] at he
  simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same] at he
  simpa [smul_eq_mul] using he

/-- Every section would turn the Cartan defect of the chosen lift into a
defect in the embedded Verma module, where its highest coefficient must vanish. -/
theorem nonsplit (hn : ν ≠ 0) :
    ¬ ∃ s : Vm →ₗ[U] Middle H Δ μ ν, (quotient H Δ μ ν).comp s = LinearMap.id := by
  rintro ⟨s,hs⟩
  obtain ⟨hi,_,he⟩ := induced_exact H Δ μ ν
  let u := liftVector H Δ μ ν
  let i := embed H Δ μ ν
  have hq : quotient H Δ μ ν (s (v₀)) = v₀ := LinearMap.congr_fun hs _
  obtain ⟨x,hx⟩ := (he (u - s (v₀))).mp (by
    rw [map_sub,hq,show quotient H Δ μ ν u = v₀ from quotient_lift H Δ μ ν,sub_self])
  apply hn
  apply LinearMap.ext
  intro h
  apply no_cartan_defect H Δ μ h _ x
  apply hi
  have hs' : UniversalEnvelopingAlgebra.ι K (h : L) • s (v₀) = μ h • s (v₀) := by
    rw [← map_smul, show UniversalEnvelopingAlgebra.ι K (h : L) • (v₀) = μ h • (v₀) from
      HighestWeightQuotient.cartan_generator H (nPos H Δ) μ h]
    exact (s.restrictScalars K).map_smul _ _
  rw [map_smul,map_add]
  change _ = (i.restrictScalars K) (μ h • x) + (i.restrictScalars K) (ν h • (v₀))
  rw [map_smul,map_smul]
  change _ = μ h • embed H Δ μ ν x + ν h • embed H Δ μ ν (v₀)
  rw [hx,smul_sub,hs',show UniversalEnvelopingAlgebra.ι K (h : L) • u = _ from
    cartan_lift H Δ μ ν h,smul_sub]
  abel

theorem middle_not_in_O (hn : ν ≠ 0) :
    ¬ IsInCategoryO K L H (nPos H Δ) (Middle H Δ μ ν) := by
  intro hM
  obtain ⟨hi,hq,he⟩ := induced_exact H Δ μ ν
  exact nonsplit H Δ μ ν hn (hM.verma_self_extension_splits H Δ μ
    (embed H Δ μ ν) (quotient H Δ μ ν) hi hq he)

end BGG.BorelJordan
