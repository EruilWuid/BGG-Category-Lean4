import BGG.CategoryO.ProjectiveAntidominantSocle
import BGG.CategoryO.LoewySocleSeries
import BGG.Verma.AntidominantIntegralFlag
import BGG.Weight.IntegralDotOrbit
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! The actual socle is a finite direct sum of copies of the antidominant simple (§4.4). -/
set_option Elab.async false
noncomputable section
namespace BGG.ProjectiveAntidominantSocle
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open BGG.Weight BGG.LoewySocleSeries ProjectiveClassification
local notation "Φ" => rootSystem H
local notation "cc" => Center.centralCharacter H Δ
variable (lam μ : H →ₗ[K] K)
local notation "P₀" => P H Δ μ
local notation "L₀" => Verma.SimpleQuotient H Δ lam


/-- The type of each simple summand, also for nonintegral blocks. -/
theorem socle_isotypic (ha : ShiftedAntidominant H Δ lam)
    (hm : μ ∈ integralDotOrbit H Δ lam) :
    IsIsotypicOfType U (socle U (P₀).obj) (L₀) := by
  obtain ⟨g,hg,he⟩ := hm
  obtain ⟨hχ,hq⟩ := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ μ lam).mpr ⟨g,hg,he⟩
  intro S hS
  let M := socle U (P₀).obj
  let f := M.subtype.comp S.subtype
  let e := LinearEquiv.ofInjective f (M.subtype_injective.comp S.subtype_injective)
  have hA : IsAtom f.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  obtain ⟨b⟩ := simple_submodule_equiv H Δ lam μ ha hχ hq f.range hA
  exact ⟨e.trans b⟩

theorem socle_direct_sum (ha : ShiftedAntidominant H Δ lam)
    (hm : μ ∈ integralDotOrbit H Δ lam) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (socle U (P₀).obj ≃ₗ[U] (Fin n → L₀)) := by
  let : IsNoetherianRing U := enveloping_isNoetherianRing
  let M := socle U (P₀).obj
  let : Module.Finite U M := ((P₀).property.submodule M).1
  let : IsSemisimpleModule U M := socle_semisimple
  let : Nontrivial (P₀).obj := (P_indecomposable H Δ μ).1
  let : IsArtinian U (P₀).obj :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp ((P₀).property.isFiniteLength H Δ)).2
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule U (P₀).obj)
  have hne : M ≠ ⊥ := fun hz => hS.ne_bot (eq_bot_iff.mpr
    ((simple_le_socle (isSimpleModule_iff_isAtom.mpr hS)).trans hz.le))
  obtain ⟨n,⟨e⟩⟩ := (socle_isotypic H Δ lam μ ha hm).linearEquiv_fun
  refine ⟨n,?_,⟨e⟩⟩
  by_contra! hn
  have h0 : n = 0 := by omega
  subst n
  let : Subsingleton M := e.injective.subsingleton
  apply hne
  apply eq_bot_iff.mpr
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : M) 0)

/-- The integral case stated in the exercise, with no extra hypothesis on w. -/
theorem integral_socle_direct_sum (hint : Center.IntegralWeight H Δ lam)
    (ha : ShiftedAntidominant H Δ lam) (w : (Φ).weylGroup) :
    ∃ n : ℕ, 0 < n ∧ Nonempty
      (socle U (P H Δ (Center.dotAction H Δ w.val lam)).obj ≃ₗ[U] (Fin n → L₀)) := by
  apply socle_direct_sum H Δ lam _ ha
  exact ⟨w.val,Verma.weylGroup_le_rootCosetStabilizer_of_integral H Δ lam hint w.property,rfl⟩

end BGG.ProjectiveAntidominantSocle
