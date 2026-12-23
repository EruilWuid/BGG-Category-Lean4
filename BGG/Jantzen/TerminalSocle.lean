import BGG.Jantzen.ArbitraryLength
import BGG.Verma.SocleIdentification
import BGG.CategoryO.LoewySocleSeries

/-! The last Jantzen term is the actual simple socle, at arbitrary highest weight. -/
set_option Elab.async false
noncomputable section
namespace BGG.Jantzen.Deformation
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
open Weight Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
local notation "ρ" => Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "J" => reducedFiltration H Δ

variable (μ : H →ₗ[K] K)
local notation "d" => Fintype.card (PositiveWall H Δ μ)
local notation "V" => Verma.Space H Δ μ
local notation "T" => J μ (d)

theorem terminal_next_zero : J μ (d+1) = ⊥ := by
  by_contra hn
  exact Nat.not_succ_le_self _ ((nonzero_iff_wall_count H Δ μ _).mp hn)

def terminalProjection : (T) ≃ₗ[U] ActualLayer H Δ μ (d) :=
  (Submodule.quotEquivOfEqBot ((J μ (d+1)).comap (T).subtype)
    (by rw [terminal_next_zero,Submodule.comap_bot,Submodule.ker_subtype])).symm

/-- Pull the nondegenerate form on the final quotient back to the last submodule. -/
theorem terminal_atom : IsAtom (T) := by
  obtain ⟨C,_,hn,hc,_⟩ := exists_actualLayerForm H Δ μ (d)
  let e := terminalProjection H Δ μ
  let f := (e.restrictScalars K).toLinearMap
  let B := C.compl₁₂ f f
  have hb : IsContravariant (τ) B := by
    intro u x y
    change C (e (u • x)) (e y) = C (e x) (e (MulOpposite.unop ((τ).envelopingHom u) • y))
    rw [e.map_smul,e.map_smul,hc]
  have hnd : B.Nondegenerate := by
    constructor
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hn.1
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      exact hx z
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hn.2
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      exact hx z
  exact Verma.submodule_simple_of_nondegenerate H Δ μ (T)
    ((nonzero_iff_wall_count H Δ μ _).mpr le_rfl) (τ) (hτ) B hb hnd

theorem terminal_le (S : Submodule U (V)) (hs : S ≠ ⊥) : (T) ≤ S := by
  have ha := terminal_atom H Δ μ
  have hi := (ha.le_iff_eq (Verma.submodule_inf_ne_bot H Δ μ _ S ha.ne_bot hs)).mp inf_le_left
  exact hi.ge.trans inf_le_right

theorem terminal_eq_socle : (T) = LoewySocleSeries.socle U (V) := by
  refine le_antisymm (LoewySocleSeries.simple_le_socle
    (isSimpleModule_iff_isAtom.mpr (terminal_atom H Δ μ))) ?_
  apply iSup₂_le
  intro S hs
  have ha : IsAtom S := isSimpleModule_iff_isAtom.mp hs
  exact ((ha.le_iff_eq (terminal_atom H Δ μ).ne_bot).mp (terminal_le H Δ μ S ha.ne_bot)).ge

theorem terminal_label :
    ∃ ν ∈ integralDotOrbit H Δ μ, ShiftedAntidominant H Δ ν ∧
      Nonempty ((T) ≃ₗ[U] Verma.SimpleQuotient H Δ ν) := by
  obtain ⟨ν,i,hν,ha,hi,hess,_⟩ := essential_socle_multiplicity_one H Δ μ
  have he : i.range = (T) := by
    apply (IsAtom.le_iff_eq (terminal_atom H Δ μ) _).mp
    · exact hess _ (terminal_atom H Δ μ).ne_bot
    · intro hz
      apply Verma.simpleGenerator_ne_zero H Δ ν
      apply hi
      rw [LinearMap.range_eq_bot.mp hz]
      rfl
  exact ⟨ν,hν,ha,⟨(LinearEquiv.ofEq _ _ he.symm).trans (LinearEquiv.ofInjective i hi).symm⟩⟩

end BGG.Jantzen.Deformation
