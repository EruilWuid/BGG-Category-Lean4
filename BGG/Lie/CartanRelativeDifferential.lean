import BGG.Lie.CartanRelativeInsertion

/-! The actual relative Chevalley--Eilenberg differential and its square-zero identity. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation CEFreeCochains CEFreeCohomology
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) {M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

local notation "W[" n "]" => (⋀[K]^n L)
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "R[" n "]" => RelativeCochains (M := M) H n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- Cartan horizontality holds independently of which wedge position contains a Cartan vector. -/
theorem coboundary_pullback_cartan_zero (n : ℕ) (f : R[n]) (v : Fin (n+1) → L)
    (i : Fin (n+1)) (hi : v i ∈ H) :
    coboundary n (pullback H n f) (exteriorPower.ιMulti K (n+1) v) = 0 := by
  let A := (coboundary n (pullback H n f)).compAlternatingMap (exteriorPower.ιMulti K (n+1))
  have ha := A.map_insertNth i (v i) (i.removeNth v)
  have hv : i.insertNth (v i) (i.removeNth v) = v := by simp
  rw [hv] at ha
  have hz : A (Matrix.vecCons (v i) (i.removeNth v)) = 0 := by
    change coboundary n (pullback H n f) (exteriorPower.ιMulti K (n+1)
      (Matrix.vecCons (v i) (i.removeNth v))) = 0
    rw [← wedgePrepend_wedge]
    exact coboundary_pullback_prepend_zero H n f ⟨v i,hi⟩ _
  rw [hz,smul_zero] at ha
  exact ha

/-- A horizontal alternating form is unchanged by replacing any one vector by
the chosen representative of its class in the Cartan quotient. -/
theorem horizontal_replace (n : ℕ) (A : L [⋀^Fin n]→ₗ[K] M)
    (hA : ∀ v : Fin n → L, ∀ i : Fin n, v i ∈ H → A v = 0)
    (v : Fin n → L) (i : Fin n) :
    A (Function.update v i (rootSection H Δ (quotientMap H (v i)))) = A v := by
  let w := rootSection H Δ (quotientMap H (v i))
  let r := v i-w
  have hr : r ∈ H := by
    apply (LieSubmodule.Quotient.mk_eq_zero H.toLieSubmodule).mp
    change quotientMap H (v i-w)=0
    rw [map_sub,rootSection_rightInverse,sub_self]
  have hz := hA (Function.update v i r) i (by rw [Function.update_self]; exact hr)
  have he : w+r=v i := by dsimp only [r]; abel
  have hh := A.map_update_add v i w r
  rw [he,Function.update_eq_self,hz,add_zero] at hh
  exact hh.symm

/-- Every horizontal alternating map factors through the actual exterior quotient. -/
theorem horizontal_factor (n : ℕ) (f : W[n] →ₗ[K] M)
    (hf : ∀ v : Fin n → L, ∀ i : Fin n, v i ∈ H → f (exteriorPower.ιMulti K n v) = 0) :
    (f.comp (exteriorPower.map n (rootSection H Δ))).comp (exteriorProjection H n).toLinearMap = f := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change f (exteriorPower.map n (rootSection H Δ)
    (exteriorPower.map n (quotientMap H).toLinearMap (exteriorPower.ιMulti K n v))) =
      f (exteriorPower.ιMulti K n v)
  rw [exteriorPower.map_apply_ιMulti,exteriorPower.map_apply_ιMulti]
  let A := f.compAlternatingMap (exteriorPower.ιMulti K n)
  let w (t : Finset (Fin n)) (i : Fin n) :=
    if i ∈ t then rootSection H Δ (quotientMap H (v i)) else v i
  have h (t : Finset (Fin n)) : A (w t) = A v := by
    induction t using Finset.induction_on with
    | empty => change A (w ∅)=A v; simp [w]
    | @insert i t hi ih =>
      have he : w (insert i t) = Function.update (w t) i
          (rootSection H Δ (quotientMap H (w t i))) := by
        funext j
        by_cases hji : j=i
        · subst j
          simp [w,hi]
        · simp [w,Finset.mem_insert,Function.update_of_ne hji,hji]
      rw [he]
      exact (horizontal_replace H Δ n A hf (w t) i).trans ih
  have h0 : A (fun i => rootSection H Δ (quotientMap H (v i))) = A v := by
    simpa only [w,Finset.mem_univ,if_true] using h Finset.univ
  exact h0

/-- The absolute coboundary descends to a Cartan-equivariant map on the exterior quotient. -/
def differentialMap (n : ℕ) (f : R[n]) : R[n+1] := by
  let p := exteriorProjection H (n+1)
  let d := coboundary n (pullback H n f)
  let k := d.comp (exteriorPower.map (n+1) (rootSection H Δ))
  have hk : k.comp p.toLinearMap = d :=
    horizontal_factor H Δ _ d (coboundary_pullback_cartan_zero H n f)
  have h (x : W[n+1]) : k (p x) = d x := LinearMap.congr_fun hk x
  let hd := coboundary_equivariant H n (pullback H n f) (pullback_equivariant H n f)
  exact {
    __ := k
    map_lie' := by
      intro t y
      obtain ⟨x,rfl⟩ := exteriorProjection_surjective H (n+1) y
      change k ⁅t,p x⁆ = (UniversalEnvelopingAlgebra.ι K (t:L)) • k (p x)
      rw [← p.map_lie,h,h]
      exact hd t x }

theorem differentialMap_apply (n : ℕ) (f : R[n]) (x : Q[n+1]) :
    differentialMap H Δ n f x =
      coboundary n (pullback H n f) (exteriorPower.map (n+1) (rootSection H Δ) x) := rfl

/-- The actual relative Chevalley--Eilenberg differential is linear. -/
def relativeDifferential (n : ℕ) : R[n] →ₗ[K] R[n+1] where
  toFun := differentialMap H Δ n
  map_add' f g := by
    apply LieModuleHom.ext
    intro x
    change differentialMap H Δ n (f+g) x = differentialMap H Δ n f x+differentialMap H Δ n g x
    rw [differentialMap_apply,differentialMap_apply,differentialMap_apply,map_add,map_add,LinearMap.add_apply]
  map_smul' a f := by
    apply LieModuleHom.ext
    intro x
    change differentialMap H Δ n (a•f) x = a • differentialMap H Δ n f x
    rw [differentialMap_apply,differentialMap_apply,map_smul,map_smul,LinearMap.smul_apply]

/-- Pullback identifies the relative and ordinary Chevalley--Eilenberg differentials. -/
theorem pullback_relativeDifferential (n : ℕ) (f : R[n]) :
    pullback H (n+1) (relativeDifferential H Δ n f) = coboundary n (pullback H n f) :=
  horizontal_factor H Δ (n+1) _ (coboundary_pullback_cartan_zero H n f)

/-- The actual relative differential squares to zero because the ordinary one does, and pullback is faithful. -/
theorem relativeDifferential_squared (n : ℕ) (f : R[n]) :
    relativeDifferential H Δ (n+1) (relativeDifferential H Δ n f)=0 := by
  apply pullback_injective H (n+2)
  rw [pullback_relativeDifferential,pullback_relativeDifferential,map_zero]
  exact differential_squared n (pullback H n f)

end BGG.Lie.CartanQuotient

