import BGG.CategoryO.StandardFiltrationSummand

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L M N : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- Any actual module retract of a Verma-filtered category-O module has a Verma flag. -/
theorem of_retract (F : VermaFiltration (M:=M) H Δ)
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (i : N →ₗ[UniversalEnvelopingAlgebra K L] M)
    (r : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hri : r.comp i = LinearMap.id) :
    Nonempty (VermaFiltration (M:=N) H Δ) := by
  have hri' (x : N) : r (i x) = x := LinearMap.congr_fun hri x
  let f : N × r.ker →ₗ[UniversalEnvelopingAlgebra K L] M := i.coprod r.ker.subtype
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      have hx : x = x' := by
        have hh := congrArg r he
        change r (i x + y.val) = r (i x' + y'.val) at hh
        have hy : r y.val = 0 := y.property
        have hy' : r y'.val = 0 := y'.property
        simpa only [map_add,hri',hy,hy',add_zero] using hh
      apply Prod.ext hx
      apply Subtype.ext
      change i x + y.val = i x' + y'.val at he
      rw [hx] at he
      exact add_left_cancel he
    · intro x
      refine ⟨(r x,⟨x-i (r x),?_⟩),?_⟩
      · change r (x-i (r x)) = 0
        rw [map_sub,hri',sub_self]
      · change i (r x) + (x-i (r x)) = x
        abel
  let e := LinearEquiv.ofBijective f hf
  have hN := hM.of_surjective r (fun x => ⟨i x,hri' x⟩)
  exact ((F.transport e.symm).product_factors H Δ hN (hM.submodule r.ker)).1
end BGG.StandardFiltration

