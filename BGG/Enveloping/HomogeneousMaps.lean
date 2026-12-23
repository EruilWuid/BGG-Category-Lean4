import BGG.Weight.HomogeneousMaps
import BGG.CategoryO.ProjectiveTensor

/-! Weight projection of an enveloping-linear map is enveloping-linear for homogeneous generators. -/

noncomputable section

namespace BGG.EnvelopingHomogeneous

open BGG.WeightHomogeneous
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H L M N I : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [LieRing L] [LieAlgebra K L]

variable [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]
  [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K

/-- The linear family of operators given by Lie generators. -/
abbrev generator (X : Type*) [AddCommGroup X] [Module K X] [Module U X]
    [IsScalarTower K U X] [SMulCommClass U K X] : L →ₗ[K] Module.End K X :=
  (restrictEnveloping (k := K) (g := L) (M := X)).toLinearMap

variable (b : Module.Basis I K L) (χ : I → H →ₗ[K] K)
  (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N)
  (hm : ∀ j, Shifts (χ j) (generator M (b j)))
  (hn : ∀ j, Shifts (χ j) (generator N (b j)))

/-- For a basis of generators with the same weight shifts on both modules, the weight-preserving
part of any enveloping-linear map is again enveloping-linear. -/
def mapPart (f : M →ₗ[U] N) : M →ₗ[U] N := by
  let g := part hM hN (f.restrictScalars K)
  apply envelopingMapOfIota g
  intro x m
  let a : L →ₗ[K] (M →ₗ[K] N) := (g.compRight K).comp (generator M)
  let c : L →ₗ[K] (M →ₗ[K] N) :=
    { toFun := fun x => (generator N x).comp g
      map_add' := by
        intro x y
        rw [map_add, LinearMap.add_comp]
      map_smul' := by
        intro r x
        rw [map_smul, LinearMap.smul_comp]
        rfl }
  have he : a = c := by
    apply b.ext
    intro j
    have hf : (f.restrictScalars K).comp (generator M (b j)) =
        (generator N (b j)).comp (f.restrictScalars K) := by
      apply LinearMap.ext
      intro y
      exact f.map_smul (ι (b j)) y
    exact part_comp_shift hM hN (χ j) (f.restrictScalars K)
      (generator M (b j)) (generator N (b j)) (hm j) (hn j) hf
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) m

/-- The resulting enveloping map preserves every weight. -/
theorem mapPart_shifts_zero (f : M →ₗ[U] N) :
    Shifts (0 : H →ₗ[K] K) ((mapPart b χ hM hN hm hn f).restrictScalars K) := by
  intro ψ x
  rw [zero_add]
  exact part_preserves_weight hM hN (f.restrictScalars K) ψ x

variable {P : Type*} [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]
  [Module (UniversalEnvelopingAlgebra K L) P] [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]
  (hP : WeightSemisimple K H P)

include b χ hM hN hm hn hP in
/-- If the target map and the map being lifted preserve weights, any enveloping-linear lift
can be replaced by one that preserves weights. -/
theorem exists_weightPreserving_lift (q : N →ₗ[U] P) (g : M →ₗ[U] P)
    (hq : Shifts (0 : H →ₗ[K] K) (q.restrictScalars K))
    (hg : Shifts (0 : H →ₗ[K] K) (g.restrictScalars K))
    (f : M →ₗ[U] N) (hf : q.comp f = g) :
    ∃ f' : M →ₗ[U] N, q.comp f' = g ∧ Shifts (0 : H →ₗ[K] K) (f'.restrictScalars K) := by
  refine ⟨mapPart b χ hM hN hm hn f, ?_, mapPart_shifts_zero b χ hM hN hm hn f⟩
  apply LinearMap.restrictScalars_injective K
  change (q.restrictScalars K).comp (part hM hN (f.restrictScalars K)) = g.restrictScalars K
  rw [← part_postcompose hM hN hP _ _ hq]
  change part hM hP ((q.comp f).restrictScalars K) = g.restrictScalars K
  rw [hf, part_eq hM hP (g.restrictScalars K) hg]

end BGG.EnvelopingHomogeneous
