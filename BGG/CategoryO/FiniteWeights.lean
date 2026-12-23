import BGG.CategoryO.WeightExact
import BGG.CategoryO.HighestWeightFiltration
import BGG.Verma.Weights
import Mathlib.RingTheory.Finiteness.Finsupp

/-! Finiteness of ordinary weight spaces in category O. -/
noncomputable section
namespace BGG
variable {K H N M P : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]

/-- Ordinary weight spaces preserve exactness when the first map is injective.
No semisimplicity assumption is needed for this left exactness statement. -/
theorem weightSpaceMap_exact_of_injective (f : N →ₗ⁅K,H⁆ M) (g : M →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f) (hexact : Function.Exact f g) (χ : H →ₗ[K] K) :
    Function.Exact (weightSpaceMap f χ) (weightSpaceMap g χ) := by
  intro x
  constructor
  · intro hx
    have hg : g (x : M) = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (hexact (x : M)).mp hg
    have hyw : y ∈ LieModule.weightSpace N χ := by
      rw [LieModule.mem_weightSpace]
      intro h
      apply hf
      rw [f.map_lie, map_smul, hy]
      exact (LieModule.mem_weightSpace χ (x : M)).mp x.property h
    exact ⟨⟨y, hyw⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact (hexact (f (y : N))).mpr ⟨y, rfl⟩

/-- In an exact sequence, finite weight spaces on the outside imply finite weight
spaces in the middle, provided the first map is injective. -/
theorem weightSpace_finite_of_exact (f : N →ₗ⁅K,H⁆ M) (g : M →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f) (hexact : Function.Exact f g) (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace N χ)]
    [Module.Finite K (LieModule.weightSpace P χ)] :
    Module.Finite K (LieModule.weightSpace M χ) := by
  let g' := (weightSpaceMap g χ).rangeRestrict
  have he : Function.Exact (weightSpaceMap f χ) g' := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp (weightSpaceMap_exact_of_injective f g hf hexact χ)
  exact Module.Finite.of_exact he
    (LinearMap.range_eq_top.mp (weightSpaceMap g χ).range_rangeRestrict)

end BGG

namespace BGG
variable {K H M P : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]

theorem weightSpace_finite_of_surjective (hM : WeightSemisimple K H M)
    (f : M →ₗ⁅K,H⁆ P) (hf : Function.Surjective f) (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace M χ)] :
    Module.Finite K (LieModule.weightSpace P χ) :=
  Module.Finite.of_surjective (weightSpaceMap f χ) (weightSpaceMap_surjective hM f hf χ)

theorem weightSpace_finite_of_injective (f : M →ₗ⁅K,H⁆ P) (hf : Function.Injective f)
    (χ : H →ₗ[K] K) [Module.Finite K (LieModule.weightSpace P χ)] :
    Module.Finite K (LieModule.weightSpace M χ) :=
  Module.Finite.of_injective (weightSpaceMap f χ)
    (fun x y h => Subtype.ext (hf (congrArg Subtype.val h)))

end BGG

namespace BGG
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Every ordinary weight space of an object of O is finite dimensional.
The proof grows finite-weight-space submodules by highest-weight cyclic layers;
PBW controls each new layer and Noetherianity terminates the construction. -/
theorem IsInCategoryO.weightSpace_finite (hO : IsInCategoryO K L H (nPos H Δ) M)
    (χ : H →ₗ[K] K) :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
    Module.Finite K (LieModule.weightSpace M χ) := by
  classical
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  let : Module.Finite (UniversalEnvelopingAlgebra K L) M := hO.1
  let : WellFoundedGT (Submodule (UniversalEnvelopingAlgebra K L) M) :=
    IsNoetherian.wf inferInstance
  let good (Q : Submodule (UniversalEnvelopingAlgebra K L) M) : Prop :=
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := Q)
    ∀ ψ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace Q ψ)
  have htop : good ⊤ := by
    refine WellFoundedGT.induction_top ⟨⊥, ?_⟩ ?_
    · intro ψ
      infer_instance
    · intro Q hQ hgood
      let : Nontrivial (M ⧸ Q) := Submodule.Quotient.nontrivial_iff.mpr hQ
      let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M ⧸ Q)
      let := lieModuleOfEnveloping (k := K) (g := L) (M := M ⧸ Q)
      obtain ⟨μ, q, hq0, hq⟩ := (hO.quotient Q).exists_highestWeightVector H Δ
      let f := HighestWeightQuotient.lift H (nPos H Δ) μ hq
      have hfq : f (Verma.generator H Δ μ) = q := HighestWeightQuotient.lift_generator _ _ _ _
      let W := f.range
      let S := W.comap Q.mkQ
      let := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q)
      let := lieModuleOfEnveloping (k := K) (g := L) (M := Q)
      let := lieRingModuleOfEnveloping (k := K) (g := L) (M := W)
      let := lieModuleOfEnveloping (k := K) (g := L) (M := W)
      let := lieRingModuleOfEnveloping (k := K) (g := L) (M := S)
      let := lieModuleOfEnveloping (k := K) (g := L) (M := S)
      have hQS : Q ≤ S := by
        intro v hv
        change (Submodule.Quotient.mk v : M ⧸ Q) ∈ W
        rw [(Submodule.Quotient.mk_eq_zero Q).mpr hv]
        exact W.zero_mem
      have hlt : Q < S := by
        refine lt_of_le_of_ne hQS ?_
        intro he
        obtain ⟨v, hv⟩ := Q.mkQ_surjective q
        have hvS : v ∈ S := ⟨Verma.generator H Δ μ, hfq.trans hv.symm⟩
        have hvQ : v ∈ Q := he ▸ hvS
        exact hq0 (hv.symm.trans ((Submodule.Quotient.mk_eq_zero Q).mpr hvQ))
      refine ⟨S, hlt, ?_⟩
      intro ψ
      let : Module.Finite K (LieModule.weightSpace Q ψ) := hgood ψ
      let : Module.Finite K (LieModule.weightSpace W ψ) := by
        let := Verma.lieRingModule H Δ μ
        let := Verma.lieModule H Δ μ
        let : Module.Finite K (LieModule.weightSpace (Verma.Space H Δ μ) ψ) :=
          Verma.weightSpace_finite H Δ μ ψ
        exact weightSpace_finite_of_surjective (Verma.weightSemisimple H Δ μ)
          ((envelopingLinearMapToLie f.rangeRestrict).restrictLie H)
          (show Function.Surjective f.rangeRestrict from
            LinearMap.range_eq_top.mp f.range_rangeRestrict) ψ
      let i : Q →ₗ[UniversalEnvelopingAlgebra K L] S := Submodule.inclusion hQS
      let g : S →ₗ[UniversalEnvelopingAlgebra K L] W :=
        { toFun s := ⟨Q.mkQ s, s.property⟩
          map_add' x y := Subtype.ext (map_add Q.mkQ (x : M) (y : M))
          map_smul' r x := Subtype.ext (map_smul Q.mkQ r (x : M)) }
      have hi : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun z : S => (z : M)) h)
      have he : Function.Exact i g := by
        intro s
        constructor
        · intro hs
          have hsQ : (s : M) ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val hs)
          exact ⟨⟨s, hsQ⟩, rfl⟩
        · rintro ⟨v, rfl⟩
          apply Subtype.ext
          exact (Submodule.Quotient.mk_eq_zero Q).mpr v.property
      exact weightSpace_finite_of_exact
        ((envelopingLinearMapToLie i).restrictLie H)
        ((envelopingLinearMapToLie g).restrictLie H) hi he ψ
  let := lieRingModuleOfEnveloping (k := K) (g := L)
    (M := (⊤ : Submodule (UniversalEnvelopingAlgebra K L) M))
  let := lieModuleOfEnveloping (k := K) (g := L)
    (M := (⊤ : Submodule (UniversalEnvelopingAlgebra K L) M))
  let := htop χ
  exact weightSpace_finite_of_injective
    ((envelopingLinearMapToLie Submodule.topEquiv.symm.toLinearMap).restrictLie H)
    Submodule.topEquiv.symm.injective χ

end BGG

