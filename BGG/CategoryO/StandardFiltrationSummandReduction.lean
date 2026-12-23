import BGG.CategoryO.StandardFiltrationSummandWeights
import BGG.CategoryO.Closure

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- Removing a maximal Verma contained in the first factor leaves an actual
standard flag on the product of its quotient with the second factor. -/
theorem quotient_prod_of_maximal_verma (F : VermaFiltration (M:=M × N) H Δ) (μ : H →ₗ[K] K)
    (hmax : ∀ i : Fin F.length,
      WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ (F.label i) → μ = F.label i)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : f ≠ 0) :
    Function.Injective f ∧
      ∃ G : VermaFiltration (M:=(M ⧸ f.range) × N) H Δ, G.length + 1 = F.length := by
  let f₀ : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M × N :=
    (LinearMap.inl _ M N).comp f
  have hf₀ : f₀ ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    exact congrArg Prod.fst (LinearMap.congr_fun hz v)
  obtain ⟨hinj,G,hG⟩ := F.maximal_verma_map_quotient H Δ μ hmax f₀ hf₀
  have hfinj : Function.Injective f := fun x y he => hinj (Prod.ext he rfl)
  let q : M × N →ₗ[UniversalEnvelopingAlgebra K L] (M ⧸ f.range) × N :=
    f.range.mkQ.prodMap LinearMap.id
  have hq : Function.Surjective q := by
    rintro ⟨x,y⟩
    obtain ⟨z,rfl⟩ := f.range.mkQ_surjective x
    exact ⟨(z,y),rfl⟩
  have hk : f₀.range = q.ker := by
    ext ⟨x,y⟩
    change (∃ v, (f v,0) = (x,y)) ↔ (f.range.mkQ x,y) = 0
    constructor
    · rintro ⟨v,he⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      apply Prod.ext
      · exact (Submodule.Quotient.mk_eq_zero f.range).mpr ⟨v,hx⟩
      · exact hy.symm
    · intro he
      have hx : f.range.mkQ x = 0 := congrArg Prod.fst he
      have hy : y = 0 := congrArg Prod.snd he
      obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero f.range).mp hx
      exact ⟨v,Prod.ext hv hy.symm⟩
  let e : ((M × N) ⧸ f₀.range) ≃ₗ[UniversalEnvelopingAlgebra K L] (M ⧸ f.range) × N :=
    (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)
  exact ⟨hfinj,G.transport e,hG⟩
end BGG.StandardFiltration


