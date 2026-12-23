import BGG.CategoryO.RelativeBorelLineHom

/-! Frobenius reciprocity for the weight line, as a natural linear equivalence (§1.3). -/
noncomputable section
namespace BGG.RelativeBorel
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "V" => NativeVermaExtensions.vermaObj H Δ μ
local notation "E" => line H Δ μ
local notation "R" => fromO H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Restriction to the inducing line gives a linear equivalence of Hom spaces. -/
def frobenius (N : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    (V ⟶ N) ≃ₗ[K] (E ⟶ (R).obj N) :=
  LinearEquiv.ofBijective
    { toFun := fun f => generatorMap H Δ μ ≫ (R).map f
      map_add' := fun f g => by rw [Functor.map_add,Preadditive.comp_add]
      map_smul' := fun a f => by
        change generatorMap H Δ μ ≫ (R).map (a • f) =
          a • (generatorMap H Δ μ ≫ (R).map f)
        rw [Functor.map_smul,Linear.comp_smul] }
    (hom_comparison H Δ μ N)

/-- On the unit of the inducing line the comparison evaluates the original
map at the highest generator. -/
theorem frobenius_unit {N : CategoryO.{u,u,u} K L H (nPos H Δ)} (f : V ⟶ N) :
    restrictionScalars H Δ N.obj
      ((frobenius H Δ μ N f).hom.hom (lineUnit H Δ μ)) =
      f.hom.hom (Verma.generator H Δ μ) := by
  change f.hom.hom ((generatorMap H Δ μ).hom.hom (lineUnit H Δ μ)) = _
  rw [generatorMap_unit]

/-- Naturality in the target module. -/
theorem frobenius_natural {M N : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (f : V ⟶ M) (g : M ⟶ N) :
    frobenius H Δ μ N (f ≫ g) = frobenius H Δ μ M f ≫ (R).map g := by
  change generatorMap H Δ μ ≫ (R).map (f ≫ g) =
    (generatorMap H Δ μ ≫ (R).map f) ≫ (R).map g
  rw [Functor.map_comp,Category.assoc]

end BGG.RelativeBorel
