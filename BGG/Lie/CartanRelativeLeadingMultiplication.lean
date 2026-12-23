import BGG.Lie.CartanRelativeSymbolProjection
import BGG.Lie.CEPBWSymbol

/-! Leading multiplication by a root vector in the actual Cartan quotient coefficients. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "T" => UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "a" => Module.finrank K (nNeg H Δ)
local notation "b" => Module.finrank K (nPos H Δ)
local notation "c" => Module.finrank K H
local notation "A" => MvPolynomial (Fin (a+b)) K
local notation "B" => cartanLastBasis H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The polynomial of a pure root coefficient is the inclusion of its root polynomial. -/
theorem rootMultiplication_polynomial (t : T) :
    polynomialCoordinates B (rootMultiplication H Δ t) =
      MvPolynomial.rename (Fin.castAdd c) (rootPolynomialCoordinates H Δ t) := by
  let f := (polynomialCoordinates B).toLinearMap.comp (rootMultiplication H Δ)
  let g := (MvPolynomial.rename (R := K) (Fin.castAdd c)).toLinearMap.comp
    (rootPolynomialCoordinates H Δ).toLinearMap
  have h : f=g := by
    apply ((orderedMonomialBasis (Module.finBasis K (nNeg H Δ))).tensorProduct
      (orderedMonomialBasis (Module.finBasis K (nPos H Δ)))).ext
    rintro ⟨x,y⟩
    let z : OrderedWord c := ⟨[],List.sortedLE_nil⟩
    have hz : word (Module.finBasis K H) z.val = 1 := word_nil _
    have he := cartanLastPBW_basisWords H Δ x y z
    rw [cartanLastPBW_tmul,hz,map_one,mul_one] at he
    simp only [f,g,LinearMap.comp_apply,Basis.tensorProduct_apply,orderedMonomialBasis_apply,
      LinearEquiv.coe_coe,AlgHom.toLinearMap_apply,he,rootPolynomialCoordinates_words,
      polynomialCoordinates_orderedWord,wordExponent_monomial_prod,map_list_prod,List.map_map,
      Function.comp_def,rename_X]
    simp [z,blockWord,List.map_map,Function.comp_def]
  exact LinearMap.congr_fun h t

/-- Restriction to root variables is a left inverse for the inclusion of root polynomials. -/
theorem zeroCartanVariables_rename (p : A) :
    zeroCartanVariables H Δ (MvPolynomial.rename (Fin.castAdd c) p) = p := by
  have h : (zeroCartanVariables H Δ).comp (MvPolynomial.rename (Fin.castAdd c)) =
      AlgHom.id K A := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,MvPolynomial.rename_X,zeroCartanVariables_root,AlgHom.id_apply]
  exact AlgHom.congr_fun h p

/-- Root multiplication into the enveloping algebra preserves the coefficient filtration. -/
theorem rootMultiplication_filtered (t : T) (d : ℕ)
    (ht : (rootPolynomialCoordinates H Δ t).totalDegree ≤ d) :
    rootMultiplication H Δ t ∈ wordFiltration B d := by
  apply (mem_wordFiltration_iff_totalDegree B d _).mpr
  rw [rootMultiplication_polynomial]
  exact (MvPolynomial.totalDegree_rename_le _ _).trans ht

/-- The leading coefficient after action by a lifted root vector is ordinary multiplication
by that vector's linear polynomial, and the Cartan character does not enter the symbol. -/
theorem rootPolynomialProjection_mul_section (μ : H →ₗ[K] K) (t : T) (d : ℕ)
    (ht : (rootPolynomialCoordinates H Δ t).totalDegree ≤ d) (v : Space H) :
    MvPolynomial.homogeneousComponent (d+1) (rootPolynomialProjection H Δ μ
      (rootMultiplication H Δ t * ι (rootSection H Δ v))) =
      MvPolynomial.homogeneousComponent d (rootPolynomialCoordinates H Δ t) *
        PolynomialKoszul.variableMap (rootPBWBasis H Δ) v := by
  have hu := rootMultiplication_filtered H Δ t d ht
  have huv : rootMultiplication H Δ t * ι (rootSection H Δ v) ∈ wordFiltration B (d+1) :=
    mul_mem_wordFiltration B hu (iota_mem_wordFiltration B (rootSection H Δ v))
  have hv : (zeroCartanVariables H Δ).toLinearMap.comp
      ((PolynomialKoszul.variableMap B).comp (rootSection H Δ)) =
      PolynomialKoszul.variableMap (rootPBWBasis H Δ) := by
    apply (rootPBWBasis H Δ).ext
    intro i
    change zeroCartanVariables H Δ (PolynomialKoszul.variableMap B
      (rootSection H Δ (rootPBWBasis H Δ i))) = PolynomialKoszul.variableMap (rootPBWBasis H Δ)
        (rootPBWBasis H Δ i)
    rw [← cartanLastBasis_root H Δ i,PolynomialKoszul.variableMap_basis,PolynomialKoszul.variableMap_basis,
      zeroCartanVariables_root]
  rw [rootPolynomialProjection_homogeneous H Δ μ (d+1) _ huv,
    CEPBWSymbol.symbol_mul_iota B d _ hu,rootMultiplication_polynomial,
    ← MvPolynomial.rename_homogeneousComponent,map_mul,zeroCartanVariables_rename]
  exact congrArg (fun p : A => MvPolynomial.homogeneousComponent d (rootPolynomialCoordinates H Δ t) * p)
    (LinearMap.congr_fun hv v)

end BGG.Lie.CartanQuotient
