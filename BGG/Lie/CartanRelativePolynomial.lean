import BGG.Lie.CartanRelativePBW
import BGG.Enveloping.AssociatedPolynomial

/-! Polynomial coordinates and the zero-Cartan specialization for the relative PBW symbols. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "a" => Module.finrank K (nNeg H Δ)
local notation "b" => Module.finrank K (nPos H Δ)
local notation "c" => Module.finrank K H
local notation "b₁" => Module.finBasis K (nNeg H Δ)
local notation "b₂" => Module.finBasis K (nPos H Δ)
local notation "b₃" => Module.finBasis K H
local notation "A" => MvPolynomial (Fin (a+b)) K
local notation "B" => MvPolynomial (Fin ((a+b)+c)) K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The Cartan quotient basis in the order of the two root PBW factors. -/
def rootPBWBasis : Basis (Fin (a+b)) K (Space H) :=
  ((b₁).prod (b₂)).reindex finSumFinEquiv |>.map (rootComplementEquiv H Δ)

/-- The full Lie input basis, with the Cartan basis at the end. -/
def cartanLastBasis : Basis (Fin ((a+b)+c)) K L :=
  tripleDirectSumBasis (b₁) (b₂) (b₃) (cartanLastEquiv H Δ)

/-- The root vectors of the full basis are the chosen sections of their quotient basis. -/
theorem cartanLastBasis_root (i : Fin (a+b)) :
    cartanLastBasis H Δ (Fin.castAdd c i) = rootSection H Δ (rootPBWBasis H Δ i) := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  have hsec (z : nNeg H Δ × nPos H Δ) :
      rootSection H Δ (rootComplementEquiv H Δ z) = z.1.val+z.2.val := by
    unfold rootSection
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.add_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,Submodule.subtype_apply]
    rfl
  cases j with
  | inl j =>
    change cartanLastBasis H Δ (Fin.castAdd c (Fin.castAdd b j)) = _
    rw [cartanLastBasis,tripleDirectSumBasis_left (b₁) (b₂) (b₃) (nNeg H Δ).incl (nPos H Δ).incl
      H.incl (cartanLastEquiv H Δ) (cartanLastEquiv_apply H Δ)]
    simp only [rootPBWBasis,Basis.map_apply,Basis.reindex_apply,Equiv.symm_apply_apply,hsec,
      Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,ZeroMemClass.coe_zero,add_zero,LieSubalgebra.coe_incl]
  | inr j =>
    change cartanLastBasis H Δ (Fin.castAdd c (Fin.natAdd a j)) = _
    rw [cartanLastBasis,tripleDirectSumBasis_middle (b₁) (b₂) (b₃) (nNeg H Δ).incl (nPos H Δ).incl
      H.incl (cartanLastEquiv H Δ) (cartanLastEquiv_apply H Δ)]
    simp only [rootPBWBasis,Basis.map_apply,Basis.reindex_apply,Equiv.symm_apply_apply,hsec,
      Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,ZeroMemClass.coe_zero,zero_add,LieSubalgebra.coe_incl]

/-- Linear polynomial coordinates for a tensor of root PBW coefficients. -/
def rootPolynomialCoordinates : T ≃ₗ[K] A :=
  ((orderedMonomialBasis (b₁)).tensorProduct (orderedMonomialBasis (b₂))).equiv
    (MvPolynomial.basisMonomials (R := K) (σ := Fin (a+b)))
    ((blockWordEquiv a b).trans (orderedWordEquivExponent (a+b)))

/-- A root PBW tensor maps to the genuine concatenated monomial. -/
theorem rootPolynomialCoordinates_words (x : OrderedWord a) (y : OrderedWord b) :
    rootPolynomialCoordinates H Δ (word (b₁) x.val ⊗ₜ[K] word (b₂) y.val) =
      MvPolynomial.monomial (wordExponent (blockWord x y).val) 1 := by
  have he : (((orderedMonomialBasis (b₁)).tensorProduct (orderedMonomialBasis (b₂))) (x,y)) =
      word (b₁) x.val ⊗ₜ[K] word (b₂) y.val := by
    simp only [Basis.tensorProduct_apply,orderedMonomialBasis_apply]
  rw [← he]
  rw [rootPolynomialCoordinates,Basis.equiv_apply,Equiv.trans_apply,blockWordEquiv_apply]
  rfl

/-- Cartan-last multiplication on the three PBW words is their actual ordered concatenation. -/
theorem cartanLastPBW_basisWords (x : OrderedWord a) (y : OrderedWord b) (z : OrderedWord c) :
    cartanLastPBW H Δ ((word (b₁) x.val ⊗ₜ[K] word (b₂) y.val) ⊗ₜ[K] word (b₃) z.val) =
      word (cartanLastBasis H Δ) (blockWord (blockWord x y) z).val := by
  have he : ((((orderedMonomialBasis (b₁)).tensorProduct (orderedMonomialBasis (b₂))).tensorProduct
      (orderedMonomialBasis (b₃))) ((x,y),z)) =
    (word (b₁) x.val ⊗ₜ[K] word (b₂) y.val) ⊗ₜ[K] word (b₃) z.val := by
    simp only [Basis.tensorProduct_apply,orderedMonomialBasis_apply]
  rw [← he]
  rw [cartanLastPBW,tripleDirectSumPBWEquiv,triplePBWEquiv,Basis.equiv_apply,Equiv.trans_apply]
  change orderedMonomialBasis (cartanLastBasis H Δ)
    (blockWordEquiv (a+b) c (blockWordEquiv a b (x,y),z)) = _
  rw [blockWordEquiv_apply,blockWordEquiv_apply,orderedMonomialBasis_apply]

/-- The specialization kills Cartan variables and keeps each complementary variable. -/
def zeroCartanVariables : B →ₐ[K] A :=
  MvPolynomial.aeval (Fin.addCases MvPolynomial.X (fun _ : Fin c => 0))

@[simp] theorem zeroCartanVariables_root (i : Fin (a+b)) :
    zeroCartanVariables H Δ (MvPolynomial.X (Fin.castAdd c i)) = MvPolynomial.X i := by
  simp [zeroCartanVariables]

@[simp] theorem zeroCartanVariables_cartan (i : Fin c) :
    zeroCartanVariables H Δ (MvPolynomial.X (Fin.natAdd (a+b) i)) = 0 := by
  simp [zeroCartanVariables]

end BGG.Lie.CartanQuotient

