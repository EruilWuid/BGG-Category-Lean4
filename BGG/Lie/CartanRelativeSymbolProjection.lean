import BGG.Lie.CartanRelativePolynomial

/-! The Cartan coefficient evaluation preserves filtration and agrees with zero-Cartan specialization on leading symbols. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing

section Polynomial

variable {K : Type*} [Field K]

/-- A commutative word monomial is the product of its actual variables. -/
theorem wordExponent_monomial_prod {m : ℕ} (l : List (Fin m)) :
    MvPolynomial.monomial (wordExponent l) (1:K) = (l.map MvPolynomial.X).prod := by
  induction l with
  | nil =>
    simp [wordExponent]
  | cons i l ih =>
    have h : wordExponent (i :: l) = Finsupp.single i 1 + wordExponent l := by
      rw [show i::l=[i]++l from rfl,wordExponent_append]
      simp [wordExponent]
    rw [h,List.map_cons,List.prod_cons,← ih]
    change MvPolynomial.monomial (Finsupp.single i 1 + wordExponent l) (1:K) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 * MvPolynomial.monomial (wordExponent l) 1
    rw [MvPolynomial.monomial_mul,one_mul]

/-- A homogeneous component of a single monomial is either the monomial itself or zero. -/
theorem homogeneousComponent_monomial_if {σ : Type*} (d : ℕ) (v : σ →₀ ℕ) (r : K) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.monomial v r) =
      if v.degree=d then MvPolynomial.monomial v r else 0 := by
  classical
  apply MvPolynomial.ext
  intro s
  by_cases hs : v=s
  · subst s
    by_cases hd : v.degree=d <;> simp [MvPolynomial.coeff_homogeneousComponent,hd]
  · by_cases hd : v.degree=d <;> simp [MvPolynomial.coeff_homogeneousComponent,MvPolynomial.coeff_monomial,hs,hd]

end Polynomial

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "m₁" => Module.finrank K (nNeg H Δ)
local notation "m₂" => Module.finrank K (nPos H Δ)
local notation "m₃" => Module.finrank K H
local notation "m" => m₁+m₂
local notation "A" => MvPolynomial (Fin m) K
local notation "b₁" => Module.finBasis K (nNeg H Δ)
local notation "b₂" => Module.finBasis K (nPos H Δ)
local notation "b₃" => Module.finBasis K H
local notation "B" => cartanLastBasis H Δ
local notation "ε[" μ "]" => CharacterQuotient.character (cartanCharacter H Δ μ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- Zero-Cartan specialization of a block monomial erases the Cartan block,
vanishing when that block has any positive length. -/
theorem zeroCartanVariables_blockWord (x : OrderedWord m) (z : OrderedWord m₃) :
    zeroCartanVariables H Δ (MvPolynomial.monomial (wordExponent (blockWord x z).val) (1:K)) =
      if z.val=[] then MvPolynomial.monomial (wordExponent x.val) 1 else 0 := by
  rw [wordExponent_monomial_prod,map_list_prod,List.map_map]
  change (((x.val.map (Fin.castAdd m₃) ++ z.val.map (Fin.natAdd m)).map
    (zeroCartanVariables H Δ ∘ MvPolynomial.X))).prod = _
  simp only [List.map_append,List.prod_append,List.map_map,Function.comp_def,zeroCartanVariables_root,
    zeroCartanVariables_cartan]
  cases hz : z.val with
  | nil => simp [wordExponent_monomial_prod,Function.comp_def]
  | cons z w => simp [hz]

/-- Polynomial coordinates of the actual Cartan-evaluated coefficient. -/
def rootPolynomialProjection (μ : H →ₗ[K] K) : U →ₗ[K] A :=
  (rootPolynomialCoordinates H Δ).toLinearMap.comp (cartanPBWProjection H Δ μ)

theorem rootPolynomialProjection_word (μ : H →ₗ[K] K) (x : OrderedWord m₁)
    (y : OrderedWord m₂) (z : OrderedWord m₃) :
    rootPolynomialProjection H Δ μ (word (B) (blockWord (blockWord x y) z).val) =
      (ε[μ]) (word (b₃) z.val) • MvPolynomial.monomial (wordExponent (blockWord x y).val) 1 := by
  rw [← cartanLastPBW_basisWords H Δ x y z]
  rw [rootPolynomialProjection,LinearMap.comp_apply,cartanPBWProjection_tmul,map_smul]
  exact congrArg (fun p : A => (ε[μ]) (word (b₃) z.val) • p)
    (rootPolynomialCoordinates_words H Δ x y)

/-- Relative PBW projection cannot increase the total coefficient degree. -/
theorem rootPolynomialProjection_filtered (μ : H →ₗ[K] K) (d : ℕ)
    (u : U) (hu : u ∈ wordFiltration (B) d) :
    (rootPolynomialProjection H Δ μ u).totalDegree ≤ d := by
  apply (MvPolynomial.mem_restrictTotalDegree (Fin m) d _).mp
  suffices wordFiltration (B) d ≤ (MvPolynomial.restrictTotalDegree (Fin m) K d).comap
      (rootPolynomialProjection H Δ μ) from this hu
  rw [wordFiltration_eq_ordered_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨⟨v,z⟩,rfl⟩ := (blockWordEquiv m m₃).surjective w
  obtain ⟨⟨x,y⟩,rfl⟩ := (blockWordEquiv m₁ m₂).surjective v
  rw [blockWordEquiv_apply,blockWordEquiv_apply] at hw
  change rootPolynomialProjection H Δ μ (word (B)
    ((blockWordEquiv m m₃) ((blockWordEquiv m₁ m₂) (x,y),z)).val) ∈
      MvPolynomial.restrictTotalDegree (Fin m) K d
  rw [blockWordEquiv_apply,blockWordEquiv_apply,rootPolynomialProjection_word]
  apply Submodule.smul_mem
  apply (MvPolynomial.mem_restrictTotalDegree (Fin m) d _).mpr
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  change (wordExponent (blockWord x y).val).degree ≤ d
  rw [wordExponent_degree]
  have hlen : (blockWord (blockWord x y) z).val.length = (blockWord x y).val.length+z.val.length := by
    simp [blockWord,add_assoc]
  rw [hlen] at hw
  omega

/-- On the leading part of the PBW filtration, Cartan evaluation is specialization of
all Cartan variables to zero, independently of the weight used for the evaluation. -/
theorem rootPolynomialProjection_homogeneous (μ : H →ₗ[K] K) (d : ℕ)
    (u : U) (hu : u ∈ wordFiltration (B) d) :
    MvPolynomial.homogeneousComponent d (rootPolynomialProjection H Δ μ u) =
      zeroCartanVariables H Δ (MvPolynomial.homogeneousComponent d (polynomialCoordinates (B) u)) := by
  let f := (MvPolynomial.homogeneousComponent d).comp (rootPolynomialProjection H Δ μ)
  let g := (zeroCartanVariables H Δ).toLinearMap.comp
    ((MvPolynomial.homogeneousComponent d).comp (polynomialCoordinates (B)).toLinearMap)
  have hh : wordFiltration (B) d ≤ (f-g).ker := by
    rw [wordFiltration_eq_ordered_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨⟨v,z⟩,rfl⟩ := (blockWordEquiv m m₃).surjective w
    obtain ⟨⟨x,y⟩,rfl⟩ := (blockWordEquiv m₁ m₂).surjective v
    rw [blockWordEquiv_apply,blockWordEquiv_apply] at hw
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change MvPolynomial.homogeneousComponent d (rootPolynomialProjection H Δ μ (word (B)
      ((blockWordEquiv m m₃) ((blockWordEquiv m₁ m₂) (x,y),z)).val)) =
      zeroCartanVariables H Δ (MvPolynomial.homogeneousComponent d
        (polynomialCoordinates (B) (word (B)
          ((blockWordEquiv m m₃) ((blockWordEquiv m₁ m₂) (x,y),z)).val)))
    rw [blockWordEquiv_apply,blockWordEquiv_apply,rootPolynomialProjection_word,map_smul,
      polynomialCoordinates_orderedWord,homogeneousComponent_monomial_if,homogeneousComponent_monomial_if,
      wordExponent_degree,wordExponent_degree]
    have hlen : (blockWord (blockWord x y) z).val.length = (blockWord x y).val.length+z.val.length := by
      simp [blockWord,add_assoc]
    by_cases hfull : (blockWord (blockWord x y) z).val.length=d
    · rw [if_pos hfull,zeroCartanVariables_blockWord]
      by_cases hz : z.val=[]
      · have hroot : (blockWord x y).val.length=d := by
          rw [hlen,hz,List.length_nil,add_zero] at hfull
          exact hfull
        rw [if_pos hroot,if_pos hz,hz,word_nil,map_one,one_smul]
      · have hroot : (blockWord x y).val.length≠d := by
          intro he
          rw [hlen,he] at hfull
          exact hz (List.length_eq_zero_iff.mp (by omega))
        rw [if_neg hroot,if_neg hz,smul_zero]
    · have hroot : (blockWord x y).val.length≠d := by
        intro he
        apply hfull
        rw [hlen,he] at hw ⊢
        omega
      rw [if_neg hfull,if_neg hroot,smul_zero,map_zero]
  exact sub_eq_zero.mp (hh hu)

end BGG.Lie.CartanQuotient

