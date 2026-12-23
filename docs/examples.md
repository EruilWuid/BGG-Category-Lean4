# Seven small Lean proofs

Start with the shared context, then read the examples in order. Each example uses a published declaration to answer a smaller question. The website build assembles the code blocks in order and runs Lean on the resulting file. The examples introduce no new mathematical assumptions beyond the ones displayed in their local context.

## Shared context

Here `K` is the ground field, `L` is the Lie algebra, `H` is a Cartan subalgebra and `Δ` is a root base. Writing `H →ₗ[K] K` means a weight, a linear functional on the Cartan. Square brackets around a parameter ask typeclass inference to supply an instance.

~~~lean
import BGG

namespace BGG.Walkthrough
open LieAlgebra.IsKilling CategoryTheory
open scoped ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam mu : H →ₗ[K] K)

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 2600000
~~~

## 1. Recover a highest-weight condition

Start with a proof that $L(\lambda)$ is finite dimensional. The classification is an equivalence. Its forward implication, selected by `.mp`, recovers dominant integrality.

~~~lean
example (h : Module.Finite K (Verma.SimpleQuotient H Δ lam)) :
    DominantIntegral H Δ lam :=
  (Verma.simpleQuotient_finite_iff_dominantIntegral H Δ lam).mp h
~~~

Try changing the target to finiteness and the hypothesis to dominance. The corresponding backward implication is `.mpr`.

## 2. Evaluate the Weyl dimension formula

For $\lambda=\rho$, the dimension is $2^{|\Phi^+|}$. In the general formula for a multiple of $\rho$, choose the multiplier one. Use the dimension as a function of the highest weight. Equality of weights can then be transported through this function.

~~~lean
example :
    Module.finrank K (Verma.SimpleQuotient H Δ (Center.rho H Δ)) =
      2 ^ (RootWords.positiveRoots (rootSystem H) Δ).card := by
  let dim (eta : H →ₗ[K] K) :=
    Module.finrank K (Verma.SimpleQuotient H Δ eta)
  have he : (1 : ℕ) • Center.rho H Δ = Center.rho H Δ := one_smul ℕ _
  exact (congrArg dim he.symm).trans
    (Verma.WeylDimensionFormula.finrank_smul_rho H Δ 1)
~~~

The term `congrArg dim he.symm` changes the weight and all its dependent module data together. The power is a natural number. The specialized theorem has already handled the passage back from the field-valued product formula.

## 3. Compare two standard flags

Take any two standard filtrations of the same projective cover $P(\lambda)$. Reciprocity turns both counts of $M(\mu)$ into the same composition multiplicity. There is no need to match the orders of the two flags.

~~~lean
example
    (F G : VermaFiltration
      (M := (ProjectiveClassification.P H Δ lam).obj) H Δ) :
    F.multiplicity mu = G.multiplicity mu :=
  (Reciprocity.bgg_reciprocity_nat H Δ lam mu F).trans
    (Reciprocity.bgg_reciprocity_nat H Δ lam mu G).symm
~~~

Here `.trans` joins equalities. The `.symm` on the second one puts their common middle term in the right place.

## 4. Detect a zero map

Let $f:M(\mu)\to M(\lambda)$ kill the highest vector. A nonzero map between these modules would be injective. This would identify the nonzero generator with zero.

~~~lean
example (f : Verma.Space H Δ mu →ₗ[UniversalEnvelopingAlgebra K L]
                 Verma.Space H Δ lam)
    (h : f (Verma.generator H Δ mu) = 0) : f = 0 := by
  by_contra hf
  have inj := Verma.hom_injective H Δ f hf
  exact Verma.generator_ne_zero H Δ mu (inj (h.trans (map_zero f).symm))
~~~

In the last line `inj` takes an equality of images and returns an equality in the source.

## 5. Turn an embedding into an occurrence

Given a Verma embedding, first pass to a directed linkage chain and then to a positive simple multiplicity. The two implications use the same label order.

~~~lean
example (h : Verma.Embeds H Δ mu lam) :
    0 < characterMultiplicity H Δ (Verma.isInCategoryO H Δ lam) mu := by
  have link := (Verma.embeds_iff_strongLinkage H Δ lam mu).mp h
  exact (Verma.characterMultiplicity_pos_iff_strongLinkage H Δ lam mu).mpr link
~~~

The statement `Embeds H Δ mu lam` puts the source label first. Both named theorems take the ambient highest weight `lam` before `mu`.

## 6. Locate the one nonzero degree

For $\lambda$ dominant integral, the Ext from $M(w\cdot\lambda)$ to $L(\lambda)$ has dimension one in degree $\ell(w)$. The local instances supply projective resolutions and the Ext construction in category O.

~~~lean
section
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt

example (h : DominantIntegral H Δ lam) (w : (rootSystem H).weylGroup) :
    Module.finrank K
      (Abelian.Ext
        (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam))
        (NativeVermaExtensions.simpleObj H Δ lam)
        (Weight.weylLength H Δ w)) = 1 := by
  rw [DominantExt.rank H Δ lam h w, ite_eq_left rfl]
end
~~~

The general rank theorem has a conditional right side. Substituting the length makes its equality test reflexive.

## 7. A self-dual projective on all walls

Consider the label $-\rho$. Its shifted weight is zero. Every positive coroot evaluation is therefore zero, excluding every strictly positive integer. Apply the general self-duality criterion to this singular label.

~~~lean
section
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat

example :
    let P := ProjectiveClassification.P H Δ (-Center.rho H Δ)
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op P) ≅ P) := by
  let B := Weight.RationalRootBaseTransport.base (rootSystem H) Δ
  apply (TranslationRootCosetSingleWall.projective_self_dual_iff
    H Δ (-Center.rho H Δ) B).mpr
  intro a _ n hn
  rw [neg_add_cancel, LinearMap.zero_apply]
  exact Ne.symm (Nat.cast_ne_zero.mpr hn.ne')
end

end BGG.Walkthrough
~~~

The auxiliary root base is obtained by restriction to rational scalars. `Nonempty` records existence of an isomorphism without choosing a distinguished one.
