import BGG.CategoryO.TranslationReverseVerma
import BGG.CategoryO.StandardFiltrationCharacter
import BGG.Weight.DominantDotBruhat

/-! The actual reverse-translated Verma character is the finite sum over its fiber. -/
noncomputable section
namespace BGG.TranslationReverseCharacter
open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

/-- The original character formula for translation out of an integral face closure,
with a dominant integral source and therefore trivial source stabilizer. -/
theorem character_eq_sum (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup) :
    let W := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam
      (Center.integralWeight_sub H Δ (Center.integralWeight_of_dominantIntegral H Δ hd) hm)).obj W
    letI := Center.rootAutomorphism_finite (rootSystem H)
    let fiber := {v : (rootSystem H).weylGroup // Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu}
    letI := Fintype.ofFinite fiber
    BGG.formalCharacter H N.obj =
      ∑ v : fiber, Verma.formalCharacter H Δ (Center.dotAction H Δ v.val.val lam) := by
  classical
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let W := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj W
  letI := Center.rootAutomorphism_finite (rootSystem H)
  let fiber := {v : (rootSystem H).weylGroup // Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu}
  letI := Fintype.ofFinite fiber
  obtain ⟨F,hF,hs⟩ := TranslationReverseVerma.exists_fiber_flag H Δ B lam mu hl hm hf w
  have h (i : Fin F.length) : ∃ v : fiber, Center.dotAction H Δ v.val.val lam = F.label i := by
    have hp : 0 < F.multiplicity (F.label i) := by
      change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
      rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
      exact ⟨⟨i,rfl⟩⟩
    obtain ⟨v,hv⟩ := hs (F.label i) (ne_of_gt hp)
    have he : Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu := by
      by_contra hn
      rw [← hv, hF, if_neg hn] at hp
      omega
    exact ⟨⟨v,he⟩,hv⟩
  choose f he using h
  have hu (v : fiber) : ∃! i : Fin F.length, F.label i = Center.dotAction H Δ v.val.val lam := by
    have hc : Nat.card {i : Fin F.length // F.label i = Center.dotAction H Δ v.val.val lam} = 1 := by
      change F.multiplicity _ = 1
      rw [hF, if_pos v.property]
    obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
    exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (hu (f i)).unique (he i).symm (hij.symm ▸ (he j).symm)
    · intro v
      obtain ⟨i,hi,_⟩ := hu v
      exact ⟨i,Subtype.ext (Weight.dominant_weylDot_injective H Δ hd ((he i).trans hi))⟩
  let e : Fin F.length ≃ fiber := Equiv.ofBijective f hb
  exact (F.verma_character H Δ N.property.1).trans
    (Fintype.sum_equiv e _ _ (fun i => congrArg (Verma.formalCharacter H Δ) (he i).symm))

end BGG.TranslationReverseCharacter
