import BGG.CategoryO.TranslationWallVermaHead
import BGG.Verma.SimpleHom
import Mathlib.RingTheory.Jacobson.Radical

/-! The ordered, nonsplit two-Verma sequence for reverse translation from one integral wall. -/
noncomputable section
namespace BGG.TranslationWallVermaSequence
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence TranslationReverseVerma
open TranslationVermaFiltration
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 1000000

/-- A submodule and its quotient give their actual short exact sequence. -/
theorem exact_from_subquotient {R M A B : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P Q : Submodule R M) (hQ : Q = ⊤) (e₀ : P ≃ₗ[R] A)
    (e₁ : (Q ⧸ P.comap Q.subtype) ≃ₗ[R] B) :
    ∃ i : A →ₗ[R] M, ∃ p : M →ₗ[R] B,
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p := by
  let J := (LinearEquiv.ofTop Q hQ).symm
  let C := P.comap Q.subtype
  let i := P.subtype.comp e₀.symm.toLinearMap
  let p := e₁.toLinearMap.comp (C.mkQ.comp J.toLinearMap)
  refine ⟨i,p,P.subtype_injective.comp e₀.symm.injective,
    e₁.surjective.comp (C.mkQ_surjective.comp J.surjective),?_⟩
  have hiRange : i.range = P := by
    change LinearMap.range (P.subtype.comp e₀.symm.toLinearMap) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e₀.symm.surjective,
      Submodule.map_top, Submodule.range_subtype]
  have hpKer : p.ker = P := by
    ext x
    rw [LinearMap.mem_ker]
    change e₁ (C.mkQ (J x)) = 0 ↔ x ∈ P
    constructor
    · intro hx
      have hq : C.mkQ (J x) = 0 := e₁.injective (hx.trans (map_zero _).symm)
      exact (Submodule.Quotient.mk_eq_zero C).mp hq
    · intro hx
      have hq : C.mkQ (J x) = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hx
      rw [hq,map_zero]
  exact LinearMap.exact_iff.mpr (hpKer.trans hiRange.symm)

/-- The actual nonsplit sequence of Verma modules obtained by reversing a single-wall translation. -/
theorem exists_nonsplit_sequence (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (sidx : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hs : (rationalPairing H).coroot' sidx (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = sidx)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ sidx) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let ψ := Center.centralCharacter H Δ mu
    let A := blockVerma H Δ ψ (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj A
    let lower := Verma.Space H Δ (Center.dotAction H Δ w.val lam)
    let upper := Verma.Space H Δ (Center.dotAction H Δ (w * weylSimple H Δ sidx).val lam)
    ∃ i : upper →ₗ[U] N.obj, ∃ p : N.obj →ₗ[U] lower,
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      ¬ ∃ r : N.obj →ₗ[U] upper, r.comp i = LinearMap.id := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let ψ := Center.centralCharacter H Δ mu
  let s := weylSimple H Δ sidx
  let v := w*s
  let η := Center.dotAction H Δ w.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let A := blockVerma H Δ ψ (Center.dotAction H Δ w.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj A
  obtain ⟨F,hF,hFsupport⟩ := exists_fiber_flag H Δ _ lam mu hl hm hf w
  have hpair (u : W) : Center.dotAction H Δ u.val mu = Center.dotAction H Δ w.val mu ↔
      u = w ∨ u = v := TranslationSingleWall.fiber_iff H Δ lam mu hd hm sidx hf.2.1 hs hu w u
  have hηζ : η ≠ ζ := by
    intro he
    have hv : w = v := dominant_weylDot_injective H Δ hd he
    change weylLength H Δ v < weylLength H Δ w at hw
    rw [← hv] at hw
    exact (lt_irrefl _ hw)
  have hη : F.multiplicity η = 1 := by simpa only [η,ite_true] using hF w
  have hζ : F.multiplicity ζ = 1 := by
    have he := ((hpair v).mpr (Or.inr rfl)).symm
    simpa only [ζ,he,ite_true] using hF v
  have labels (j : Fin F.length) : F.label j = η ∨ F.label j = ζ := by
    have hpos : F.multiplicity (F.label j) ≠ 0 := by
      letI : Nonempty {k : Fin F.length // F.label k = F.label j} := ⟨⟨j,rfl⟩⟩
      exact ne_of_gt (Nat.card_pos (α := {k : Fin F.length // F.label k = F.label j}))
    obtain ⟨u,he⟩ := hFsupport (F.label j) hpos
    have hsame : Center.dotAction H Δ u.val mu = Center.dotAction H Δ w.val mu := by
      by_contra hn
      exact hpos (by rw [← he,hF,if_neg (Ne.symm hn)])
    rcases (hpair u).mp hsame with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  obtain ⟨a,ha⟩ := Nat.card_eq_one_iff_exists.mp hη
  obtain ⟨b,hb⟩ := Nat.card_eq_one_iff_exists.mp hζ
  have hab : a.val ≠ b.val := fun he => hηζ
    (a.property.symm.trans ((congrArg F.label he).trans b.property))
  have hlen : F.length = 2 := by
    have hc : Nat.card (Fin F.length) = 2 := Nat.card_eq_two_iff.mpr ⟨a.val,b.val,hab,by
      ext j
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
      rcases labels j with hj | hj
      · exact Or.inl (congrArg Subtype.val (ha ⟨j,hj⟩))
      · exact Or.inr (congrArg Subtype.val (hb ⟨j,hj⟩))⟩
    simpa using hc
  let j₀ : Fin F.length := ⟨0,by omega⟩
  let j₁ : Fin F.length := ⟨1,by omega⟩
  let C := (F.step 1).comap (F.step 2).subtype
  have htop : F.step 2 = ⊤ := F.step_eq_top (by omega)
  let J : N.obj ≃ₗ[U] F.step 2 := (LinearEquiv.ofTop (F.step 2) htop).symm
  let topMap := (F.factor j₁).toLinearMap.comp (C.mkQ.comp J.toLinearMap)
  have topSurj : Function.Surjective topMap :=
    (F.factor j₁).surjective.comp (C.mkQ_surjective.comp J.surjective)
  have topLabel : F.label j₁ = η := by
    rcases labels j₁ with h | h
    · exact h
    · have hex : ∃ t : N.obj →ₗ[U] Verma.Space H Δ ζ, Function.Surjective t := by
        rw [← h]
        exact ⟨topMap,topSurj⟩
      obtain ⟨t,ht⟩ := hex
      obtain ⟨x,hx⟩ := ht (Verma.generator H Δ ζ)
      have hmem := TranslationWallVermaHead.range_le_radical_at_paired_label H Δ lam mu hd hm sidx hf hs hu A w hw t
        (show Verma.generator H Δ ζ ∈ t.range from ⟨x,hx⟩)
      exact (Verma.simpleGenerator_ne_zero H Δ ζ ((Submodule.Quotient.mk_eq_zero _).mpr hmem)).elim
  have bottomLabel : F.label j₀ = ζ := by
    rcases labels j₀ with h | h
    · have he : j₀ = j₁ := (congrArg Subtype.val (ha ⟨j₀,h⟩)).trans
        (congrArg Subtype.val (ha ⟨j₁,topLabel⟩)).symm
      exact (Nat.zero_ne_one (congrArg Fin.val he)).elim
    · exact h
  let e₀ : F.step 1 ≃ₗ[U] Verma.Space H Δ ζ := by
    rw [← bottomLabel]
    have hb : (F.step 0).comap (F.step 1).subtype = ⊥ := by
      rw [F.zero, Submodule.comap_bot, Submodule.ker_subtype]
    exact (Submodule.quotEquivOfEqBot _ hb).symm.trans (F.factor j₀)
  let e₁ : (F.step 2 ⧸ C) ≃ₗ[U] Verma.Space H Δ η := by
    rw [← topLabel]
    exact F.factor j₁
  obtain ⟨i,p,hi,hp,he⟩ := exact_from_subquotient (F.step 1) (F.step 2) htop e₀ e₁
  refine ⟨i,p,hi,hp,he,?_⟩
  rintro ⟨r,hr⟩
  have hv : r (i (Verma.generator H Δ ζ)) = Verma.generator H Δ ζ :=
    DFunLike.congr_fun hr (Verma.generator H Δ ζ)
  have hmem := TranslationWallVermaHead.range_le_radical_at_paired_label H Δ lam mu hd hm sidx hf hs hu A w hw r
    (show Verma.generator H Δ ζ ∈ r.range from ⟨_,hv⟩)
  exact Verma.simpleGenerator_ne_zero H Δ ζ ((Submodule.Quotient.mk_eq_zero _).mpr hmem)

/-- The reverse-translated wall Verma has the surviving simple head and is indecomposable. -/
theorem head_and_indecomposable (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (sidx : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hs : (rationalPairing H).coroot' sidx (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ j : Δ.support, (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → j = sidx)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ sidx) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj A
    Nonempty ((N.obj ⧸ Module.jacobson U N.obj) ≃ₗ[U] Verma.SimpleQuotient H Δ (Center.dotAction H Δ w.val lam)) ∧
      ModuleIndecomposable U N.obj := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj A
  let v := w * weylSimple H Δ sidx
  let η := Center.dotAction H Δ w.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let B := Verma.maximalSubmodule H Δ η
  obtain ⟨i,p,_,hp,he,_⟩ := exists_nonsplit_sequence H Δ lam mu hd hm sidx hf hs hu w hw
  let q := B.mkQ.comp p
  have hq : Function.Surjective q := B.mkQ_surjective.comp hp
  letI : IsSimpleModule U (Verma.SimpleQuotient H Δ η) := Verma.simpleQuotient_isSimple H Δ η
  letI : Nontrivial (Verma.SimpleQuotient H Δ η) := IsSimpleModule.nontrivial U _
  have hqm : IsCoatom q.ker := LinearMap.isCoatom_ker_of_surjective hq
  have hqker : q.ker = B.comap p := by
    ext x
    change B.mkQ (p x) = 0 ↔ p x ∈ B
    exact Submodule.Quotient.mk_eq_zero B
  have unique (Q : Submodule U N.obj) (hQ : IsCoatom Q) : Q = q.ker := by
    let D : CentralCategory H Δ χ := ⟨ModuleCat.of U (N.obj ⧸ Q),
      centralBlockProperty_quotient H Δ χ N.obj N.property Q⟩
    obtain ⟨t,⟨e⟩⟩ := simple_is_orbit H Δ lam D (isSimpleModule_iff_isCoatom.mpr hQ)
    let f : N.obj →ₗ[U] (orbitSimple H Δ lam t).obj := e.hom.hom.hom.comp Q.mkQ
    have hfi : f.comp i = 0 := by
      by_contra hn
      have ht := Verma.eq_of_hom_simple_ne_zero H Δ ζ (Center.dotAction H Δ t.val lam) (f.comp i) hn
      have ht' : v = t := dominant_weylDot_injective H Δ hd ht
      subst t
      have hz := TranslationWallVermaHead.paired_forward_isZero H Δ lam mu hd hm sidx hf hs hu w hw
      have hf0 : f = 0 := TranslationWallVermaHead.hom_eq_zero_of_isZero_forward H Δ lam mu hl hm A v hz f
      exact hn (by rw [hf0,LinearMap.zero_comp])
    have hinj : Function.Injective e.hom.hom.hom := (centralCategory_mono_iff_injective H Δ χ e.hom).mp inferInstance
    have hker : p.ker ≤ Q := by
      rw [LinearMap.exact_iff.mp he]
      rintro _ ⟨x,rfl⟩
      have hz : e.hom.hom.hom (Q.mkQ (i x)) = 0 := DFunLike.congr_fun hfi x
      exact (Submodule.Quotient.mk_eq_zero Q).mp (hinj (hz.trans (map_zero _).symm))
    have hmap : (Q.map p).comap p = Q := Submodule.comap_map_eq_self hker
    have hproper : Q.map p ≠ ⊤ := by
      intro ht
      rw [ht, Submodule.comap_top] at hmap
      exact hQ.ne_top hmap.symm
    have hle : Q ≤ q.ker := by
      rw [hqker, ← hmap]
      exact Submodule.comap_mono (Verma.proper_le_maximalSubmodule H Δ η _ hproper)
    exact ((hQ.le_iff_eq hqm.ne_top).mp hle).symm
  have hrad : Module.jacobson U N.obj = q.ker :=
    le_antisymm (sInf_le hqm) (le_sInf fun Q hQ => le_of_eq (unique Q hQ).symm)
  refine ⟨?_, hq.nontrivial, ?_⟩
  · rw [hrad]
    exact ⟨q.quotKerEquivOfSurjective hq⟩
  · have hO : IsInCategoryO K L H (nPos H Δ) N.obj := N.property.1
    letI : IsNoetherian U N.obj := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hO.isFiniteLength H Δ)).1
    intro S T hST
    by_cases hS : S = ⊤
    · exact Or.inr (eq_bot_of_top_isCompl (hS ▸ hST))
    by_cases hT : T = ⊤
    · exact Or.inl (eq_bot_of_isCompl_top (hT ▸ hST))
    obtain ⟨Q,hQ,hSQ⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
    obtain ⟨R,hR,hTR⟩ := (eq_top_or_exists_le_coatom T).resolve_left hT
    rw [unique Q hQ] at hSQ
    rw [unique R hR] at hTR
    exact (hqm.ne_top (top_unique (hST.sup_eq_top ▸ sup_le hSQ hTR))).elim

end BGG.TranslationWallVermaSequence
