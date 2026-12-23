import BGG.Center.CartanCoordinates
import BGG.Enveloping.FiltrationFinite
import BGG.Lie.RootProjection
import BGG.Enveloping.AssociatedPolynomial

noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I J : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

@[simp] theorem harishChandraProjection_negative_mul (x : nNeg H Δ)
    (u : UniversalEnvelopingAlgebra K L) :
    harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K (x : L) * u) = 0 := by
  have he := PBWProjection.projection_left (envelopingMap (nNeg H Δ).incl)
    (envelopingMap (bPos H Δ).incl) augmentation (borelCartanEnveloping H Δ)
    (negativeBorelPBWEquiv H Δ) (negativeBorelPBWEquiv_tmul H Δ)
    (UniversalEnvelopingAlgebra.ι K x) u
  simpa only [harishChandraProjection, envelopingMap_iota, LieSubalgebra.coe_incl, augmentation_iota, zero_smul] using he

@[simp] theorem harishChandraProjection_mul_borel (u : UniversalEnvelopingAlgebra K L)
    (y : bPos H Δ) :
    harishChandraProjection H Δ (u * UniversalEnvelopingAlgebra.ι K (y : L)) =
      harishChandraProjection H Δ u * UniversalEnvelopingAlgebra.ι K (borelCartan H Δ y) := by
  have he := PBWProjection.projection_right (envelopingMap (nNeg H Δ).incl)
    (envelopingMap (bPos H Δ).incl) augmentation (borelCartanEnveloping H Δ)
    (negativeBorelPBWEquiv H Δ) (negativeBorelPBWEquiv_tmul H Δ)
    u (UniversalEnvelopingAlgebra.ι K y)
  simpa only [harishChandraProjection, envelopingMap_iota, LieSubalgebra.coe_incl, borelCartanEnveloping] using he

/-- The actual HC projection preserves word degree, for arbitrary bases on
both source and Cartan. This follows from triangular PBW and the degree drop
of commutators, rather than an assumed filtered structure. -/
theorem harishChandraProjection_mem_wordFiltration
    (b : Basis I K L) (bH : Basis J K H) (d : ℕ)
    {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ wordFiltration b d) :
    harishChandraProjection H Δ u ∈ wordFiltration bH d := by
  induction d generalizing u with
  | zero =>
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp only [hw0, word_nil, harishChandraProjection_one]
      exact one_mem_wordFiltration bH 0
    | zero => simpa using (wordFiltration bH 0).zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using (wordFiltration bH 0).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (wordFiltration bH 0).smul_mem r hx
  | succ d ih =>
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      cases w with
      | nil => simpa only [word_nil, harishChandraProjection_one] using one_mem_wordFiltration bH (d+1)
      | cons i w =>
        have hw' : word b w ∈ wordFiltration b d := word_mem_filtration b w (by simpa using hw)
        obtain ⟨⟨x,y⟩, hxy⟩ := (negativeBorelEquiv H Δ).surjective (b i)
        have hb : b i = (x : L) + (y : L) := by simpa only [negativeBorelEquiv_apply] using hxy.symm
        have hc : UniversalEnvelopingAlgebra.ι K (y : L) * word b w -
            word b w * UniversalEnvelopingAlgebra.ι K (y : L) ∈ wordFiltration b d :=
          adjoint_mem_wordFiltration b d y hw'
        have hhc := wordFiltration_mono bH (Nat.le_succ d) (ih hc)
        have hmul := mul_mem_wordFiltration bH (ih hw')
          (iota_mem_wordFiltration bH (borelCartan H Δ y))
        have he : harishChandraProjection H Δ (word b (i :: w)) =
            harishChandraProjection H Δ
              (UniversalEnvelopingAlgebra.ι K (y : L) * word b w -
                word b w * UniversalEnvelopingAlgebra.ι K (y : L)) +
              harishChandraProjection H Δ (word b w) *
                UniversalEnvelopingAlgebra.ι K (borelCartan H Δ y) := by
          rw [word_cons, hb, map_add, add_mul, map_add, harishChandraProjection_negative_mul,
            zero_add, map_sub, harishChandraProjection_mul_borel]
          abel
        rw [he]
        exact (wordFiltration bH (d+1)).add_mem hhc hmul
    | zero => simpa using (wordFiltration bH (d+1)).zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using (wordFiltration bH (d+1)).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (wordFiltration bH (d+1)).smul_mem r hx




/-- The linear Cartan component obtained directly from n- plus the upper Borel. -/
def triangularCartanProjection : L →ₗ[K] H :=
  (borelCartan H Δ).toLinearMap.comp
    ((LinearMap.snd K (nNeg H Δ) (bPos H Δ)).comp (negativeBorelEquiv H Δ).symm.toLinearMap)

/-- The error in pushing one Lie generator through a word is lower degree. -/
theorem harishChandraProjection_iota_mul_sub
    (b : Basis I K L) (bH : Basis J K H) (d : ℕ) (x : L)
    {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ wordFiltration b d) :
    harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K x * u) -
      harishChandraProjection H Δ u *
        UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ x) ∈ wordFiltration bH d := by
  obtain ⟨⟨xn,xb⟩, rfl⟩ := (negativeBorelEquiv H Δ).surjective x
  have hc := harishChandraProjection_mem_wordFiltration H Δ b bH d
    (adjoint_mem_wordFiltration b d (xb : L) hu)
  have hp : triangularCartanProjection H Δ ((negativeBorelEquiv H Δ) (xn,xb)) =
      borelCartan H Δ xb := by
    change borelCartan H Δ (((negativeBorelEquiv H Δ).symm ((negativeBorelEquiv H Δ) (xn,xb))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hp, negativeBorelEquiv_apply, map_add, add_mul, map_add,
    harishChandraProjection_negative_mul, zero_add]
  simpa only [map_sub, harishChandraProjection_mul_borel] using hc

@[simp] theorem harishChandraProjection_iota (x : L) :
    harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ x) := by
  obtain ⟨⟨xn,xb⟩, rfl⟩ := (negativeBorelEquiv H Δ).surjective x
  have hp : triangularCartanProjection H Δ ((negativeBorelEquiv H Δ) (xn,xb)) =
      borelCartan H Δ xb := by
    change borelCartan H Δ (((negativeBorelEquiv H Δ).symm ((negativeBorelEquiv H Δ) (xn,xb))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hp, negativeBorelEquiv_apply, map_add, map_add]
  have hn := harishChandraProjection_negative_mul H Δ xn 1
  have hb := harishChandraProjection_mul_borel H Δ 1 xb
  have hn' : harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K (xn : L)) = 0 := by
    simpa only [mul_one] using hn
  have hb' : harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K (xb : L)) =
      UniversalEnvelopingAlgebra.ι K (borelCartan H Δ xb) := by
    simpa only [one_mul, harishChandraProjection_one] using hb
  rw [hn', hb', zero_add]

/-- The commutative Cartan product attached to the letters of a source word. -/
def projectedWord (b : Basis I K L) (w : List I) : UniversalEnvelopingAlgebra K H :=
  (w.map fun i => UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i))).prod

@[simp] theorem projectedWord_nil (b : Basis I K L) : projectedWord H Δ b [] = 1 := rfl
@[simp] theorem projectedWord_cons (b : Basis I K L) (i : I) (w : List I) :
    projectedWord H Δ b (i :: w) =
      UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i)) * projectedWord H Δ b w := rfl

/-- The highest symbol of HC on any word is the product of its Cartan components. -/
theorem harishChandraProjection_word_sub_projectedWord
    (b : Basis I K L) (bH : Basis J K H) (w : List I) (d : ℕ) (hw : w.length ≤ d+1) :
    harishChandraProjection H Δ (word b w) - projectedWord H Δ b w ∈ wordFiltration bH d := by
  induction w generalizing d with
  | nil => simp
  | cons i w ih =>
    cases w with
    | nil => simp only [word_cons, word_nil, mul_one, projectedWord_cons, projectedWord_nil,
        harishChandraProjection_iota, sub_self, Submodule.zero_mem]
    | cons j w =>
      have hlen : (j :: w).length ≤ d := by simpa using hw
      have hc := harishChandraProjection_iota_mul_sub H Δ b bH d (b i)
        (word_mem_filtration b (j :: w) hlen)
      have hi := ih (d-1) (by simp only [List.length_cons] at hw ⊢; omega)
      have hm := mul_mem_wordFiltration bH hi
        (iota_mem_wordFiltration bH (triangularCartanProjection H Δ (b i)))
      have hm' : (harishChandraProjection H Δ (word b (j :: w)) - projectedWord H Δ b (j :: w)) *
          UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i)) ∈ wordFiltration bH d :=
        wordFiltration_mono bH (by simp only [List.length_cons] at hw; omega) hm
      have he : harishChandraProjection H Δ (word b (i :: j :: w)) - projectedWord H Δ b (i :: j :: w) =
          (harishChandraProjection H Δ (UniversalEnvelopingAlgebra.ι K (b i) * word b (j :: w)) -
            harishChandraProjection H Δ (word b (j :: w)) *
              UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i))) +
          (harishChandraProjection H Δ (word b (j :: w)) - projectedWord H Δ b (j :: w)) *
              UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i)) := by
        rw [word_cons, projectedWord_cons, sub_mul,
          cartanEnveloping_mul_comm H Δ
            (UniversalEnvelopingAlgebra.ι K (triangularCartanProjection H Δ (b i)))]
        abel
      rw [he]
      exact (wordFiltration bH d).add_mem hc hm'




/-- A bounded total-degree subspace, convenient for filtered comparisons. -/
def polynomialDegreeLE (σ : Type*) (d : ℕ) : Submodule K (MvPolynomial σ K) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' hp hq := (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' r p hp := (MvPolynomial.totalDegree_smul_le r p).trans hp

/-- Cartan coordinate polynomials of Lie generators have degree at most one. -/
theorem cartanPolynomialGenerator_degree (h : H) :
    (cartanPolynomialGenerator H Δ h).totalDegree ≤ 1 := by
  apply basis_map_mem (cartanBasis H Δ) (cartanPolynomialGenerator H Δ)
    (polynomialDegreeLE Δ.support 1)
  intro i
  change (((cartanBasis H Δ).constr K MvPolynomial.X) (cartanBasis H Δ i)).totalDegree ≤ 1
  rw [Basis.constr_basis, MvPolynomial.totalDegree_X]

/-- Cartan polynomial coordinates preserve the word filtration for any Cartan basis. -/
theorem cartanPolynomial_totalDegree_le (bH : Basis J K H) (d : ℕ)
    {u : UniversalEnvelopingAlgebra K H} (hu : u ∈ wordFiltration bH d) :
    (cartanPolynomial H Δ u).totalDegree ≤ d := by
  change cartanPolynomial H Δ u ∈ polynomialDegreeLE Δ.support d
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    have hd : (cartanPolynomial H Δ (word bH w)).totalDegree ≤ w.length := by
      clear hw
      induction w with
      | nil => simp only [word_nil, map_one, MvPolynomial.totalDegree_one, List.length_nil, le_refl]
      | cons i w ih =>
        rw [word_cons, map_mul, cartanPolynomial_iota]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by have hi := cartanPolynomialGenerator_degree H Δ (bH i); simp only [List.length_cons]; omega)
    exact hd.trans hw
  | zero => simpa only [map_zero] using (polynomialDegreeLE Δ.support d).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (polynomialDegreeLE Δ.support d).add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using (polynomialDegreeLE Δ.support d).smul_mem r hx

/-- Substitute the Cartan component of each source basis vector. -/
def projectedPolynomial {n : ℕ} (b : Basis (Fin n) K L) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial Δ.support K :=
  MvPolynomial.aeval (fun i => cartanPolynomialGenerator H Δ (triangularCartanProjection H Δ (b i)))

/-- Evaluation of a word's commutative monomial is the corresponding product. -/
theorem aeval_wordExponent {n : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin n → A) (w : List (Fin n)) :
    MvPolynomial.aeval f (MvPolynomial.monomial (wordExponent w) (1 : K)) = (w.map f).prod := by
  induction w with
  | nil => simp [wordExponent]
  | cons i w ih =>
    have he : wordExponent (i :: w) = wordExponent w + Finsupp.single i 1 := by
      rw [show i :: w = [i] ++ w from rfl, wordExponent_append, add_comm]
      simp [wordExponent]
    rw [he, MvPolynomial.monomial_add_single, pow_one, map_mul, MvPolynomial.aeval_X, ih]
    simp only [List.map_cons, List.prod_cons, mul_comm]

theorem projectedPolynomial_orderedWord {n : ℕ} (b : Basis (Fin n) K L) (w : OrderedWord n) :
    projectedPolynomial H Δ b (polynomialCoordinates b (word b w.val)) =
      cartanPolynomial H Δ (projectedWord H Δ b w.val) := by
  rw [polynomialCoordinates_orderedWord]
  change MvPolynomial.aeval _ _ = _
  rw [aeval_wordExponent]
  simp only [projectedWord, map_list_prod, List.map_map, Function.comp_def, cartanPolynomial_iota]

/-- HC and the commutative Cartan substitution agree modulo lower degree.
This is the top-symbol projection bridge, before choosing root coordinates. -/
theorem harishChandraProjection_polynomial_top {n : ℕ} (b : Basis (Fin n) K L)
    (d : ℕ) {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ wordFiltration b (d+1)) :
    (cartanPolynomial H Δ (harishChandraProjection H Δ u) -
      projectedPolynomial H Δ b (polynomialCoordinates b u)).totalDegree ≤ d := by
  change cartanPolynomial H Δ (harishChandraProjection H Δ u) -
      projectedPolynomial H Δ b (polynomialCoordinates b u) ∈ polynomialDegreeLE Δ.support d
  rw [wordFiltration_eq_ordered_span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    rw [projectedPolynomial_orderedWord, ← map_sub]
    exact cartanPolynomial_totalDegree_le H Δ (cartanBasis H Δ) d
      (harishChandraProjection_word_sub_projectedWord H Δ b (cartanBasis H Δ) w.val d hw)
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add, add_sub_add_comm] using (polynomialDegreeLE Δ.support d).add_mem hx hy
  | smul r x _ hx =>
    simpa only [map_smul, ← smul_sub] using (polynomialDegreeLE Δ.support d).smul_mem r hx

end BGG.Center

