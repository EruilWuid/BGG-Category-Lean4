import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A leading-monomial proof of left Noetherianity for PBW-type algebras. -/
noncomputable section
namespace BGG.Enveloping.LeadingNoetherian
open MvPolynomial
open scoped MonomialOrder
variable {K A σ : Type*} [Field K] [Ring A] [Algebra K A]
  (m : MonomialOrder σ) (e : A ≃ₗ[K] MvPolynomial σ K)

/-- Exponents occurring as leading degrees of nonzero elements of a left ideal. -/
def leadingDegrees (I : Ideal A) : Set (σ →₀ ℕ) :=
  {d | ∃ x ∈ I, x ≠ 0 ∧ m.degree (e x) = d}

/-- The commutative monomial ideal attached to a possibly noncommutative left ideal. -/
def initialIdeal (I : Ideal A) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun d => monomial d (1 : K)) '' leadingDegrees m e I)

theorem initialIdeal_mono : Monotone (initialIdeal m e) := by
  intro I J h
  apply Ideal.span_mono
  apply Set.image_mono
  rintro d ⟨x,hx,h0,hd⟩
  exact ⟨x,h hx,h0,hd⟩

theorem monomial_degree_mem_initialIdeal (I : Ideal A) {x : A} (hx : x ∈ I) (h0 : x ≠ 0) :
    monomial (m.degree (e x)) (1 : K) ∈ initialIdeal m e I :=
  Ideal.subset_span ⟨_, ⟨x,hx,h0,rfl⟩,rfl⟩

theorem exists_degree_le_of_mem_initialIdeal (I : Ideal A) (d : σ →₀ ℕ)
    (hd : monomial d (1 : K) ∈ initialIdeal m e I) :
    ∃ x ∈ I, x ≠ 0 ∧ m.degree (e x) ≤ d := by
  classical
  have h := (MvPolynomial.mem_ideal_span_monomial_image.mp hd) d (by simp [coeff_monomial])
  obtain ⟨c,⟨x,hx,h0,rfl⟩,hc⟩ := h
  exact ⟨x,hx,h0,hc⟩

/-- Equal top degrees can be cancelled over a field, leaving zero or a smaller degree. -/
theorem degree_cancel {p q : MvPolynomial σ K} (hq : q ≠ 0)
    (hd : m.degree q = m.degree p) :
    p - (m.leadingCoeff p / m.leadingCoeff q) • q = 0 ∨
      m.degree (p - (m.leadingCoeff p / m.leadingCoeff q) • q) ≺[m] m.degree p := by
  classical
  by_cases hz : p - (m.leadingCoeff p / m.leadingCoeff q) • q = 0
  · exact Or.inl hz
  right
  apply lt_of_le_of_ne
  · exact m.degree_sub_le.trans (max_le le_rfl (by simpa [hd] using
      (m.degree_smul_le (r := m.leadingCoeff p / m.leadingCoeff q) (f := q))))
  · intro heq
    have heq' := m.toSyn.injective heq
    have hn := m.degree_mem_support hz
    rw [heq', mem_support_iff] at hn
    apply hn
    simp only [coeff_sub, coeff_smul, smul_eq_mul]
    change m.leadingCoeff p - (m.leadingCoeff p / m.leadingCoeff q) * q.coeff (m.degree p) = 0
    rw [← hd]
    change m.leadingCoeff p - (m.leadingCoeff p / m.leadingCoeff q) * m.leadingCoeff q = 0
    rw [div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hq), sub_self]

end BGG.Enveloping.LeadingNoetherian
namespace BGG.Enveloping.LeadingNoetherian
open MvPolynomial
open scoped MonomialOrder
variable {K A σ : Type*} [Field K] [Ring A] [Algebra K A]
  (m : MonomialOrder σ) (e : A ≃ₗ[K] MvPolynomial σ K)
  (shift : (σ →₀ ℕ) → A)
  (hdeg : ∀ d x, x ≠ 0 → m.degree (e (shift d * x)) = d + m.degree (e x))
  (hlc : ∀ d x, x ≠ 0 → m.leadingCoeff (e (shift d * x)) = m.leadingCoeff (e x))

include hdeg hlc in
/-- Initial ideals reflect equality along inclusions: induction cancels the largest monomial. -/
theorem eq_of_le_of_initialIdeal_eq {I J : Ideal A} (hIJ : I ≤ J)
    (hinit : initialIdeal m e I = initialIdeal m e J) : I = J := by
  classical
  apply le_antisymm hIJ
  have hmain : ∀ d : m.syn, ∀ x : A, x ∈ J → m.toSyn (m.degree (e x)) = d → x ∈ I := by
    intro d
    induction d using WellFoundedLT.induction with
    | _ d ih =>
      intro x hx he
      by_cases h0 : x = 0
      · simp [h0]
      have hmon : monomial (m.degree (e x)) (1 : K) ∈ initialIdeal m e I := by
        rw [hinit]
        exact monomial_degree_mem_initialIdeal m e J hx h0
      obtain ⟨b,hb,hb0,hbd⟩ := exists_degree_le_of_mem_initialIdeal m e I _ hmon
      let q := shift (m.degree (e x) - m.degree (e b)) * b
      have hqI : q ∈ I := I.mul_mem_left _ hb
      have hqd : m.degree (e q) = m.degree (e x) := by
        dsimp [q]
        rw [hdeg _ _ hb0, tsub_add_cancel_of_le hbd]
      have hqc : m.leadingCoeff (e q) = m.leadingCoeff (e b) := hlc _ _ hb0
      have hq0 : e q ≠ 0 := by
        apply m.leadingCoeff_ne_zero_iff.mp
        rw [hqc]
        exact m.leadingCoeff_ne_zero_iff.mpr (by simpa using hb0)
      let r := m.leadingCoeff (e x) / m.leadingCoeff (e q)
      have hrI : r • q ∈ I := I.smul_of_tower_mem r hqI
      have hyJ : x - r • q ∈ J := J.sub_mem hx (hIJ hrI)
      have hpoly : e (x-r • q) = e x-r • e q := by simp
      have hyI : x-r • q ∈ I := by
        rcases degree_cancel m hq0 hqd with hz | hlt
        · have hy0 : x-r • q = 0 := e.injective (by simpa [r, hpoly] using hz)
          simp [hy0]
        · apply ih (m.toSyn (m.degree (e (x-r • q)))) _ (x-r • q) hyJ rfl
          simpa [hpoly, r, ← he] using hlt
      have := I.add_mem hyI hrI
      simpa using this
  intro x hx
  exact hmain _ x hx rfl

include hdeg hlc in
/-- The leading-monomial map strictly preserves inclusion of left ideals. -/
theorem initialIdeal_strictMono : StrictMono (initialIdeal m e) := by
  intro I J h
  refine lt_of_le_of_ne (initialIdeal_mono m e h.le) ?_
  intro heq
  exact h.ne (eq_of_le_of_initialIdeal_eq m e shift hdeg hlc h.le heq)

include hdeg hlc in
/-- A finite-variable PBW leading-shift structure implies left Noetherianity. -/
theorem isNoetherianRing_of_leading_shifts [Finite σ] : IsNoetherianRing A := by
  have : IsNoetherianRing K := inferInstance
  have : IsNoetherianRing (MvPolynomial σ K) := inferInstance
  have : WellFoundedGT (Ideal (MvPolynomial σ K)) := IsNoetherian.wf inferInstance
  apply isNoetherianRing_iff.mpr
  apply isNoetherian_iff.mpr
  exact (initialIdeal_strictMono m e shift hdeg hlc).wellFoundedGT

end BGG.Enveloping.LeadingNoetherian


