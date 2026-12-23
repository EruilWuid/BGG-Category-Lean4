import BGG.Center.SymbolReindex

/-! Exact PBW-degree cancellation and normalization under reflection transfer. -/
noncomputable section
namespace BGG.Verma
open Module BGG.PBW BGG.Center
variable {K N : Type*} [Field K] [LieRing N] [LieAlgebra K N]
variable {n : ℕ} (b : Basis (Fin n) K N)
local notation "U" => UniversalEnvelopingAlgebra K N

/-- A power of a genuine Lie generator has its expected filtration bound. -/
theorem iota_pow_mem_wordFiltration (x : N) (q : ℕ) :
    (UniversalEnvelopingAlgebra.ι K x)^q ∈ wordFiltration b q := by
  induction q with
  | zero => simpa only [pow_zero] using one_mem_wordFiltration b 0
  | succ q ih =>
    simpa only [pow_succ] using mul_mem_wordFiltration b ih (BGG.Center.iota_mem_wordFiltration b x)

/-- Its top symbol is the ordinary power of the nonzero linear generator polynomial. -/
theorem polynomialSymbol_iota_pow (x : N) (q : ℕ) :
    polynomialSymbol b q ((UniversalEnvelopingAlgebra.ι K x)^q) =
      (generatorPolynomial b x)^q := by
  induction q with
  | zero => simp [polynomialSymbol_apply]
  | succ q ih =>
    rw [pow_succ, polynomialSymbol_mul b (iota_pow_mem_wordFiltration b x q)
      (BGG.Center.iota_mem_wordFiltration b x), ih, polynomialSymbol_iota, pow_succ]

/-- Right multiplication by a nonzero generator power increases exact PBW degree by that power. -/
theorem filtration_cancel_right_iota_pow (x : N) (hx : x ≠ 0) (q d : ℕ) (u : U)
    (hu : u * (UniversalEnvelopingAlgebra.ι K x)^q ∈ wordFiltration b (d+q)) :
    u ∈ wordFiltration b d := by
  by_cases hz : u = 0
  · simpa only [hz] using (wordFiltration b d).zero_mem
  obtain ⟨e,he,hne⟩ := exists_nonzero_polynomialSymbol b hz
  by_cases hed : e ≤ d
  · exact wordFiltration_mono b hed he
  have hs := polynomialSymbol_eq_zero b (show d+q < e+q by omega) hu
  rw [polynomialSymbol_mul b he (iota_pow_mem_wordFiltration b x q),
    polynomialSymbol_iota_pow] at hs
  have hx' : generatorPolynomial b x ≠ 0 := by
    intro h
    exact hx ((generatorPolynomial_injective b) (h.trans (map_zero _).symm))
  exact False.elim ((mul_ne_zero hne (pow_ne_zero q hx')) hs)

/-- The exact reflection identity propagates a prescribed leading product with coefficient one.
The two bounds on `u` are genuine PBW filtration hypotheses, not singular-vector existence. -/
theorem reflection_identity_normalization (x : N) (hx : x ≠ 0)
    (u y M : U) (s d q : ℕ) (hs : 0 < s)
    (hM : M ∈ wordFiltration b s)
    (hu : u-M ∈ wordFiltration b (s-1))
    (hy : y*(UniversalEnvelopingAlgebra.ι K x)^q =
      (UniversalEnvelopingAlgebra.ι K x)^(q+d)*u) :
    y-(UniversalEnvelopingAlgebra.ι K x)^d*M ∈ wordFiltration b (d+s-1) := by
  let X := UniversalEnvelopingAlgebra.ι K x
  apply filtration_cancel_right_iota_pow b x hx q (d+s-1)
  have h₁ := mul_mem_wordFiltration b (iota_pow_mem_wordFiltration b x (q+d)) hu
  have hc := commutator_mem_wordFiltration b (show q+s ≤ (q+s-1)+1 by omega)
    (iota_pow_mem_wordFiltration b x q) hM
  have h₂ := mul_mem_wordFiltration b (iota_pow_mem_wordFiltration b x d) hc
  have he : (y-X^d*M)*X^q = X^(q+d)*(u-M) + X^d*(X^q*M-M*X^q) := by
    rw [sub_mul,hy]
    simp only [mul_sub, pow_add, X]
    simp only [← mul_assoc]
    have hp : X^q*X^d = X^d*X^q := (Commute.pow_pow (Commute.refl X) q d).eq
    simp only [X] at hp
    rw [hp]
    abel
  rw [he]
  apply (wordFiltration b ((d+s-1)+q)).add_mem
  · exact wordFiltration_mono b (by omega) h₁
  · exact wordFiltration_mono b (by omega) h₂

/-- Vanishing of the top symbol improves a successor filtration bound. -/
theorem filtration_of_top_symbol_zero (d : ℕ) (u : U)
    (hu : u ∈ wordFiltration b (d+1)) (hs : polynomialSymbol b (d+1) u = 0) :
    u ∈ wordFiltration b d := by
  by_cases hz : u = 0
  · simpa only [hz] using (wordFiltration b d).zero_mem
  rw [mem_wordFiltration_iff_totalDegree] at hu ⊢
  by_contra h
  have he : (polynomialCoordinates b u).totalDegree = d+1 := by omega
  have hn := polynomialSymbol_totalDegree_ne_zero b hz
  rw [he] at hn
  exact hn hs

/-- Actual Lie generators, with no choice of normalization for the ambient PBW basis. -/
def generatorWord (w : List N) : U := (w.map (UniversalEnvelopingAlgebra.ι K)).prod

/-- The number of actual generators bounds their product's PBW degree. -/
theorem generatorWord_mem_filtration (w : List N) :
    generatorWord w ∈ wordFiltration b w.length := by
  induction w with
  | nil => exact one_mem_wordFiltration b 0
  | cons x w ih =>
    simpa only [generatorWord, List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
      using mul_mem_wordFiltration b (BGG.Center.iota_mem_wordFiltration b x) ih

/-- The highest symbol records the ordinary commutative product of the actual generators. -/
theorem polynomialSymbol_generatorWord (w : List N) :
    polynomialSymbol b w.length (generatorWord w) = (w.map (generatorPolynomial b)).prod := by
  induction w with
  | nil => simp [generatorWord, polynomialSymbol_apply]
  | cons x w ih =>
    change polynomialSymbol b (w.length+1)
      ((UniversalEnvelopingAlgebra.ι K x)*generatorWord w) =
      generatorPolynomial b x * (w.map (generatorPolynomial b)).prod
    rw [Nat.add_comm, polynomialSymbol_mul b (BGG.Center.iota_mem_wordFiltration b x)
      (generatorWord_mem_filtration b w), polynomialSymbol_iota, ih]

/-- Reordering actual simple generators changes only terms below their full word degree. -/
theorem generatorWord_perm_sub_filtration {v w : List N} (hp : v.Perm w)
    (d : ℕ) (hd : v.length = d+1) :
    generatorWord v-generatorWord w ∈ wordFiltration b d := by
  apply filtration_of_top_symbol_zero b d
  · apply (wordFiltration b (d+1)).sub_mem
    · simpa only [hd] using generatorWord_mem_filtration b v
    · simpa only [← hp.length_eq, hd] using generatorWord_mem_filtration b w
  · rw [map_sub, ← hd, polynomialSymbol_generatorWord,
      hp.length_eq, polynomialSymbol_generatorWord]
    exact sub_eq_zero.mpr ((hp.map (generatorPolynomial b)).prod_eq)


/-- A product of nonzero actual Lie generators has nonzero full-degree symbol. -/
theorem generatorWord_top_ne_zero (w : List N) (hw : ∀ x ∈ w, x ≠ 0) :
    polynomialSymbol b w.length (generatorWord w) ≠ 0 := by
  rw [polynomialSymbol_generatorWord]
  apply List.prod_ne_zero
  intro hp
  obtain ⟨x,hx,hz⟩ := List.mem_map.mp hp
  exact hw x hx ((generatorPolynomial_injective b) (hz.trans (map_zero _).symm))

/-- Coefficient-one normalization forces a genuine nonzero singular vector. -/
theorem normalized_generatorWord_ne_zero (w : List N) (hw : ∀ x ∈ w, x ≠ 0)
    (hl : 0 < w.length) (u : U)
    (hu : u-generatorWord w ∈ wordFiltration b (w.length-1)) : u ≠ 0 := by
  intro hz
  rw [hz, zero_sub] at hu
  have hM : generatorWord w ∈ wordFiltration b (w.length-1) := by
    simpa only [neg_neg] using (wordFiltration b (w.length-1)).neg_mem hu
  exact generatorWord_top_ne_zero b w hw
    (polynomialSymbol_eq_zero b (by omega) hM)

end BGG.Verma



