import BGG.Weight.WeylBruhatGlobalPropagation

noncomputable section
namespace BGG.Weight.WeylBruhatGauge
open LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "ℓ" => weylLength H Δ
local notation "t" => RootWords.longest (rootSystem H) Δ

def Cover (x y : (rootSystem H).weylGroup) := WeylBruhatLE H Δ x y ∧ ℓ y = ℓ x+1

def Anticommutes (a : (rootSystem H).weylGroup → (rootSystem H).weylGroup → K) : Prop :=
  ∀ x y z u, Cover H Δ x y → Cover H Δ x z → Cover H Δ y u → Cover H Δ z u →
    y ≠ z → a x y * a y u + a x z * a z u = 0

private theorem bound (x : (rootSystem H).weylGroup) : ℓ x ≤ ℓ t := by
  simp only [weylLength_eq_rootWords_length]
  exact RootWords.length_longest _ Δ x

private theorem top_of_max {x : (rootSystem H).weylGroup} (hx : ¬ ℓ x < ℓ t) : x=t := by
  apply (RootWords.existsUnique_longest (rootSystem H) Δ).unique _ (RootWords.length_longest _ Δ)
  intro y
  have hy := bound H Δ y
  simpa only [← weylLength_eq_rootWords_length] using (le_trans hy (le_of_not_gt hx))

/-- Choose the vertex gauge by following simple ascents. Its value at the longest
element is one. Only cover coefficients enter the conclusion. -/
theorem existsUnique_gauge (a b : (rootSystem H).weylGroup → (rootSystem H).weylGroup → K)
    (ha : ∀ x y, Cover H Δ x y → a x y ≠ 0) (hb : ∀ x y, Cover H Δ x y → b x y ≠ 0)
    (sa : Anticommutes H Δ a) (sb : Anticommutes H Δ b) :
    ∃! g : (rootSystem H).weylGroup → K, g t = 1 ∧ (∀ x, g x ≠ 0) ∧
      ∀ x y, Cover H Δ x y → g x * a x y = b x y * g y := by
  classical
  let r := fun x y => b x y / a x y
  let next := fun x : (rootSystem H).weylGroup => if h : ℓ x < ℓ t then
    weylSimple H Δ (Classical.choose (exists_simple_left_ascent H Δ x h)) * x else x
  have hnext (x : (rootSystem H).weylGroup) (h : ℓ x < ℓ t) : Cover H Δ x (next x) := by
    dsimp only [next]; rw [dif_pos h]
    have hh := Classical.choose_spec (exists_simple_left_ascent H Δ x h)
    exact ⟨.single (weylBruhatStep_simple_mul H Δ x _ (by omega)),hh⟩
  let G : ℕ → (rootSystem H).weylGroup → K := fun n => Nat.rec (fun _ => 1) (fun _ f x => r x (next x) * f (next x)) n
  let g := fun x => G (ℓ t - ℓ x) x
  have g_step (x : (rootSystem H).weylGroup) (hx : ℓ x < ℓ t) : g x = r x (next x) * g (next x) := by
    have hh := (hnext x hx).2
    have hd : ℓ t - ℓ x = (ℓ t - ℓ (next x))+1 := by omega
    change G (ℓ t-ℓ x) x = _
    rw [hd]
  have gt : g t = 1 := by simp [g,G]
  have gn (x : (rootSystem H).weylGroup) : g x ≠ 0 := by
    generalize hd : ℓ t-ℓ x = d
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases hx : ℓ x < ℓ t
      · have hn := hnext x hx
        have hl := hn.2
        rw [g_step x hx]
        exact mul_ne_zero (div_ne_zero (hb _ _ hn) (ha _ _ hn)) (ih _ (by omega) _ rfl)
      · rw [top_of_max H Δ hx,gt]; exact one_ne_zero
  have path (x y : (rootSystem H).weylGroup) (hxy : Cover H Δ x y) : g x = r x y * g y := by
    generalize hd : ℓ t-ℓ x = d
    induction d using Nat.strong_induction_on generalizing x y with
    | h d ih =>
      have hl := hxy.2
      have hy := bound H Δ y
      have hx : ℓ x < ℓ t := by omega
      let i := Classical.choose (exists_simple_left_ascent H Δ x hx)
      let s := weylSimple H Δ i
      have hn : next x = s*x := dif_pos hx
      have hc := hnext x hx
      rw [hn] at hc
      have hcl := hc.2
      rw [g_step x hx,hn]
      by_cases he : s*x=y
      · rw [he]
      have hax : ℓ x < ℓ (s*x) := by omega
      have hay : ℓ y < ℓ (s*y) := by
        by_contra hy'
        rcases weylBruhatLE_eq_or_length_lt H Δ (lifting_mixed H Δ hxy.1 i hax hy').2 with heq | hlt
        · exact he heq
        · change ℓ (s*x) < ℓ y at hlt
          omega
      have hsl := weylLength_simple_mul H Δ y i
      change ℓ (s*y) = ℓ y + 1 ∨ ℓ (s*y) + 1 = ℓ y at hsl
      have hu : Cover H Δ (s*x) (s*y) := ⟨lifting_both_asc H Δ hxy.1 i hax hay,by omega⟩
      have hv : Cover H Δ y (s*y) := ⟨.single (weylBruhatStep_simple_mul H Δ y i hay),by omega⟩
      have ra := sa x (s*x) y (s*y) hc hxy hu hv he
      have rb := sb x (s*x) y (s*y) hc hxy hu hv he
      have eqr : r x (s*x)*r (s*x) (s*y) = r x y*r y (s*y) := by
        dsimp [r]
        rw [div_mul_div_comm,div_mul_div_comm,eq_neg_of_add_eq_zero_left ra,
          eq_neg_of_add_eq_zero_left rb,neg_div_neg_eq]
      rw [ih _ (by omega) (s*x) (s*y) hu rfl, ih _ (by omega) y (s*y) hv rfl,
        ← mul_assoc,eqr,mul_assoc]
  refine ⟨g,⟨gt,gn,?_⟩,?_⟩
  · intro x y h
    rw [path x y h]
    dsimp [r]
    field_simp [ha _ _ h]
    <;> ring
  · rintro f ⟨ft,_,hf⟩
    funext x
    generalize hd : ℓ t-ℓ x = d
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases hx : ℓ x < ℓ t
      · have hn := hnext x hx
        have hl := hn.2
        have he := hf _ _ hn
        rw [ih _ (by omega) (next x) rfl] at he
        rw [g_step x hx]
        dsimp [r]
        rw [div_mul_eq_mul_div, eq_div_iff (ha _ _ hn)]
        exact he
      · rw [top_of_max H Δ hx,ft,gt]

end BGG.Weight.WeylBruhatGauge
