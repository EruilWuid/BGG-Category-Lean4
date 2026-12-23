import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! Algebraic deletion in a reflection gallery. No chamber freeness is assumed. -/
namespace BGG.ReflectionGallery
variable {G : Type*} [Group G]

/-- Repeating the same conjugated wall reflection deletes the two crossing letters. -/
theorem delete_repeated_conjugate (a b s t : G) (ht : t * t = 1)
    (h : a * s * a⁻¹ = (a * s * b) * t * (a * s * b)⁻¹) :
    s * b * t = b := by
  have hc : s * b = b * t := by
    convert congrArg (fun u => (a * s)⁻¹ * u * (a * s * b)) h using 1 <;> group
  rw [hc, mul_assoc, ht, mul_one]

/-- Two equal walls along a word may be deleted without changing its product. -/
theorem list_prod_delete_pair (a b c : List G) (s t : G) (ht : t * t = 1)
    (h : a.prod * s * a.prod⁻¹ =
      (a.prod * s * b.prod) * t * (a.prod * s * b.prod)⁻¹) :
    (a ++ s :: (b ++ t :: c)).prod = (a ++ b ++ c).prod := by
  have he := delete_repeated_conjugate a.prod b.prod s t ht h
  simp only [List.prod_append, List.prod_cons]
  calc
    a.prod * (s * (b.prod * (t * c.prod))) = a.prod * ((s * b.prod * t) * c.prod) := by group
    _ = a.prod * (b.prod * c.prod) := by rw [he]
    _ = a.prod * b.prod * c.prod := (mul_assoc _ _ _).symm

/-- A shortest word in an involutive generating set cannot cross the same wall twice. -/
theorem minimal_word_no_repeated_conjugate (S : Set G) (a b c : List G) (s t : G)
    (hinv : ∀ u ∈ S, u * u = 1)
    (hletters : ∀ u ∈ a ++ s :: (b ++ t :: c), u ∈ S)
    (hmin : ∀ d : List G, (∀ u ∈ d, u ∈ S) →
      d.prod = (a ++ s :: (b ++ t :: c)).prod →
      (a ++ s :: (b ++ t :: c)).length ≤ d.length) :
    a.prod * s * a.prod⁻¹ ≠
      (a.prod * s * b.prod) * t * (a.prod * s * b.prod)⁻¹ := by
  intro h
  have ht : t ∈ S := hletters t (by simp)
  have he := list_prod_delete_pair a b c s t (hinv t ht) h
  have hd : ∀ u ∈ a ++ b ++ c, u ∈ S := by
    intro u hu
    apply hletters u
    simp only [List.mem_append, List.mem_cons] at hu ⊢
    tauto
  have hl := hmin (a ++ b ++ c) hd he.symm
  simp only [List.length_append, List.length_cons] at hl
  omega

section Chambers
variable {C : Type*} [MulAction G C]

/-- If the side of a wall changes along a finite gallery, one crossing is that wall. -/
theorem exists_wall_crossing (S : Set G) (c₀ : C) (side : G → C → Bool)
    (hstep : ∀ g s, s ∈ S → ∀ t,
      (side t ((g * s) • c₀) = side t (g • c₀) ↔ t ≠ g * s * g⁻¹))
    (a : List G) (ha : ∀ u ∈ a, u ∈ S) (g t : G)
    (hdiff : side t ((g * a.prod) • c₀) ≠ side t (g • c₀)) :
    ∃ b d : List G, ∃ s : G, a = b ++ s :: d ∧
      t = (g * b.prod) * s * (g * b.prod)⁻¹ := by
  induction a generalizing g with
  | nil => simp at hdiff
  | cons s a ih =>
    have hs : s ∈ S := ha s (by simp)
    by_cases he : side t ((g * s) • c₀) = side t (g • c₀)
    · have htail : side t (((g * s) * a.prod) • c₀) ≠ side t ((g * s) • c₀) := by
        simpa only [List.prod_cons, mul_assoc, he] using hdiff
      obtain ⟨b,d,u,hu,ht⟩ := ih (fun v hv => ha v (by simp [hv])) (g*s) htail
      refine ⟨s::b,d,u,by simp [hu],?_⟩
      simpa only [List.prod_cons, mul_assoc] using ht
    · have ht : t = g * s * g⁻¹ := by
        by_contra hne
        exact he ((hstep g s hs t).mpr hne)
      exact ⟨[],a,s,rfl,by simpa using ht⟩

/-- A minimal reflection word returning its base chamber must be empty.
The hypothesis only describes one adjacent-chamber step; chamber freeness is proved. -/
theorem minimal_returning_word_nil (S : Set G) (c₀ : C) (side : G → C → Bool)
    (hinv : ∀ u ∈ S, u * u = 1)
    (hstep : ∀ g s, s ∈ S → ∀ t,
      (side t ((g * s) • c₀) = side t (g • c₀) ↔ t ≠ g * s * g⁻¹))
    (a : List G) (ha : ∀ u ∈ a, u ∈ S)
    (hmin : ∀ d : List G, (∀ u ∈ d, u ∈ S) → d.prod = a.prod → a.length ≤ d.length)
    (hfix : a.prod • c₀ = c₀) : a = [] := by
  cases a with
  | nil => rfl
  | cons s a =>
    have hs : s ∈ S := ha s (by simp)
    have hc : side s (s • c₀) ≠ side s c₀ := by
      simpa using (not_congr (hstep 1 s hs s)).mpr (by simp)
    have hd : side s ((s * a.prod) • c₀) ≠ side s (s • c₀) := by
      rw [show (s * a.prod) • c₀ = c₀ from hfix]
      exact Ne.symm hc
    obtain ⟨b,d,t,he,ht⟩ := exists_wall_crossing S c₀ side hstep a
      (fun u hu => ha u (by simp [hu])) s s hd
    subst a
    have hn := minimal_word_no_repeated_conjugate S [] b d s t hinv
      (by simpa using ha) (by simpa using hmin)
    apply False.elim
    apply hn
    simpa using ht

/-- Local one-wall crossing implies freeness of the generated group on its base chamber. -/
theorem chamber_stabilizer_trivial_of_step (S : Set G) (c₀ : C) (side : G → C → Bool)
    (hinv : ∀ u ∈ S, u * u = 1)
    (hstep : ∀ g s, s ∈ S → ∀ t,
      (side t ((g * s) • c₀) = side t (g • c₀) ↔ t ≠ g * s * g⁻¹))
    (g : G) (hg : g ∈ Subgroup.closure S) (hfix : g • c₀ = c₀) : g = 1 := by
  classical
  have hword : ∀ v ∈ Subgroup.closure S,
      ∃ a : List G, (∀ u ∈ a, u ∈ S) ∧ a.prod = v := by
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem v hv => exact ⟨[v], by simpa using hv, by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul v w hv hw ihv ihw =>
      obtain ⟨a,ha,he⟩ := ihv
      obtain ⟨b,hb,hf⟩ := ihw
      refine ⟨a++b, ?_, by simp [he,hf]⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ha u hu
      · exact hb u hu
    | inv v hv ih =>
      obtain ⟨a,ha,he⟩ := ih
      refine ⟨(a.map Inv.inv).reverse, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_reverse, List.mem_map] at hu
        obtain ⟨t,ht,rfl⟩ := hu
        have hts := ha t ht
        have hi : t⁻¹ = t := (inv_eq_iff_mul_eq_one).mpr (hinv t hts)
        simpa only [hi] using hts
      · rw [← List.prod_inv_reverse, he]
  have hex : ∃ n : ℕ, ∃ a : List G,
      a.length = n ∧ (∀ u ∈ a, u ∈ S) ∧ a.prod = g := by
    obtain ⟨a,ha,he⟩ := hword g hg
    exact ⟨a.length,a,rfl,ha,he⟩
  obtain ⟨a,hn,ha,he⟩ := Nat.find_spec hex
  have hm : ∀ d : List G, (∀ u ∈ d, u ∈ S) → d.prod = a.prod → a.length ≤ d.length := by
    intro d hd hp
    rw [hn]
    exact Nat.find_min' hex ⟨d,rfl,hd,hp.trans he⟩
  have hn := minimal_returning_word_nil S c₀ side hinv hstep a ha hm (by simpa [he] using hfix)
  simpa [hn] using he.symm
end Chambers
end BGG.ReflectionGallery





