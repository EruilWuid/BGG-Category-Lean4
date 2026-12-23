import BGG.Jantzen.Length
import BGG.Verma.Socle
import BGG.CategoryO.Simple

/-! The conditional last-index statement in Humphreys 5.3, for arbitrary highest weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local instance lastIndexCountNoetherian : IsNoetherianRing U := BGG.enveloping_isNoetherianRing

/-- An actual essential simple submodule with ambient multiplicity one has multiplicity
one in every nonzero actual submodule. -/
theorem submodule_multiplicity_one_of_essential (μ ν : H →ₗ[K] K)
    (i : Verma.SimpleQuotient H Δ ν →ₗ[U] Verma.Space H Δ μ)
    (hi : Function.Injective i)
    (hessential : ∀ Q : Submodule U (Verma.Space H Δ μ), Q ≠ ⊥ → i.range ≤ Q)
    (hm : BGG.characterMultiplicity H Δ (Verma.isInCategoryO H Δ μ) ν = 1)
    (Q : Submodule U (Verma.Space H Δ μ)) (hQ : Q ≠ ⊥) :
    BGG.characterMultiplicity H Δ ((Verma.isInCategoryO H Δ μ).submodule Q) ν = 1 := by
  let f : Verma.SimpleQuotient H Δ ν →ₗ[U] Q :=
    i.codRestrict Q (fun x => hessential Q hQ (LinearMap.mem_range_self i x))
  have hf : Function.Injective f := fun x y h => hi (congrArg Subtype.val h)
  have hlo := BGG.characterMultiplicity_le_of_injective H Δ
    (Verma.simpleQuotient_isInCategoryO H Δ ν)
    ((Verma.isInCategoryO H Δ μ).submodule Q) f hf ν
  have hsimple : BGG.characterMultiplicity H Δ (Verma.simpleQuotient_isInCategoryO H Δ ν) ν = 1 := by
    have he := congrArg (fun c => c ν) (BGG.characterMultiplicity_simple H Δ ν)
    simpa using he
  have hhi := BGG.characterMultiplicity_le_of_injective H Δ
    ((Verma.isInCategoryO H Δ μ).submodule Q) (Verma.isInCategoryO H Δ μ)
    Q.subtype Subtype.val_injective ν
  rw [hsimple] at hlo
  rw [hm] at hhi
  omega

/-- A common multiplicity-one detector counts the actual positive root walls at the last index. -/
theorem last_index_eq_card_positiveWall_of_detector (μ ν : H →ₗ[K] K)
    (hdet : ∀ Q : Submodule U (Verma.Space H Δ μ), Q ≠ ⊥ →
      BGG.characterMultiplicity H Δ ((Verma.isInCategoryO H Δ μ).submodule Q) ν = 1)
    (n : ℕ) (hn : reducedFiltration H Δ μ n ≠ ⊥)
    (hterm : reducedFiltration H Δ μ (n+1) = ⊥) :
    n = Fintype.card (PositiveWall H Δ μ) := by
  let J := reducedFiltration H Δ μ
  let mult (Q : Submodule U (Verma.Space H Δ μ)) :=
    BGG.characterMultiplicity H Δ ((Verma.isInCategoryO H Δ μ).submodule Q) ν
  have hzero (Q : Submodule U (Verma.Space H Δ μ)) (hQ : Q=⊥) : mult Q=0 := by
    letI : Subsingleton Q := by rw [hQ]; infer_instance
    have hc : BGG.formalCharacter H Q = 0 := by
      funext χ
      simp [BGG.formalCharacter,BGG.weightCharacter,Module.finrank_zero_of_subsingleton]
    unfold mult BGG.characterMultiplicity
    have hz : (⟨BGG.formalCharacter H Q,
        ((Verma.isInCategoryO H Δ μ).submodule Q).formalCharacter_mem_characterLattice H Δ⟩ :
        BGG.characterLattice H Δ) = 0 := Subtype.ext hc
    rw [hz,map_zero]
    rfl
  have hnonzero (k : ℕ) : J k ≠ ⊥ ↔ k≤n := by
    constructor
    · intro hk
      by_contra h
      have hle := reducedFiltration_antitone H Δ μ (show n+1≤k by omega)
      exact hk (le_bot_iff.mp (hterm ▸ hle))
    · intro hk he
      have hle := reducedFiltration_antitone H Δ μ hk
      exact hn (le_bot_iff.mp (he ▸ hle))
  have hbound (k : ℕ) (hk : n+1≤k) : J k=⊥ := by
    by_contra he
    have := (hnonzero k).mp he
    omega
  have hmult (j : ℕ) : mult (J (j+1)) = if j<n then 1 else 0 := by
    by_cases hj : j<n
    · rw [if_pos hj]
      exact hdet _ ((hnonzero (j+1)).mpr (by omega))
    · rw [if_neg hj]
      exact hzero _ (hbound _ (by omega))
  let A (k : Fin (n+1)) := J (k.val+1)
  let V (a : PositiveWall H Δ μ) := Verma.Space H Δ (wallReflectedWeight H Δ μ a)
  have hA (k : Fin (n+1)) := (Verma.isInCategoryO H Δ μ).submodule (A k)
  have hV (a : PositiveWall H Δ μ) := Verma.isInCategoryO H Δ (wallReflectedWeight H Δ μ a)
  have hs := BGG.characterMultiplicity_sum_eq_of_character_sum_eq H Δ
    (fun k : Fin (n+1) => ↥(A k)) V hA hV (by
      change (∑ k : Fin (n+1), BGG.formalCharacter H (J (k.val+1))) =
        ∑ a : PositiveWall H Δ μ, Verma.formalCharacter H Δ (wallReflectedWeight H Δ μ a)
      rw [Fin.sum_univ_eq_sum_range (fun j => BGG.formalCharacter H (J (j+1))) (n+1)]
      exact actual_character_sum_of_bound H Δ μ (n+1) hbound)
  have hwall (a : PositiveWall H Δ μ) : BGG.characterMultiplicity H Δ (hV a) ν=1 := by
    obtain ⟨f,hf⟩ := Verma.embeds_rootDot_of_nat H Δ μ (wallRoot H Δ μ a)
      a.val.property (wallMultiplicity H Δ μ a) (wallMultiplicity_value H Δ μ a)
    have hr : f.range ≠ ⊥ := by
      apply (Submodule.ne_bot_iff f.range).mpr
      refine ⟨f (Verma.generator H Δ _),LinearMap.mem_range_self f _,?_⟩
      intro he
      exact Verma.generator_ne_zero H Δ _ (hf (he.trans (map_zero f).symm))
    have he : BGG.characterMultiplicity H Δ (hV a) =
        BGG.characterMultiplicity H Δ ((Verma.isInCategoryO H Δ μ).submodule f.range) := by
      unfold BGG.characterMultiplicity
      congr 1
      exact Subtype.ext (BGG.formalCharacter_eq_of_equiv (H:=H) (LinearEquiv.ofInjective f hf))
    rw [he]
    exact hdet _ hr
  have he := congrArg (fun c => c ν) hs
  simp only [Finsupp.coe_finsetSum,Finset.sum_apply] at he
  change (∑ k : Fin (n+1), mult (J (k.val+1))) = _ at he
  rw [Fin.sum_univ_eq_sum_range (fun j => mult (J (j+1))) (n+1)] at he
  simp_rw [hmult,hwall] at he
  rw [Finset.sum_boole] at he
  have heq : (Finset.range (n+1)).filter (fun j => j<n) = Finset.range n := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [heq,Finset.card_range] at he
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_inj] using he

/-- For every arbitrary highest weight there is an actual essential simple label;
if its ambient composition multiplicity is one, the last index equals the wall count. -/
theorem exists_socle_last_index_formula (μ : H →ₗ[K] K) :
    ∃ ν : H →ₗ[K] K,
      (∃ i : Verma.SimpleQuotient H Δ ν →ₗ[U] Verma.Space H Δ μ,
        Function.Injective i ∧ ∀ Q : Submodule U (Verma.Space H Δ μ), Q≠⊥ → i.range≤Q) ∧
      (BGG.characterMultiplicity H Δ (Verma.isInCategoryO H Δ μ) ν=1 →
        ∀ n : ℕ, reducedFiltration H Δ μ n≠⊥ → reducedFiltration H Δ μ (n+1)=⊥ →
          n=Fintype.card (PositiveWall H Δ μ)) := by
  obtain ⟨S,hS,hleast⟩ := Verma.exists_least_simple_submodule H Δ μ
  letI : IsSimpleModule U S := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨ν,⟨e⟩⟩ := ((Verma.isInCategoryO H Δ μ).submodule S).exists_simpleQuotient_equiv H Δ
  let i : Verma.SimpleQuotient H Δ ν →ₗ[U] Verma.Space H Δ μ := S.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective i := S.subtype_injective.comp e.symm.injective
  have he : ∀ Q : Submodule U (Verma.Space H Δ μ), Q≠⊥ → i.range≤Q := by
    intro Q hQ x hx
    obtain ⟨v,rfl⟩ := hx
    exact hleast Q hQ (e.symm v).property
  refine ⟨ν,⟨i,hi,he⟩,?_⟩
  intro hm n hn ht
  exact last_index_eq_card_positiveWall_of_detector H Δ μ ν
    (submodule_multiplicity_one_of_essential H Δ μ ν i hi he hm) n hn ht

end BGG.Jantzen.Deformation
