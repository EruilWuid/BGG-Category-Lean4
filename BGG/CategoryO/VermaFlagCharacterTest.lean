import BGG.CategoryO.StandardFiltrationCharacter

/-! A character test upgrading successive highest-weight quotients to actual Verma layers (§3.6). -/
set_option Elab.async false
noncomputable section
namespace BGG.DirectVermaFlag
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X : Type*} [AddCommGroup X] [Module K X] [Module (UniversalEnvelopingAlgebra K L) X]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) X]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]
local instance flagNoetherian : IsNoetherianRing U := enveloping_isNoetherianRing

abbrev Layer {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (T : ℕ → Submodule A M) (i : ℕ) :=
  T (i+1) ⧸ (T i).comap (T (i+1)).subtype

theorem layer_character_sum (hX : IsInCategoryO K L H (nPos H Δ) X)
    (T : ℕ → Submodule U X) (hm : Monotone T) (hz : T 0 = ⊥) (n : ℕ) :
    formalCharacter H (T n) = ∑ j ∈ Finset.range n, formalCharacter H (Layer T j) := by
  induction n with
  | zero =>
    let : Subsingleton (T 0) := by rw [hz]; infer_instance
    funext χ
    simp [formalCharacter,weightCharacter,Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    have he := (hX.submodule (T (n+1))).formalCharacter_submodule_add_quotient H Δ
      ((T n).comap (T (n+1)).subtype)
    have hl := formalCharacter_eq_of_equiv (H := H)
      (Submodule.comapSubtypeEquivOfLe (hm (Nat.le_succ n)))
    rw [he,hl,ih,Finset.sum_range_succ]

/-- If each layer is a quotient of the proposed Verma and the character
sum agrees, all the layer maps are isomorphisms. -/
theorem bijective_of_character (hX : IsInCategoryO K L H (nPos H Δ) X)
    (T : ℕ → Submodule U X) (hm : Monotone T) (hz : T 0 = ⊥)
    {n : ℕ} (ht : T n = ⊤) (wt : Fin n → Wt)
    (q : ∀ i, Verma.Space H Δ (wt i) →ₗ[U] Layer T i.val)
    (hq : ∀ i, Function.Surjective (q i))
    (hc : formalCharacter H X = ∑ i, Verma.formalCharacter H Δ (wt i)) :
    ∀ i, Function.Bijective (q i) := by
  have hs := layer_character_sum H Δ hX T hm hz n
  rw [formalCharacter_eq_of_equiv (H := H) (LinearEquiv.ofTop (T n) ht),
    ← Fin.sum_univ_eq_sum_range] at hs
  have hadd (i : Fin n) : Verma.formalCharacter H Δ (wt i) =
      formalCharacter H (q i).ker + formalCharacter H (Layer T i.val) := by
    apply (Verma.isInCategoryO H Δ (wt i)).formalCharacter_add_of_exact H Δ
      (q i).ker.subtype (q i) (q i).ker.subtype_injective (hq i)
    intro x
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩
  have hzero : ∑ i, formalCharacter H (q i).ker = 0 := by
    simp_rw [hadd] at hc
    rw [Finset.sum_add_distrib,← hs] at hc
    exact add_right_cancel (hc.symm.trans (zero_add _).symm)
  intro i
  have hki : formalCharacter H (q i).ker = 0 := by
    funext χ
    have hχ := congrFun hzero χ
    rw [Finset.sum_apply,Pi.zero_apply] at hχ
    apply (Finset.sum_eq_zero_iff_of_nonneg _).mp hχ i (Finset.mem_univ _)
    intro j _
    exact Int.natCast_nonneg _
  let : Subsingleton (q i).ker :=
    (((Verma.isInCategoryO H Δ (wt i)).submodule (q i).ker).formalCharacter_eq_zero_iff H Δ).mp hki
  refine ⟨LinearMap.ker_eq_bot.mp ?_,hq i⟩
  apply eq_bot_iff.mpr
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : (q i).ker) 0)

/-- Preserve the given submodules and all the given labels in the upgrade. -/
theorem exists_flag_of_character (hX : IsInCategoryO K L H (nPos H Δ) X)
    (T : ℕ → Submodule U X) (hm : Monotone T) (hz : T 0 = ⊥)
    {n : ℕ} (ht : T n = ⊤) (wt : Fin n → Wt)
    (hg : ∀ i, ∃ q : Verma.Space H Δ (wt i) →ₗ[U] Layer T i.val, Function.Surjective q)
    (hc : formalCharacter H X = ∑ i, Verma.formalCharacter H Δ (wt i)) :
    ∃ F : VermaFiltration (M := X) H Δ, F.length = n ∧ F.step = T ∧
      ∀ χ, F.multiplicity χ = Nat.card {i : Fin n // wt i = χ} := by
  choose q hq using hg
  have hb := bijective_of_character H Δ hX T hm hz ht wt q hq hc
  exact ⟨⟨n,T,hm,hz,ht,wt,fun i => (LinearEquiv.ofBijective (q i) (hb i)).symm⟩,
    rfl,rfl,fun _ => rfl⟩

end BGG.DirectVermaFlag
