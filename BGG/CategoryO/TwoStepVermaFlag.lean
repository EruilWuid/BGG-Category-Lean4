import BGG.CategoryO.TranslationWallVermaSequence

/-! A two-factor Verma flag is ordered and nonsplit when its upper simple is absent from the head. -/

noncomputable section

namespace BGG.StandardFiltration

open LieAlgebra.IsKilling BGG.Lie.RootTriangular

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- Two distinct factors of multiplicity one form a nonsplit sequence with the
killed simple's Verma in the submodule, whenever there is no morphism to that simple. -/
theorem two_step_nonsplit {N : Type u} [AddCommGroup N] [Module U N]
    (F : VermaFiltration (M := N) H Δ) (η ζ : H →ₗ[K] K) (hne : η ≠ ζ)
    (hη : F.multiplicity η = 1) (hζ : F.multiplicity ζ = 1)
    (hlabel : ∀ j : Fin F.length, F.label j = η ∨ F.label j = ζ)
    (hNoHom : ∀ f : N →ₗ[U] Verma.SimpleQuotient H Δ ζ, f = 0) :
    ∃ i : Verma.Space H Δ ζ →ₗ[U] N, ∃ p : N →ₗ[U] Verma.Space H Δ η,
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      ¬ ∃ r : N →ₗ[U] Verma.Space H Δ ζ, r.comp i = LinearMap.id := by
  obtain ⟨a,ha⟩ := Nat.card_eq_one_iff_exists.mp hη
  obtain ⟨b,hb⟩ := Nat.card_eq_one_iff_exists.mp hζ
  have hab : a.val ≠ b.val := fun he => hne
    (a.property.symm.trans ((congrArg F.label he).trans b.property))
  have hlen : F.length = 2 := by
    have hc : Nat.card (Fin F.length) = 2 := Nat.card_eq_two_iff.mpr ⟨a.val,b.val,hab,by
      ext j
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
      rcases hlabel j with hj | hj
      · exact Or.inl (congrArg Subtype.val (ha ⟨j,hj⟩))
      · exact Or.inr (congrArg Subtype.val (hb ⟨j,hj⟩))⟩
    simpa using hc
  let j₀ : Fin F.length := ⟨0,by omega⟩
  let j₁ : Fin F.length := ⟨1,by omega⟩
  let C := (F.step 1).comap (F.step 2).subtype
  have htop : F.step 2 = ⊤ := F.step_eq_top (by omega)
  let J : N ≃ₗ[U] F.step 2 := (LinearEquiv.ofTop (F.step 2) htop).symm
  let topMap := (F.factor j₁).toLinearMap.comp (C.mkQ.comp J.toLinearMap)
  have topSurj : Function.Surjective topMap :=
    (F.factor j₁).surjective.comp (C.mkQ_surjective.comp J.surjective)
  let Q := Verma.maximalSubmodule H Δ ζ
  have topLabel : F.label j₁ = η := by
    rcases hlabel j₁ with h | h
    · exact h
    have hex : ∃ f : N →ₗ[U] Verma.Space H Δ ζ, Function.Surjective f := by
      rw [← h]
      exact ⟨topMap,topSurj⟩
    obtain ⟨f,hf⟩ := hex
    obtain ⟨x,hx⟩ := hf (Verma.generator H Δ ζ)
    have he := LinearMap.congr_fun (hNoHom (Q.mkQ.comp f)) x
    change Q.mkQ (f x) = 0 at he
    rw [hx] at he
    exact (Verma.simpleGenerator_ne_zero H Δ ζ he).elim
  have bottomLabel : F.label j₀ = ζ := by
    rcases hlabel j₀ with h | h
    · have he : j₀ = j₁ := (congrArg Subtype.val (ha ⟨j₀,h⟩)).trans
        (congrArg Subtype.val (ha ⟨j₁,topLabel⟩)).symm
      exact (Nat.zero_ne_one (congrArg Fin.val he)).elim
    · exact h
  let e₀ : F.step 1 ≃ₗ[U] Verma.Space H Δ ζ := by
    rw [← bottomLabel]
    have hb : (F.step 0).comap (F.step 1).subtype = ⊥ := by
      rw [F.zero,Submodule.comap_bot,Submodule.ker_subtype]
    exact (Submodule.quotEquivOfEqBot _ hb).symm.trans (F.factor j₀)
  let e₁ : (F.step 2 ⧸ C) ≃ₗ[U] Verma.Space H Δ η := by
    rw [← topLabel]
    exact F.factor j₁
  obtain ⟨i,p,hi,hp,he⟩ := TranslationWallVermaSequence.exact_from_subquotient
    (F.step 1) (F.step 2) htop e₀ e₁
  refine ⟨i,p,hi,hp,he,?_⟩
  rintro ⟨r,hr⟩
  have hv : r (i (Verma.generator H Δ ζ)) = Verma.generator H Δ ζ :=
    LinearMap.congr_fun hr (Verma.generator H Δ ζ)
  have hz := LinearMap.congr_fun (hNoHom (Q.mkQ.comp r)) (i (Verma.generator H Δ ζ))
  change Q.mkQ (r (i (Verma.generator H Δ ζ))) = 0 at hz
  rw [hv] at hz
  exact Verma.simpleGenerator_ne_zero H Δ ζ hz

end BGG.StandardFiltration

