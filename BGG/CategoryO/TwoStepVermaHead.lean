import BGG.CategoryO.TwoStepVermaFlag

/-! The actual simple head of a two-Verma extension with a killed upper label. -/

noncomputable section

namespace BGG.StandardFiltration

open LieAlgebra.IsKilling BGG.Lie.RootTriangular

universe u

variable {K L N : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- A two-Verma exact sequence with no simple quotient at the submodule label has the
quotient Verma's simple head and an indecomposable middle term. -/
theorem two_step_head (hN : IsInCategoryO K L H (nPos H Δ) N)
    (η ζ : H →ₗ[K] K) (i : Verma.Space H Δ ζ →ₗ[U] N) (p : N →ₗ[U] Verma.Space H Δ η)
    (hp : Function.Surjective p) (he : Function.Exact i p)
    (hNoHom : ∀ f : N →ₗ[U] Verma.SimpleQuotient H Δ ζ, f = 0) :
    Nonempty ((N ⧸ Module.jacobson U N) ≃ₗ[U] Verma.SimpleQuotient H Δ η) ∧
      ModuleIndecomposable U N := by
  let Q := Verma.maximalSubmodule H Δ η
  let q := Q.mkQ.comp p
  have hq : Function.Surjective q := Q.mkQ_surjective.comp hp
  letI : IsSimpleModule U (Verma.SimpleQuotient H Δ η) := Verma.simpleQuotient_isSimple H Δ η
  letI : Nontrivial (Verma.SimpleQuotient H Δ η) := IsSimpleModule.nontrivial U _
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  letI : IsNoetherian U N := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hN.isFiniteLength H Δ)).1
  have hqcoatom : IsCoatom q.ker := LinearMap.isCoatom_ker_of_surjective hq
  have hqker : q.ker = Q.comap p := by
    ext x
    change Q.mkQ (p x) = 0 ↔ p x ∈ Q
    exact Submodule.Quotient.mk_eq_zero Q
  have hUnique (T : Submodule U N) (hT : IsCoatom T) : T = q.ker := by
    letI : IsSimpleModule U (N ⧸ T) := isSimpleModule_iff_isCoatom.mpr hT
    letI : Nontrivial (N ⧸ T) := IsSimpleModule.nontrivial U _
    obtain ⟨ν,⟨e⟩⟩ := (hN.quotient T).exists_simpleQuotient_equiv H Δ
    let f : N →ₗ[U] Verma.SimpleQuotient H Δ ν := e.toLinearMap.comp T.mkQ
    have hfi : f.comp i = 0 := by
      by_contra hn
      have hν : ζ = ν := Verma.eq_of_hom_simple_ne_zero H Δ ζ ν (f.comp i) hn
      have zero (ω : H →ₗ[K] K) (hh : ω=ζ) (g : N →ₗ[U] Verma.SimpleQuotient H Δ ω) : g = 0 := by
        subst ω
        exact hNoHom g
      exact hn (by rw [zero ν hν.symm f,LinearMap.zero_comp])
    have hker : p.ker ≤ T := by
      rw [LinearMap.exact_iff.mp he]
      rintro _ ⟨z,rfl⟩
      have hz : e (T.mkQ (i z)) = 0 := LinearMap.congr_fun hfi z
      exact (Submodule.Quotient.mk_eq_zero T).mp (e.injective (hz.trans (map_zero _).symm))
    have hcomap : (T.map p).comap p = T := Submodule.comap_map_eq_self hker
    have hproper : T.map p ≠ ⊤ := by
      intro ht
      rw [ht,Submodule.comap_top] at hcomap
      exact hT.ne_top hcomap.symm
    have hle : T ≤ q.ker := by
      rw [hqker,← hcomap]
      exact Submodule.comap_mono (Verma.proper_le_maximalSubmodule H Δ η _ hproper)
    exact ((hT.le_iff_eq hqcoatom.ne_top).mp hle).symm
  have hrad : Module.jacobson U N = q.ker :=
    le_antisymm (sInf_le hqcoatom) (le_sInf fun T hT => le_of_eq (hUnique T hT).symm)
  refine ⟨?_, hq.nontrivial, ?_⟩
  · rw [hrad]
    exact ⟨q.quotKerEquivOfSurjective hq⟩
  · intro S T hST
    by_cases hS : S = ⊤
    · exact Or.inr (eq_bot_of_top_isCompl (hS ▸ hST))
    by_cases hT : T = ⊤
    · exact Or.inl (eq_bot_of_isCompl_top (hT ▸ hST))
    obtain ⟨S',hS',hSS'⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
    obtain ⟨T',hT',hTT'⟩ := (eq_top_or_exists_le_coatom T).resolve_left hT
    rw [hUnique S' hS'] at hSS'
    rw [hUnique T' hT'] at hTT'
    exact (hqcoatom.ne_top (top_unique (hST.sup_eq_top ▸ sup_le hSS' hTT'))).elim

end BGG.StandardFiltration

