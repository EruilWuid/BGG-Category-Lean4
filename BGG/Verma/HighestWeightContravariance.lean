import BGG.Verma.HighestWeightForm

/-! Contravariant forms on any carrier presented as a highest-weight quotient (§§3.14–3.15). -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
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
open MulOpposite
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  (μ : H →ₗ[K] K)
  (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f)
local notation "g₀" => generator H Δ μ

section Vanishing
variable (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (B : ContravariantForm (M := M) τ)

include hf hτ in
/-- Every proper submodule of a highest weight module is orthogonal to
the entire module, even if the chosen contravariant form is zero. -/
theorem proper_orthogonal (Q : Submodule U M) (hQ : Q ≠ ⊤) {x : M} (hx : x ∈ Q) (y : M) :
    B.bilin x y = 0 := by
  let C : ContravariantForm (M := Space H Δ μ) τ :=
    { bilin := B.bilin.compl₁₂ (f.restrictScalars K) (f.restrictScalars K)
      symmetric := fun _ _ => B.symmetric _ _
      contravariant := contravariant_pullback H Δ μ τ f B.bilin B.contravariant }
  have hp : Q.comap f ≠ ⊤ := fun ht => hQ
    (Submodule.comap_injective_of_surjective hf (ht.trans (Submodule.comap_top _).symm))
  obtain ⟨x,rfl⟩ := hf x
  obtain ⟨y,rfl⟩ := hf y
  exact (C.contravariant.mem_radical _).mp
    (proper_le_contravariant_radical H Δ μ τ hτ C _ hp (show x ∈ Q.comap f from hx)) y

include hf hτ in
theorem form_zero_on_maximal (Q : Submodule U M) (hQ : IsCoatom Q) :
    B.bilin.restrict (Q.restrictScalars K) = 0 := by
  apply LinearMap.BilinForm.ext
  intro x y
  exact proper_orthogonal H Δ μ f hf τ hτ B Q hQ.ne_top x.property y.val

theorem form_radical_proper (hne : B.bilin ≠ 0) : B.contravariant.radical ≠ ⊤ := by
  intro ht
  apply hne
  apply LinearMap.BilinForm.ext
  intro x y
  exact (B.contravariant.mem_radical x).mp (by rw [ht]; trivial) y

include hf hτ in
theorem radical_unique_maximal (hne : B.bilin ≠ 0) :
    IsCoatom B.contravariant.radical ∧
    ∀ Q : Submodule U M, IsCoatom Q → Q = B.contravariant.radical := by
  have hp := form_radical_proper τ B hne
  have hle (Q : Submodule U M) (hQ : Q ≠ ⊤) : Q ≤ B.contravariant.radical := by
    intro x hx
    exact (B.contravariant.mem_radical x).mpr (proper_orthogonal H Δ μ f hf τ hτ B Q hQ hx)
  exact ⟨⟨hp,fun Q h => by by_contra hq; exact h.not_ge (hle Q hq)⟩,
    fun Q hQ => ((hQ.le_iff_eq hp).mp (hle Q hQ.ne_top)).symm⟩

include hf hτ in
theorem nondegenerate_iff_simple [Nontrivial M] (hne : B.bilin ≠ 0) :
    B.bilin.Nondegenerate ↔ IsSimpleModule U M := by
  constructor
  · intro hd
    apply (isSimpleModule_iff _ _).mpr
    constructor
    intro Q
    by_cases hQ : Q = ⊤
    · exact Or.inr hQ
    exact Or.inl (eq_bot_iff.mpr (fun x hx =>
      hd.1 x (proper_orthogonal H Δ μ f hf τ hτ B Q hQ hx)))
  · intro hs
    have hz : B.contravariant.radical = ⊥ :=
      (eq_bot_or_eq_top _).resolve_right (form_radical_proper τ B hne)
    have hl : B.bilin.SeparatingLeft := by
      intro x hx
      have hm := (B.contravariant.mem_radical x).mpr hx
      rw [hz] at hm
      exact hm
    exact ⟨hl,fun x hx => hl x (fun y => (B.symmetric x y).trans (hx y))⟩

end Vanishing

section Existence
variable [IsAlgClosed K] [Nontrivial M]
local notation "tr" => Chevalley.rootAntiInvolution H Δ
include hf in
theorem normalized_on_highest :
    ∃! B : LinearMap.BilinForm K M, IsContravariant (tr) B ∧ B (f (g₀)) (f (g₀)) = 1 := by
  let e := f.quotKerEquivOfSurjective hf
  have hk : f.ker ≠ ⊤ := by
    intro he
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨y,rfl⟩ := hf x
    exact hx (show y ∈ f.ker by rw [he]; trivial)
  let C := highestWeightQuotientForm H Δ μ f.ker hk
  let a := e.symm.toLinearMap
  let B := C.bilin.compl₁₂ (a.restrictScalars K) (a.restrictScalars K)
  have hc : IsContravariant (tr) B := by
    intro u x y
    change C.bilin (a (u • x)) (a y) = C.bilin (a x) (a (unop ((tr).envelopingHom u) • y))
    rw [a.map_smul,a.map_smul,C.contravariant]
  have hn : B (f (g₀)) (f (g₀)) = 1 := by
    change C.bilin (e.symm (e (f.ker.mkQ (g₀)))) (e.symm (e (f.ker.mkQ (g₀)))) = 1
    rw [LinearEquiv.symm_apply_apply]
    exact highestWeightQuotientForm_generator H Δ μ _ hk
  refine ⟨B,⟨hc,hn⟩,?_⟩
  rintro D ⟨hd,hn'⟩
  exact quotient_contravariant_ext H Δ μ (tr) (Chevalley.rootAntiInvolution_cartan H Δ)
    f hf D B hd hc (hn'.trans hn.symm)

end Existence
end BGG.Verma
