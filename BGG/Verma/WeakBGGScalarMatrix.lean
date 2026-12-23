import BGG.Verma.WeakBGGMatrixRelations
import BGG.Verma.BGGNecessity
import BGG.Verma.HomDimension

noncomputable section
namespace BGG.Verma.WeakBGGScalarMatrix
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct
set_option maxHeartbeats 1600000
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
-- All anchors are indexed by actual Weyl elements.
local notation "U" => UniversalEnvelopingAlgebra K L

include hlam
theorem embeds_dominant (w : (rootSystem H).weylGroup) : Embeds H Δ (Center.dotAction H Δ w.val lam) lam := by
  apply (embeds_iff_strongLinkage H Δ _ _).mpr
  have hw : Weight.WeylBruhatLE H Δ 1 w := by
    obtain ⟨a,ha,rfl⟩ := Weight.exists_weylReduced H Δ w
    exact (Weight.weylBruhatLE_iff_reduced_subword H Δ 1 a ha).mpr
      ⟨[], List.nil_sublist _, by simp [Weight.WeylReduced], rfl⟩
  simpa using (Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hlam w 1).mpr hw

def anchor (w : (rootSystem H).weylGroup) : Space H Δ (Center.dotAction H Δ w.val lam) →ₗ[U] Space H Δ lam :=
  (embeds_dominant H Δ lam hlam w).choose

theorem anchor_injective (w : (rootSystem H).weylGroup) : Function.Injective (anchor H Δ lam hlam w) :=
  (embeds_dominant H Δ lam hlam w).choose_spec

theorem anchor_ne_zero (w : (rootSystem H).weylGroup) : anchor H Δ lam hlam w ≠ 0 := by
  intro h
  apply generator_ne_zero H Δ (Center.dotAction H Δ w.val lam)
  apply anchor_injective H Δ lam hlam w
  rw [h]; rfl

private theorem scalar_exists {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    ∃ c : K, (anchor H Δ lam hlam v.val).comp (component H Δ lam hlam w v).hom.hom =
      c • anchor H Δ lam hlam w.val :=
  hom_eq_scalar_of_ne_zero H Δ _ _ _ (anchor_ne_zero H Δ lam hlam w.val) _

def scalar {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) : K :=
  (scalar_exists H Δ lam hlam w v).choose

theorem anchor_component {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    (anchor H Δ lam hlam v.val).comp (component H Δ lam hlam w v).hom.hom =
      scalar H Δ lam hlam w v • anchor H Δ lam hlam w.val :=
  (scalar_exists H Δ lam hlam w v).choose_spec

theorem scalar_zero_iff {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    scalar H Δ lam hlam w v = 0 ↔ component H Δ lam hlam w v = 0 := by
  have h := anchor_component H Δ lam hlam w v
  constructor
  · intro hz
    rw [hz, zero_smul] at h
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply anchor_injective H Δ lam hlam v.val
    have hx := DFunLike.congr_fun h x
    change anchor H Δ lam hlam v.val ((component H Δ lam hlam w v).hom.hom x) = 0 at hx
    change anchor H Δ lam hlam v.val ((component H Δ lam hlam w v).hom.hom x) =
      anchor H Δ lam hlam v.val 0
    rw [hx, map_zero]
  · intro hz
    rw [hz] at h
    apply smul_left_injective K (anchor_ne_zero H Δ lam hlam w.val)
    calc
      _ = (anchor H Δ lam hlam v.val).comp 0 := h.symm
      _ = 0 := LinearMap.comp_zero _
      _ = _ := (zero_smul K _).symm

theorem scalar_square (n : ℕ) (u : Layer H Δ (n+2)) (v : Layer H Δ n) :
    letI := Fintype.ofFinite (Layer H Δ (n+1))
    ∑ j, scalar H Δ lam hlam u j * scalar H Δ lam hlam j v = 0 := by
  classical
  letI := Fintype.ofFinite (Layer H Δ (n+1))
  let x := generator H Δ (Center.dotAction H Δ u.val.val lam)
  let y := anchor H Δ lam hlam u.val x
  have hy : y ≠ 0 := fun hy => generator_ne_zero H Δ _ ((anchor_injective H Δ lam hlam u.val)
    (hy.trans (map_zero _).symm))
  let eval : (summand H Δ lam u ⟶ summand H Δ lam v) →+ Space H Δ lam :=
    { toFun := fun f => anchor H Δ lam hlam v.val (f.hom.hom x)
      map_zero' := map_zero _
      map_add' := fun f g => map_add (anchor H Δ lam hlam v.val) (f.hom.hom x) (g.hom.hom x) }
  have he := congrArg (fun f => eval f) (WeakBGGMatrixRelations.component_square H Δ lam hlam n u v)
  change eval (∑ j, component H Δ lam hlam u j ≫ component H Δ lam hlam j v) = eval 0 at he
  rw [map_sum, map_zero] at he
  apply smul_left_injective K hy
  change (∑ j, scalar H Δ lam hlam u j * scalar H Δ lam hlam j v) • y = (0 : K) • y
  rw [Finset.sum_smul, zero_smul]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  have h₁ := DFunLike.congr_fun (anchor_component H Δ lam hlam u j) x
  have h₂ := DFunLike.congr_fun (anchor_component H Δ lam hlam j v) ((component H Δ lam hlam u j).hom.hom x)
  change anchor H Δ lam hlam j.val ((component H Δ lam hlam u j).hom.hom x) =
    scalar H Δ lam hlam u j • y at h₁
  change anchor H Δ lam hlam v.val ((component H Δ lam hlam j v).hom.hom
      ((component H Δ lam hlam u j).hom.hom x)) =
    scalar H Δ lam hlam j v • anchor H Δ lam hlam j.val
      ((component H Δ lam hlam u j).hom.hom x) at h₂
  rw [h₁, smul_smul] at h₂
  change (scalar H Δ lam hlam u j * scalar H Δ lam hlam j v) • y =
    anchor H Δ lam hlam v.val ((component H Δ lam hlam j v).hom.hom
      ((component H Δ lam hlam u j).hom.hom x))
  rw [mul_comm]
  exact h₂.symm

end BGG.Verma.WeakBGGScalarMatrix
