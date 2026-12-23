import BGG.Verma.ResolutionEntries

/-! Exactness at the positive BGG degrees implies row support and all scalar
square relations, for an arbitrary choice of the differential maps. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable (D : Differentials H Δ lam) (hD : ExactAbove H Δ lam D)

include hD in
theorem differential_squared (n : ℕ) : D (n+1) ≫ D n = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact (hD n).linearMap_comp_eq_zero

include hD in
theorem part_square (n : ℕ) (w : Layer H Δ (n+2)) (v : Layer H Δ n) :
    letI := Fintype.ofFinite (Layer H Δ (n+1))
    ∑ j, part H Δ lam D w j ≫ part H Δ lam D j v = 0 := by
  let := Fintype.ofFinite (Layer H Δ (n+1))
  let B := summand H Δ lam (n := n+1)
  let f := biproduct.ι (summand H Δ lam) w ≫ D (n+1)
  let g := D n ≫ biproduct.π (summand H Δ lam) v
  have ht : ∑ j, biproduct.π B j ≫ biproduct.ι B j = 𝟙 (⨁ B) :=
    IsBilimit.total (biproduct.isBilimit B)
  calc
    _ = ∑ j, f ≫ (biproduct.π B j ≫ biproduct.ι B j) ≫ g := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [part,f,g,B,Category.assoc]
    _ = f ≫ (∑ j, biproduct.π B j ≫ biproduct.ι B j) ≫ g := by
      rw [Preadditive.sum_comp,Preadditive.comp_sum]
    _ = 0 := by
      rw [ht]
      change f ≫ 𝟙 (term H Δ lam (n+1)) ≫ g = 0
      rw [Category.id_comp]
      have hz := differential_squared H Δ lam D hD n
      simp only [f,g,Category.assoc,reassoc_of% hz,zero_comp,comp_zero]

include hD in
theorem coefficient_square (n : ℕ) (u : Layer H Δ (n+2)) (v : Layer H Δ n) :
    let := Fintype.ofFinite (Layer H Δ (n+1))
    ∑ j, coefficient H Δ lam hlam D u j * coefficient H Δ lam hlam D j v = 0 := by
  classical
  let := Fintype.ofFinite (Layer H Δ (n+1))
  let x := generator H Δ (Center.dotAction H Δ u.val.val lam)
  let y := anchor H Δ lam hlam u.val x
  have hy : y ≠ 0 := fun hy => generator_ne_zero H Δ _ ((anchor_injective H Δ lam hlam u.val)
    (hy.trans (map_zero _).symm))
  let eval : (summand H Δ lam u ⟶ summand H Δ lam v) →+ Space H Δ lam :=
    { toFun := fun f => anchor H Δ lam hlam v.val (f.hom.hom x)
      map_zero' := map_zero _
      map_add' := fun f g => map_add (anchor H Δ lam hlam v.val) (f.hom.hom x) (g.hom.hom x) }
  have he := congrArg (fun f => eval f) (part_square H Δ lam D hD n u v)
  change eval (∑ j, part H Δ lam D u j ≫ part H Δ lam D j v) = eval 0 at he
  rw [map_sum, map_zero] at he
  apply smul_left_injective K hy
  change (∑ j, coefficient H Δ lam hlam D u j * coefficient H Δ lam hlam D j v) • y = (0 : K) • y
  rw [Finset.sum_smul, zero_smul]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  have h₁ := DFunLike.congr_fun (anchor_part H Δ lam hlam D u j) x
  have h₂ := DFunLike.congr_fun (anchor_part H Δ lam hlam D j v) ((part H Δ lam D u j).hom.hom x)
  change anchor H Δ lam hlam j.val ((part H Δ lam D u j).hom.hom x) =
    coefficient H Δ lam hlam D u j • y at h₁
  change anchor H Δ lam hlam v.val ((part H Δ lam D j v).hom.hom
      ((part H Δ lam D u j).hom.hom x)) =
    coefficient H Δ lam hlam D j v • anchor H Δ lam hlam j.val
      ((part H Δ lam D u j).hom.hom x) at h₂
  rw [h₁, smul_smul] at h₂
  change (coefficient H Δ lam hlam D u j * coefficient H Δ lam hlam D j v) • y =
    anchor H Δ lam hlam v.val ((part H Δ lam D j v).hom.hom
      ((part H Δ lam D u j).hom.hom x))
  rw [mul_comm]
  exact h₂.symm

include hlam hD in
theorem exists_nonzero_part (n : ℕ) (w : Layer H Δ (n+1)) :
    ∃ v : Layer H Δ n, part H Δ lam D w v ≠ 0 := by
  classical
  by_contra! hz
  let μ := Center.dotAction H Δ w.val.val lam
  let p := biproduct.π (summand H Δ lam) w
  let i := biproduct.ι (summand H Δ lam) w
  let q : summand H Δ lam w ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom (maximalSubmodule H Δ μ).mkQ)
  have hkill : i ≫ D n = 0 := by
    apply biproduct.hom_ext _ _
    intro v
    calc
      _ = part H Δ lam D w v := Category.assoc _ _ _
      _ = 0 := hz v
      _ = _ := (show (0 : summand H Δ lam w ⟶ term H Δ lam n) ≫ biproduct.π (summand H Δ lam) v = 0 from zero_comp).symm
  have hin : D (n+1) ≫ p ≫ q = 0 := by
    apply biproduct.hom_ext' _ _
    intro v
    have hne : Center.dotAction H Δ v.val.val lam ≠ μ := by
      intro h
      have hv := Weight.dominant_weylDot_injective H Δ hlam h
      have hh := congrArg (RootWords.length (rootSystem H) Δ) hv
      rw [v.property, w.property] at hh
      omega
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact VermaResolution.range_le_maximal_of_ne H Δ hne
      (part H Δ lam D v w).hom.hom ⟨x,rfl⟩
  let z := generator H Δ μ
  have hcycle : (D n).hom.hom (i.hom.hom z) = 0 :=
    DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hkill) z
  obtain ⟨y,hy⟩ := ((hD n) _).mp hcycle
  have hh := DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hin) y
  change q.hom.hom (p.hom.hom ((D (n+1)).hom.hom y)) = 0 at hh
  rw [hy] at hh
  have hip : p.hom.hom (i.hom.hom z) = z :=
    DFunLike.congr_fun (congrArg (fun f => f.hom.hom) (biproduct.ι_π_self (summand H Δ lam) w)) z
  rw [hip] at hh
  exact simpleGenerator_ne_zero H Δ μ hh

end BGG.Verma.ResolutionMaps
