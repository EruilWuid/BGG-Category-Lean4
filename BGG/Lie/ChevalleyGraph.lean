module
public import Mathlib.Algebra.Lie.Basis.Prod
import all Mathlib.Algebra.Lie.Basis.Prod
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import Mathlib.Algebra.Lie.Weights.Basic


noncomputable section
namespace BGG.Chevalley
open LieAlgebra LieModule

variable {K G L₁ L₂ : Type*} [Field K] [LieRing G] [LieAlgebra K G]
  [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]

lemma solvable_map_of_surjective (p : G →ₗ⁅K⁆ L₁) (hp : Function.Surjective p)
    (I : LieIdeal K G) [IsSolvable I] : IsSolvable (I.map p) := by
  let q : I →ₗ⁅K⁆ I.map p :=
    { toFun := fun x => ⟨p x, LieIdeal.mem_map x.property⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by intros; apply Subtype.ext; simp }
  apply Function.Surjective.lieAlgebra_isSolvable (f := q)
  intro y
  obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective hp y.property
  exact ⟨x, Subtype.ext hx⟩

/-- A subdirect product of two Lie algebras with trivial radical has trivial radical. -/
lemma hasTrivialRadical_of_subdirect [HasTrivialRadical K L₁] [HasTrivialRadical K L₂]
    (p : G →ₗ⁅K⁆ L₁) (q : G →ₗ⁅K⁆ L₂)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hinj : Function.Injective (fun x => (p x, q x))) : HasTrivialRadical K G := by
  apply hasTrivialRadical_of_no_solvable_ideals
  intro I hI
  let := hI
  have hpm : IsSolvable (I.map p) := solvable_map_of_surjective p hp I
  have hqm : IsSolvable (I.map q) := solvable_map_of_surjective q hq I
  have hpz : I ≤ p.ker := LieIdeal.map_eq_bot_iff.mp
    (HasTrivialRadical.eq_bot_of_isSolvable (I.map p))
  have hqz : I ≤ q.ker := LieIdeal.map_eq_bot_iff.mp
    (HasTrivialRadical.eq_bot_of_isSolvable (I.map q))
  apply bot_unique
  intro x hx
  change x = 0
  apply hinj
  exact Prod.ext (by simpa using hpz hx) (by simpa using hqz hx)

section Ideal
variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [CharZero K] [HasTrivialRadical K L] (H : LieSubalgebra K L)
  [H.IsCartanSubalgebra] [IsTriangularizable K H L]
open LieAlgebra.IsKilling

/-- In a split semisimple Lie algebra, an ideal is detected on the Cartan subalgebra. -/
lemma ideal_eq_bot_of_cartan (I : LieIdeal K L)
    (hI : ∀ x : H, (x : L) ∈ I → x = 0) : I = ⊥ := by
  have hroot : ∀ α : H.root, α ∉ I.rootSet := by
    intro α hα
    have hc : coroot (α : Weight K H L) = 0 :=
      hI _ (I.corootSubmodule_le hα (coe_coroot_mem_corootSubmodule _))
    have hz := coroot_eq_zero_iff.mp hc
    exact H.isNonZero_coe_root α hz
  have hr : I.restr H = ⊥ := by
    rw [I.restr_eq_iSup_sl2SubmoduleOfRoot (H := H)]
    simp [hroot]
  apply bot_unique
  intro x hx
  exact (show x ∈ (⊥ : LieSubmodule K H L) from hr ▸ hx)

end Ideal
section Graph
variable {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
  [CharZero K] [IsAlgClosed K] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
  [HasTrivialRadical K L₁] [HasTrivialRadical K L₂]
  {H₁ : LieSubalgebra K L₁} {H₂ : LieSubalgebra K L₂}
  (eι : ι₁ ≃ ι₂) (b₁ : LieAlgebra.Basis ι₁ H₁) (b₂ : LieAlgebra.Basis ι₂ H₂)
  (hA : b₁.A.reindex eι eι = b₂.A)
open LieAlgebra.Basis

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L₁] [FiniteDimensional K L₂] in
lemma basisProd_hasTrivialRadical : HasTrivialRadical K (b₁.prod eι b₂) := by
  apply hasTrivialRadical_of_subdirect
    ((LieHom.fst K L₁ L₂).comp (b₁.prod eι b₂).incl)
    ((LieHom.snd K L₁ L₂).comp (b₁.prod eι b₂).incl)
    (surjective_fst_prod eι b₁ b₂) (surjective_snd_prod eι b₁ b₂)
  intro x y h
  apply Subtype.ext
  exact h

-- The graph projection is injective for semisimple algebras.
include hA in
lemma basisProd_fst_injective : Function.Injective
    ((LieHom.fst K L₁ L₂).comp (b₁.prod eι b₂).incl) := by
  let := Fintype.ofFinite ι₁
  let := Fintype.ofFinite ι₂
  let := basisProd_hasTrivialRadical eι b₁ b₂
  let := (basisProd eι b₁ b₂ hA).isCartanSubalgebra
  rw [← LieHom.ker_eq_bot]
  apply ideal_eq_bot_of_cartan (prodCartan eι b₁ b₂)
  intro x hx
  apply (prodCartanEquiv eι b₁ b₂).injective
  apply Subtype.ext
  exact hx

/-- Semisimple extension of mathlib's simple-only `prodEquivLeft`. -/
def basisProdEquivLeft : b₁.prod eι b₂ ≃ₗ⁅K⁆ L₁ :=
  LieEquiv.ofBijective ((LieHom.fst K L₁ L₂).comp (b₁.prod eι b₂).incl)
    ⟨basisProd_fst_injective eι b₁ b₂ hA, surjective_fst_prod eι b₁ b₂⟩

/-- Matching generator bases give an equivalence for semisimple algebras. -/
public def equivOfBases : L₁ ≃ₗ⁅K⁆ L₂ :=
  (basisProdEquivLeft eι b₁ b₂ hA).symm.trans
    ((prodSymmEquiv eι b₁ b₂).symm.trans
      (basisProdEquivLeft eι.symm b₂ b₁ (by simpa using congrArg (Matrix.reindex eι.symm eι.symm) hA.symm)))

lemma equivOfBases_of_mem (x : L₁) (y : L₂) (hxy : (x,y) ∈ b₁.prod eι b₂) :
    equivOfBases eι b₁ b₂ hA x = y := by
  let z : b₁.prod eι b₂ := ⟨(x,y), hxy⟩
  have hz : (basisProdEquivLeft eι b₁ b₂ hA).symm x = z := by
    apply (basisProdEquivLeft eι b₁ b₂ hA).injective
    change (basisProdEquivLeft eι b₁ b₂ hA) ((basisProdEquivLeft eι b₁ b₂ hA).symm x) = x
    exact (basisProdEquivLeft eι b₁ b₂ hA).apply_symm_apply x

  change ((basisProdEquivLeft eι b₁ b₂ hA).symm x).val.2 = y
  rw [hz]

@[simp] public theorem equivOfBases_e (i : ι₁) :
    equivOfBases eι b₁ b₂ hA (b₁.e i) = b₂.e (eι i) := by
  apply equivOfBases_of_mem
  apply LieSubalgebra.subset_lieSpan
  exact Or.inl (Or.inr ⟨i, rfl⟩)

@[simp] public theorem equivOfBases_f (i : ι₁) :
    equivOfBases eι b₁ b₂ hA (b₁.f i) = b₂.f (eι i) := by
  apply equivOfBases_of_mem
  apply LieSubalgebra.subset_lieSpan
  exact Or.inr ⟨i, rfl⟩

@[simp] public theorem equivOfBases_h (i : ι₁) :
    equivOfBases eι b₁ b₂ hA (b₁.h i) = b₂.h (eι i) := by
  apply equivOfBases_of_mem
  exact h_mem_prod eι b₁ b₂ i

end Graph
end BGG.Chevalley












