import BGG.CategoryO.RelativeBorelInductionAdjunction
import BGG.Enveloping.FiltrationFinite
import BGG.CategoryO.VermaFlagFree
import BGG.Verma.FiniteTensorVermaFiltration

/-! Humphreys §1.3. Induction of a finite-dimensional Cartan-semisimple
Borel module lands in category O. The positive nilradical preserves the
images of the ordinary word-degree filtration after tensoring. -/
set_option Elab.async false
noncomputable section
namespace BGG.RelativeBorelInduction
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel BGG.PBW
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "fᵇ" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "A" => induceModule H Δ
local notation "B" => Module.finBasis K L
local notation "F" => wordFiltration (Module.finBasis K L)
local notation "N" => nPos H Δ
local notation "z" => UniversalEnvelopingAlgebra.ι K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

section
omit [IsAlgClosed K]
variable (X : ModuleCat.{u} (UniversalEnvelopingAlgebra K (bPos H Δ)))
local notation "t" => Induction.tensor (V := X) (fᵇ)

def piece (d : ℕ) : Submodule K (A X) :=
  Submodule.span K {x | ∃ a : U, a ∈ F d ∧ ∃ v : X, t a v = x}

theorem piece_mem {d : ℕ} (a : U) (ha : a ∈ F d) (v : X) :
    t a v ∈ piece H Δ X d := Submodule.subset_span ⟨a,ha,v,rfl⟩

theorem piece_mono : Monotone (piece H Δ X) := by
  intro i j hij
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,v,rfl⟩
  exact piece_mem H Δ X a (wordFiltration_mono B hij ha) v

theorem exhaustive (x : A X) : ∃ d, x ∈ piece H Δ X d := by
  obtain ⟨w,rfl⟩ := (Induction.relations (V:=X) (fᵇ)).mkQ_surjective x
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨d,h⟩ := exists_mem_wordFiltration B a
    exact ⟨d,piece_mem H Δ X a h v⟩
  | add w y hw hy =>
    obtain ⟨i,hi⟩ := hw
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j,?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (piece_mono H Δ X (le_max_left _ _) hi)
      (piece_mono H Δ X (le_max_right _ _) hj)

theorem piece_finite [Module.Finite K X] (d : ℕ) :
    Module.Finite K (piece H Δ X d) := by
  let := wordFiltration_finite B d
  let q := ((Induction.relations (V:=X) (fᵇ)).mkQ.restrictScalars K).comp
    ((F d).subtype.rTensor X)
  have he : piece H Δ X d ≤ q.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,v,rfl⟩
    exact ⟨(⟨a,ha⟩ : F d) ⊗ₜ[K] v,rfl⟩
  exact Submodule.finiteDimensional_of_le he

theorem piece_stable (d : ℕ) (x : N) {w : A X} (hw : w ∈ piece H Δ X d) :
    ⁅x,w⁆ ∈ piece H Δ X d := by
  let y : bPos H Δ := ⟨x.val,Submodule.mem_sup_right x.property⟩
  let bₓ : Uᵇ := UniversalEnvelopingAlgebra.ι K y
  let g : U := (z) x.val
  have he : (fᵇ) bₓ = g := PBW.envelopingMap_iota _ _
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a,ha,v,rfl⟩ := hw
    change g • t a v ∈ _
    have ht : t (g*a) v = t (g*a-a*g) v + t a (bₓ • v) := by
      rw [← Induction.tensor_balance,he]
      change (Induction.relations (V:=X) (fᵇ)).mkQ _ = (Induction.relations (V:=X) (fᵇ)).mkQ _ +
        (Induction.relations (V:=X) (fᵇ)).mkQ _
      rw [← map_add, ← TensorProduct.add_tmul, sub_add_cancel]
    rw [Induction.smul_tensor,ht]
    exact Submodule.add_mem _ (piece_mem H Δ X _ (adjoint_mem_wordFiltration B d x.val ha) v)
      (piece_mem H Δ X a ha _)
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem induced_locallyFinite [Module.Finite K X] : LocallyFinite K N (A X) := by
  intro w
  obtain ⟨d,hd⟩ := exhaustive H Δ X w
  let P : LieSubmodule K N (A X) :=
    { piece H Δ X d with lie_mem := fun {x _} h => piece_stable H Δ X d x h }
  have hle : LieSubmodule.lieSpan K N ({w} : Set (A X)) ≤ P := by
    rw [LieSubmodule.lieSpan_le]
    exact Set.singleton_subset_iff.mpr hd
  let := piece_finite H Δ X d
  exact Submodule.finiteDimensional_of_le (show
    (LieSubmodule.lieSpan K N ({w} : Set (A X))).toSubmodule ≤ piece H Δ X d from hle)

theorem induced_finite [Module.Finite K X] : Module.Finite U (A X) := by
  change Module.Finite U ((U ⊗[K] X) ⧸ Induction.relations (V := X) (fᵇ))
  infer_instance

end

variable (X : ModuleCat.{u} (UniversalEnvelopingAlgebra K (bPos H Δ)))
/-- Freeness with the correct number of basis vectors, for arbitrary finite input. -/
theorem induced_negative_basis [Module.Finite K X] :
    letI := negativeEnvelopingModule H Δ (A X)
    Nonempty (Basis (Fin (finrank K X)) (UniversalEnvelopingAlgebra K (nNeg H Δ)) (A X)) := by
  obtain ⟨G,hG⟩ := Verma.exists_inducedVermaFiltration_of_isAlgClosed H Δ (V := X)
  let := negativeEnvelopingModule H Δ (A X)
  rw [← hG]
  exact ⟨StandardFiltration.negativeBasis H Δ G⟩

theorem induced_in_categoryO (Y : Wᵇ) [Module.Finite K Y.obj] :
    IsInCategoryO K L H N (A Y.obj) :=
  ⟨induced_finite H Δ Y.obj,induced_weight_semisimple H Δ Y,induced_locallyFinite H Δ Y.obj⟩

end BGG.RelativeBorelInduction
