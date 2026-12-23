import BGG.Lie.CEFreeShuffle
import BGG.Enveloping.FiltrationFinite

noncomputable section
namespace BGG.CEPBWFiltration
open Module CEAugmentation PBW
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L
variable (b : Basis I R L)

def level (n d : ℕ) : Submodule R (U ⊗[R] (⋀[R]^n L)) :=
  Submodule.span R {t | ∃ u ∈ wordFiltration b d, ∃ w : ⋀[R]^n L, u ⊗ₜ[R] w = t}

theorem tmul_mem (n d : ℕ) {u : U} (hu : u ∈ wordFiltration b d) (w : ⋀[R]^n L) :
    u ⊗ₜ[R] w ∈ level b n d := Submodule.subset_span ⟨u, hu, w, rfl⟩

theorem action_filtered (n d : ℕ) : level b (n+1) d ≤
    (level b n (d+1)).comap ((freeActionBoundary n).restrictScalars R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, w, rfl⟩
  let T := level b n (d+1)
  let p := ((freeActionBoundary (R := R) (L := L) n).restrictScalars R).comp
    (TensorProduct.mk R U _ u)
  change w ∈ T.comap p
  have htop : (⊤ : Submodule R (⋀[R]^(n+1) L)) ≤ T.comap p := by
    rw [← exteriorPower.ιMulti_span R (n+1) L]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change u • freeActionWedge n (exteriorPower.ιMulti R (n+1) v) ∈ T
    rw [freeActionWedge_ιMulti, Finset.smul_sum]
    apply T.sum_mem
    intro i _
    rw [smul_comm u, TensorProduct.smul_tmul', smul_eq_mul]
    exact T.toAddSubgroup.zsmul_mem (tmul_mem b _ _
      (mul_mem_wordFiltration b hu (iota_mem_wordFiltration b (v i))) _) _
  exact htop Submodule.mem_top

theorem bracket_filtered (n d : ℕ) : level b (n+2) d ≤
    (level b (n+1) d).comap
      (((freeBoundaryHigher n) - (freeActionBoundary (n+1))).restrictScalars R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, w, rfl⟩
  change u • (freeActionWedge (n+1) w + (1 : U) ⊗ₜ[R] freeBracketWedge n w) -
    u • freeActionWedge (n+1) w ∈ level b (n+1) d
  rw [smul_add, add_sub_cancel_left, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact tmul_mem b _ _ hu _

end BGG.CEPBWFiltration
