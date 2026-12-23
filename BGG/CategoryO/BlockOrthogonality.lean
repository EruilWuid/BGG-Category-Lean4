import BGG.CategoryO.ContravariantOrthogonality
import BGG.Center.RootCosetCompatibility

/-! Orthogonality for full blocks, including different cosets with the same central character (§4.9). -/
set_option Elab.async false
noncomputable section
namespace BGG.ContravariantForm
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
variable {M : Type u} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  (B : ContravariantForm (M := M) (Chevalley.rootAntiInvolution H Δ))
local notation "Label" => RootCoset H × (Subalgebra.center K U →ₐ[K] K)
local notation "piece" => Center.rootCentralComponent (M := M) H

theorem coset_orthogonal {p q : RootCoset H} (hne : p ≠ q) {v w : M}
    (hv : v ∈ rootCosetSubmodule H p) (hw : w ∈ rootCosetSubmodule H q) :
    B.bilin v w = 0 := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  have hleft : rootCosetWeightSpace (M:=M) H p ≤ (B.bilin.flip w).ker := by
    apply iSup₂_le
    intro μ hμ x hx
    have hright : rootCosetWeightSpace (M:=M) H q ≤ (B.bilin x).ker := by
      apply iSup₂_le
      intro ν hν y hy
      have h : μ ≠ ν := fun he => hne (hμ.symm.trans ((congrArg (rootCosetOf H) he).trans hν))
      exact B.root_weight_orthogonal H Δ μ ν h x y hx hy
    exact hright hw
  exact hleft hv

theorem block_orthogonal {p q : Label} (hne : p ≠ q) {v w : M}
    (hv : v ∈ piece p) (hw : w ∈ piece q) : B.bilin v w = 0 := by
  by_cases hc : p.2 = q.2
  · exact B.coset_orthogonal H Δ (fun e => hne (Prod.ext e hc)) hv.1 hw.1
  · exact B.central_orthogonal H Δ hc hv.2 hw.2

theorem block_restriction_nondegenerate (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hn : B.bilin.Nondegenerate) (p : Label) :
    (B.bilin.restrict ((piece p).restrictScalars K)).Nondegenerate := by
  have hl : (B.bilin.restrict ((piece p).restrictScalars K)).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    apply hn.1 x.val
    intro y
    have hy : y ∈ ⨆ q, piece q := by
      rw [Center.rootCentralComponent_iSup_eq_top H Δ hM]
      trivial
    refine Submodule.iSup_induction _ (motive := fun v => B.bilin x.val v = 0) hy ?_ ?_ ?_
    · intro q v hv
      by_cases h : p = q
      · subst q
        exact hx ⟨v,hv⟩
      · exact B.block_orthogonal H Δ h x.property hv
    · exact map_zero _
    · intro v w hv hw
      rw [map_add,hv,hw,zero_add]
  exact ⟨hl,fun y hy => hl y (fun x => (B.symmetric _ _).trans (hy x))⟩

end BGG.ContravariantForm
