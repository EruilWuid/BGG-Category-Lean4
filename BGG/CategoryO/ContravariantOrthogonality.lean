import BGG.Enveloping.ContravariantForm
import BGG.Jantzen.CentralSelfAdjoint
import BGG.Center.Blocks

/-! Orthogonality of distinct generalized central-character summands (§3.14(e)). -/
noncomputable section
namespace BGG.ContravariantForm
open Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
section General
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Generalized eigenvectors for distinct eigenvalues of a self-adjoint
operator are orthogonal. This needs no bound on the dimension. -/
theorem orthogonal_of_powers (B : LinearMap.BilinForm K M) (T : Module.End K M)
    (hs : ∀ x y, B (T x) y = B x (T y))
    (a b : K) (hne : a ≠ b) (i j : ℕ) (x y : M)
    (hx : ((T - algebraMap K (Module.End K M) a)^i) x = 0)
    (hy : ((T - algebraMap K (Module.End K M) b)^j) y = 0) : B x y = 0 := by
  induction i generalizing x j y with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hx
    rw [hx,map_zero,LinearMap.zero_apply]
  | succ i hi =>
    induction j generalizing y with
    | zero =>
      rw [pow_zero,Module.End.one_apply] at hy
      rw [hy,map_zero]
    | succ j hj =>
      have hl := hi (j+1) ((T - algebraMap K (Module.End K M) a) x) y
        (by rwa [← Module.End.mul_apply,← pow_succ]) hy
      have hr := hj ((T - algebraMap K (Module.End K M) b) y)
        (by rwa [← Module.End.mul_apply,← pow_succ])
      change B (T x - a • x) y = 0 at hl
      change B x (T y - b • y) = 0 at hr
      rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hs] at hl
      rw [map_sub,map_smul,smul_eq_mul] at hr
      exact (mul_eq_mul_right_iff.mp ((sub_eq_zero.mp hl).symm.trans
        (sub_eq_zero.mp hr))).resolve_left hne

end General
universe u
variable {K L M : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "τ" => Chevalley.rootAntiInvolution H Δ

theorem central_orthogonal (B : ContravariantForm (M := M) (τ))
    {χ ψ : Subalgebra.center K U →ₐ[K] K} (hne : χ ≠ ψ) {x y : M}
    (hx : x ∈ Center.centralCharacterSpace χ) (hy : y ∈ Center.centralCharacterSpace ψ) :
    B.bilin x y = 0 := by
  obtain ⟨z,hz⟩ : ∃ z, χ z ≠ ψ z := by
    by_contra! he
    exact hne (AlgHom.ext he)
  obtain ⟨i,hi⟩ := (Center.mem_centralCharacterSpace χ x).mp hx z
  obtain ⟨j,hj⟩ := (Center.mem_centralCharacterSpace ψ y).mp hy z
  refine orthogonal_of_powers B.bilin (Center.centralAction z) ?_ _ _ hz i j x y hi hj
  intro v w
  rw [Center.centralAction_apply,Center.centralAction_apply,B.contravariant,
    CoefficientEnveloping.rootTranspose_center_fixed H Δ z]

end BGG.ContravariantForm
