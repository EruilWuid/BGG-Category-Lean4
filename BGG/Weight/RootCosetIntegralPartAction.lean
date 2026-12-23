import BGG.Weight.RootCosetIntegralPart

/-! Equivariance and stabilizers for the canonical integral-root projection. -/

noncomputable section

namespace BGG.Weight.RootCosetIntegralPart

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (ξ : H →ₗ[K] K)

local notation "S" => RootPairing.rootSpan (integralRootPairing H ξ) K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

include Δ in
/-- The integral-root projection is the identity on the subsystem span. -/
theorem project_coe (x : S) : project H ξ x.val = x :=
  eq_of_coroots H ξ Δ _ _ (project_coroot H ξ x.val)

/-- The ambient integral Weyl subgroup preserves its subsystem span in both directions. -/
theorem smul_mem_iff (g : rootCosetStabilizer H ξ) (x : H →ₗ[K] K) :
    g.val • x ∈ S ↔ x ∈ S := by
  rcases g with ⟨g,hg⟩
  have hi := rootCosetStabilizer_le_integralReflectionGroup H ξ hg
  suffices h : ∀ y : H →ₗ[K] K, g • y ∈ S ↔ y ∈ S from h x
  clear hg
  induction hi using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    intro y
    let r := RootPairing.Equiv.reflection (rootSystem H) i.val
    change r • y ∈ S ↔ y ∈ S
    have step (z : H →ₗ[K] K) (hz : z ∈ S) : r • z ∈ S := by
      change RootPairing.Equiv.reflection (rootSystem H) i.val • z ∈ S
      rw [RootPairing.Equiv.reflection_smul,RootPairing.reflection_apply]
      have hr : (rootSystem H).root i.val ∈ S :=
        ((integralRootPairing H ξ).rootSpanMem K i).property
      exact (S).sub_mem hz ((S).smul_mem _ hr)
    refine ⟨fun hy => ?_,step y⟩
    have hh := step (r • y) hy
    dsimp only [r] at hh
    simpa only [RootPairing.Equiv.reflection_smul,RootPairing.reflection_same] using hh
  | one => intro y; simp
  | mul a b _ _ ha hb =>
    intro y
    rw [mul_smul,ha,hb]
  | inv a _ ha =>
    intro y
    simpa only [smul_inv_smul] using (ha (a⁻¹ • y)).symm

include Δ in
/-- Projection commutes with the ambient ordinary action of the integral Weyl subgroup. -/
theorem project_smul (g : rootCosetStabilizer H ξ) (x : H →ₗ[K] K) :
    (project H ξ (g.val • x)).val = g.val • (project H ξ x).val := by
  let a := project H ξ x
  let r := x-a.val
  let b : S := ⟨g.val • a.val,(smul_mem_iff H ξ g a.val).mpr a.property⟩
  have hr : project H ξ r = 0 := by
    dsimp only [r]
    rw [map_sub (project H ξ) x a.val,project_coe H Δ ξ]
    exact sub_self _
  have hsum : g.val • x = b.val+r := by
    change g.val • x = g.val • a.val + r
    calc
      _ = g.val • (a.val+r) := congrArg (fun v : H →ₗ[K] K => g.val • v) (by dsimp only [r]; abel)
      _ = _ := by
        rw [smul_add]
        exact congrArg (fun v : H →ₗ[K] K => g.val • a.val+v) (remainder_fixed H ξ x g)
  rw [hsum,map_add (project H ξ) b.val r,project_coe H Δ ξ,hr,add_zero]

/-- The input and projected weight have exactly the same stabilizer in the integral group. -/
theorem fixes_iff (g : rootCosetStabilizer H ξ) (x : H →ₗ[K] K) :
    g.val • x = x ↔ g.val • (project H ξ x).val = (project H ξ x).val := by
  calc
    g.val • x = x ↔ g.val • x - x = 0 := sub_eq_zero.symm
    _ ↔ g.val • (project H ξ x).val - (project H ξ x).val = 0 := by rw [displacement H ξ x g]
    _ ↔ _ := sub_eq_zero

/-- The same fixed-subsystem projection also commutes with the shifted dot action. -/
theorem project_dot (g : rootCosetStabilizer H ξ) (x : H →ₗ[K] K) :
    (project H ξ (Center.dotAction H Δ g.val x)).val =
      Center.dotAction H Δ g.val (project H ξ x).val := by
  let r := Center.rho H Δ
  change (project H ξ (g.val • (x+r)-r)).val = g.val • ((project H ξ x).val+r)-r
  rw [map_sub (project H ξ) (g.val • (x+r)) r]
  change (project H ξ (g.val • (x+r))).val - (project H ξ r).val = _
  rw [project_smul H Δ ξ, map_add (project H ξ) x r]
  change g.val • ((project H ξ x).val+(project H ξ r).val)-(project H ξ r).val = _
  rw [smul_add,smul_add]
  have he := displacement H ξ r g
  calc
    _ = g.val • (project H ξ x).val + (g.val • (project H ξ r).val-(project H ξ r).val) := by abel
    _ = _ := by rw [← he]; abel

end BGG.Weight.RootCosetIntegralPart