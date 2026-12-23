import BGG.Center.SimpleReflection

/-! The three commutator identities of §1.4 as equalities in U(g).
They apply before any choice of a highest-weight module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Enveloping.SimplePowers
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

local notation "G" => generatorBasis H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K
variable (i j : Δ.support)

theorem product {A : Type*} [Ring A] (x y z : A) :
    ⁅x,y*z⁆ = ⁅x,y⁆*z + y*⁅x,z⁆ := by
  simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
  abel

theorem distinct_raise (hij : j ≠ i) (k : ℕ) :
    ⁅ι ((G).e j),ι ((G).f i) ^ k⁆ = 0 := by
  induction k with
  | zero => simp [Ring.lie_def]
  | succ k ih =>
    rw [pow_succ,product,ih,← LieHom.map_lie,(G).lie_e_f_ne j i hij,map_zero,
      zero_mul,mul_zero,add_zero]

theorem cartan (t : H) (k : ℕ) :
    ⁅ι (t:L),ι ((G).f i) ^ k⁆ =
      -((k:K) * (G).baseSupp i t) • (ι ((G).f i) ^ k) := by
  have he : ⁅(t:L),(G).f i⁆ = -((G).baseSupp i t) • (G).f i := by
    rw [neg_smul,(G).baseSupp_apply_smul_f,neg_neg]
    rfl
  induction k with
  | zero => simp [Ring.lie_def]
  | succ k ih =>
    rw [pow_succ,product,ih,← LieHom.map_lie,he,map_smul,smul_mul_assoc,mul_smul_comm,
      Nat.cast_succ]
    module

theorem matching_raise (k : ℕ) :
    ⁅ι ((G).e i),ι ((G).f i) ^ (k+1)⁆ =
      ((k:K)+1) • ((ι ((G).f i) ^ k) * (ι ((G).h i) - (k:K) • (1:U))) := by
  let f := ι ((G).f i)
  let e := ι ((G).e i)
  let h := ι ((G).h i)
  have he : ⁅e,f⁆ = h := by
    exact (LieHom.map_lie (ι) ((G).e i) ((G).f i)).symm.trans
      (congrArg (ι) ((G).sl2 i).lie_e_f)
  have hh : h*f = f*h - (2:K) • f := by
    have ht : ⁅h,f⁆ = -(2:K) • f := by
      change ⁅ι ((G).h i),ι ((G).f i)⁆ = _
      rw [← LieHom.map_lie,((G).sl2 i).lie_lie_smul_f K,map_neg,map_smul,neg_smul]
    rw [Ring.lie_def,sub_eq_iff_eq_add,neg_smul] at ht
    rw [ht,sub_eq_add_neg,add_comm]
  change ⁅e,f ^ (k+1)⁆ = ((k:K)+1) • ((f ^ k) * (h - (k:K) • (1:U)))
  induction k with
  | zero => simp [he]
  | succ k ih =>
    rw [pow_succ f (k+1),product,ih,he,smul_mul_assoc,mul_assoc,sub_mul,hh,
      smul_mul_assoc,one_mul,pow_succ f k]
    simp only [mul_sub,mul_smul_comm,mul_one,mul_assoc,Nat.cast_succ]
    module

end BGG.Enveloping.SimplePowers
