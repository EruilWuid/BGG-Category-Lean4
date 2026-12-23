import BGG.Weight.WeylReflectionPolynomial

/-! The reflection invariant algebra and the free rank two decomposition. -/
noncomputable section
namespace BGG.Center.WeylReflectionPolynomial
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K

def fixed (i : Δ.support) : Subalgebra K A where
  carrier := {p | reflect H Δ i p = p}
  mul_mem' {a b} ha hb := by change reflect H Δ i (a*b) = a*b; rw [map_mul,ha,hb]
  add_mem' {a b} ha hb := by change reflect H Δ i (a+b) = a+b; rw [map_add,ha,hb]
  zero_mem' := map_zero _
  one_mem' := map_one _
  algebraMap_mem' k := (reflect H Δ i).commutes k

def fixedPairMap (i : Δ.support) : (fixed H Δ i × fixed H Δ i) →ₗ[fixed H Δ i] A where
  toFun x := x.1.val + line H Δ i * x.2.val
  map_add' x y := by
    change x.1.val + y.1.val + line H Δ i * (x.2.val + y.2.val) = _
    change _ = x.1.val + line H Δ i * x.2.val + (y.1.val + line H Δ i * y.2.val)
    ring
  map_smul' k x := by
    change k.val * x.1.val + line H Δ i * (k.val * x.2.val) =
      k.val * (x.1.val + line H Δ i * x.2.val)
    ring

set_option maxHeartbeats 800000

/-- The polynomial ring is the direct sum of its fixed subalgebra and the coroot
line times that same subalgebra. -/
def fixedPairEquiv (i : Δ.support) : (fixed H Δ i × fixed H Δ i) ≃ₗ[fixed H Δ i] A := by
  apply LinearEquiv.ofBijective (fixedPairMap H Δ i)
  constructor
  · intro x y h
    change x.1.val + line H Δ i * x.2.val = y.1.val + line H Δ i * y.2.val at h
    have h' := congrArg (reflect H Δ i) h
    rw [map_add,map_add,map_mul,map_mul,reflect_line,
      show reflect H Δ i x.1.val = x.1.val from x.1.property,
      show reflect H Δ i x.2.val = x.2.val from x.2.property,
      show reflect H Δ i y.1.val = y.1.val from y.1.property,
      show reflect H Δ i y.2.val = y.2.val from y.2.property] at h'
    have h₂ : (2:A) * (line H Δ i * (x.2.val-y.2.val)) = 0 := by linear_combination h - h'
    have h₂' := (mul_eq_zero.mp h₂).resolve_left two_ne_zero
    have hy : x.2.val = y.2.val :=
      sub_eq_zero.mp ((mul_eq_zero.mp h₂').resolve_left (line_ne_zero H Δ i))
    exact Prod.ext (Subtype.ext (add_right_cancel (hy ▸ h))) (Subtype.ext hy)
  · intro p
    obtain ⟨t,ht⟩ := line_dvd_sub_reflect H Δ i p
    have hs := congrArg (reflect H Δ i) ht
    rw [map_sub,map_mul,reflect_involutive,reflect_line] at hs
    have hz : line H Δ i * (reflect H Δ i t-t) = 0 := by linear_combination ht + hs
    have htfix := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (line_ne_zero H Δ i))
    let c : A := C ((2:K)⁻¹)
    have hc : c+c = 1 := by
      change C ((2 : K)⁻¹) + C ((2 : K)⁻¹) = 1
      rw [← map_add, show (2 : K)⁻¹ + (2 : K)⁻¹ = 1 by norm_num, map_one]
    have hcfix : reflect H Δ i c = c := by
      change reflect H Δ i (algebraMap K A ((2:K)⁻¹)) = algebraMap K A ((2:K)⁻¹)
      exact (reflect H Δ i).commutes _
    let a : fixed H Δ i :=
      ⟨c*(p+reflect H Δ i p),by change reflect H Δ i _ = _; rw [map_mul,hcfix,map_add,reflect_involutive,add_comm (reflect H Δ i p) p]⟩
    let b : fixed H Δ i :=
      ⟨c*t,by change reflect H Δ i _ = _; rw [map_mul,hcfix,htfix]⟩
    refine ⟨(a,b),?_⟩
    change c*(p+reflect H Δ i p) + line H Δ i*(c*t) = p
    calc
      _ = c*((p+reflect H Δ i p)+line H Δ i*t) := by ring
      _ = c*(p+p) := by rw [← ht]; abel
      _ = (c+c)*p := by ring
      _ = p := by rw [hc,one_mul]

end BGG.Center.WeylReflectionPolynomial
