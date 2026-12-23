import BGG.Center.ShapovalovDegree

/-! Root eigenvectors and words for the sharper form of the degree estimate in §5.9.
A letter with zero vector is permitted so that brackets of non-opposite weights
need no case split on the existence of the sum root. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.RootProduct
open BGG.PBW BGG.Enveloping
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L}
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "ι" => UniversalEnvelopingAlgebra.ι K


structure Letter (H : LieSubalgebra K L) where
  val : L
  wt : H →ₗ[K] K
  ne : wt ≠ 0
  eig : ∀ h : H, ⁅(h:L),val⁆ = wt h • val

def product (u : List (Letter H)) : U := (u.map fun x => ι x.val).prod

@[simp] theorem product_nil : product ([] : List (Letter H)) = 1 := rfl

@[simp] theorem product_cons (x : Letter H) (u : List (Letter H)) :
    product (x::u) = ι x.val * product u := by simp only [product,List.map_cons,List.prod_cons]

@[simp] theorem product_append (u v : List (Letter H)) :
    product (u ++ v) = product u * product v := by
  simp only [product,List.map_append,List.prod_append]

def charge (f : Wt → ℤ) (u : List (Letter H)) : ℤ := (u.map fun x => f x.wt).sum

@[simp] theorem charge_nil (f : Wt → ℤ) : charge f [] = 0 := rfl

@[simp] theorem charge_cons (f : Wt → ℤ) (x : Letter H) (u : List (Letter H)) :
    charge f (x::u) = f x.wt + charge f u := by simp only [charge,List.map_cons,List.sum_cons]

@[simp] theorem charge_append (f : Wt → ℤ) (u v : List (Letter H)) :
    charge f (u ++ v) = charge f u + charge f v := by
  simp only [charge,List.map_append,List.sum_append]

theorem bracket_weight (x y : Letter H) (h : H) :
    ⁅(h:L),⁅x.val,y.val⁆⁆ = (x.wt+y.wt) h • ⁅x.val,y.val⁆ := by
  rw [leibniz_lie,x.eig,y.eig,smul_lie,lie_smul,LinearMap.add_apply,add_smul]

def bracketLetter (x y : Letter H) (h : x.wt+y.wt ≠ 0) : Letter H :=
  ⟨⁅x.val,y.val⁆,x.wt+y.wt,h,bracket_weight x y⟩

theorem bracket_mem_cartan [H.IsCartanSubalgebra] (x y : Letter H) (h : x.wt+y.wt = 0) : ⁅x.val,y.val⁆ ∈ H := by
  suffices hm : ⁅x.val,y.val⁆ ∈ H.normalizer by
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hm
  apply (H.mem_normalizer_iff' _).mpr
  intro a ha
  have he := bracket_weight x y ⟨a,ha⟩
  rw [h,LinearMap.zero_apply,zero_smul] at he
  exact he.symm ▸ H.zero_mem

theorem interchange (x y : L) : ι x * ι y = ι y * ι x + ι ⁅x,y⁆ := by
  rw [LieHom.map_lie,Ring.lie_def]
  abel

theorem push_cartan (h : H) (v : List (Letter H)) :
    ι (h:L) * product v = product v * ι (h:L) +
      ((v.map Letter.wt).sum h) • product v := by
  induction v with
  | nil => simp only [product_nil,mul_one,one_mul,List.map_nil,List.sum_nil,LinearMap.zero_apply,zero_smul,add_zero]
  | cons x v ih =>
    rw [product_cons,← mul_assoc,interchange (h:L) x.val,x.eig,map_smul,add_mul,
      mul_assoc,ih,List.map_cons,List.sum_cons,LinearMap.add_apply,mul_add,
      smul_mul_assoc,mul_smul_comm,add_smul,mul_assoc]
    abel

end BGG.Center.RootProduct
