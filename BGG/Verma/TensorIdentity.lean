import BGG.Verma.TensorIdentityUniversal

noncomputable section
namespace BGG.TensorIdentity
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftDistribMulAction LinearMap.instSMul LinearMap.instDistribMulAction
variable {K L B E V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing B] [LieAlgebra K B]
  [AddCommGroup E] [Module K E] [LieRingModule L E] [LieModule K L E] [LieRingModule B E] [LieModule K B E]
  [AddCommGroup V] [Module K V] [LieRingModule B V] [LieModule K B V]
variable (g : B →ₗ⁅K⁆ L)
variable (h : ∀ (x : B) (e : E), ⁅x,e⁆ = ⁅g x,e⁆)
local notation "UL" => UniversalEnvelopingAlgebra K L
local notation "UB" => UniversalEnvelopingAlgebra K B

local instance (priority := 50) moduleV : Module UB V := envelopingModule (LieModule.toEnd K B V)
local instance (priority := 50) towerV : IsScalarTower K UB V := envelopingModule_isScalarTower _
local instance (priority := 50) commV : SMulCommClass UB K V := (envelopingModule_smulCommClass _).symm

abbrev IndV := Induction.Space (V := V) (PBW.envelopingMap g)
local instance lieIndV : LieRingModule L (IndV (V := V) g) := lieRingModuleOfEnveloping (k := K) (g := L)
local instance lieModuleIndV : LieModule K L (IndV (V := V) g) := lieModuleOfEnveloping (k := K) (g := L)

@[reducible] local instance (priority := 2000) moduleEV : Module UB (E ⊗[K] V) :=
  envelopingModule (LieModule.toEnd K B (E ⊗[K] V))
local instance (priority := 3000) smulEV : SMul UB (E ⊗[K] V) := (moduleEV (K := K) (B := B) (E := E) (V := V)).toSMul
local instance towerEV : IsScalarTower K UB (E ⊗[K] V) := by
  exact envelopingModule_isScalarTower (LieModule.toEnd K B (E ⊗[K] V))

abbrev IndEV := Induction.Space (V := E ⊗[K] V) (PBW.envelopingMap g)
local instance lieIndEV : LieRingModule L (IndEV (E := E) (V := V) g) := lieRingModuleOfEnveloping (k := K) (g := L)
local instance lieModuleIndEV : LieModule K L (IndEV (E := E) (V := V) g) := lieModuleOfEnveloping (k := K) (g := L)

@[reducible] local instance (priority := 2000) moduleTarget : Module UL (E ⊗[K] IndV (V := V) g) :=
  envelopingModule (LieModule.toEnd K L (E ⊗[K] IndV (V := V) g))
local instance (priority := 3000) smulTarget : SMul UL (E ⊗[K] IndV (V := V) g) := (moduleTarget (E := E) g).toSMul
local instance towerTarget : IsScalarTower K UL (E ⊗[K] IndV (V := V) g) := envelopingModule_isScalarTower _
local instance commTarget : SMulCommClass UL K (E ⊗[K] IndV (V := V) g) :=
  (envelopingModule_smulCommClass _).symm

theorem iotaV (x : B) (v : V) : UniversalEnvelopingAlgebra.ι K x • v = ⁅x,v⁆ :=
  envelopingModule_ι_smul (LieModule.toEnd K B V) x v

theorem iotaEV (x : B) (t : E ⊗[K] V) : UniversalEnvelopingAlgebra.ι K x • t = ⁅x,t⁆ :=
  envelopingModule_ι_smul (LieModule.toEnd K B (E ⊗[K] V)) x t

theorem iotaTarget (x : L) (t : E ⊗[K] IndV (V := V) g) :
    UniversalEnvelopingAlgebra.ι K x • t = ⁅x,t⁆ :=
  envelopingModule_ι_smul (LieModule.toEnd K L (E ⊗[K] IndV (V := V) g)) x t

/-- Inclusion of the inducing tensor into the target tensor product. -/
def forwardSeed : E ⊗[K] V →ₗ[K] E ⊗[K] IndV (V := V) g :=
  TensorProduct.map LinearMap.id (Induction.unit (PBW.envelopingMap g))

include h in
theorem forwardSeed_lie (x : B) (t : E ⊗[K] V) :
    forwardSeed (E := E) g (UniversalEnvelopingAlgebra.ι K x • t) =
      UniversalEnvelopingAlgebra.ι K (g x) • forwardSeed g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul e v =>
    simp only [iotaEV, iotaTarget,
      LieModule.toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right,
      forwardSeed, map_add, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [h]
    congr 1
    change e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 ⁅x, v⁆ =
      e ⊗ₜ[K] (UniversalEnvelopingAlgebra.ι K (g x) •
        Induction.tensor (PBW.envelopingMap g) 1 v)
    rw [Induction.smul_tensor, mul_one, ← PBW.envelopingMap_iota]
    rw [← one_mul (PBW.envelopingMap g (UniversalEnvelopingAlgebra.ι K x)), Induction.tensor_balance]
    rw [iotaV]

/-- Canonical enveloping-linear comparison, defined on the balanced quotient. -/
def forward : IndEV (E := E) (V := V) g →ₗ[UL] E ⊗[K] IndV (V := V) g :=
  Induction.universal (PBW.envelopingMap g) (forwardSeed g)
    (Induction.equivariant_of_iota g _ (forwardSeed_lie g h))

@[simp] theorem forward_generator (e : E) (v : V) :
    forward g h (Induction.tensor (PBW.envelopingMap g) 1 (e ⊗ₜ[K] v)) =
      e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v := by
  simp [forward, forwardSeed]
@[reducible] local instance (priority := 2000) moduleHom : Module UL (E →ₗ[K] IndEV (E := E) (V := V) g) :=
  envelopingModule (LieModule.toEnd K L (E →ₗ[K] IndEV (E := E) (V := V) g))
local instance (priority := 3000) smulHom : SMul UL (E →ₗ[K] IndEV (E := E) (V := V) g) := (moduleHom (E := E) g).toSMul
local instance towerHom : IsScalarTower K UL (E →ₗ[K] IndEV (E := E) (V := V) g) :=
  envelopingModule_isScalarTower _
local instance commHom : SMulCommClass UL K (E →ₗ[K] IndEV (E := E) (V := V) g) :=
  (envelopingModule_smulCommClass _).symm

theorem iotaHom (x : L) (p : E →ₗ[K] IndEV (E := E) (V := V) g) :
    UniversalEnvelopingAlgebra.ι K x • p = ⁅x,p⁆ :=
  envelopingModule_ι_smul (LieModule.toEnd K L (E →ₗ[K] IndEV (E := E) (V := V) g)) x p

/-- The generator of the inverse, curried into the internal Hom representation. -/
def backSeed : V →ₗ[K] E →ₗ[K] IndEV (E := E) (V := V) g where
  toFun v := (Induction.unit (PBW.envelopingMap g)).comp ((TensorProduct.mk K E V).flip v)
  map_add' v w := by ext e; simp [Induction.tensor, TensorProduct.tmul_add]
  map_smul' r v := by ext e; simp

@[simp] theorem backSeed_apply (v : V) (e : E) :
    backSeed (E := E) g v e = Induction.unit (PBW.envelopingMap g) (e ⊗ₜ[K] v) := rfl

include h in
theorem backSeed_lie (x : B) (v : V) :
    backSeed (E := E) g (UniversalEnvelopingAlgebra.ι K x • v) =
      UniversalEnvelopingAlgebra.ι K (g x) • backSeed g v := by
  rw [iotaV]
  ext e
  change Induction.unit (PBW.envelopingMap g) (e ⊗ₜ[K] ⁅x,v⁆) =
    (UniversalEnvelopingAlgebra.ι K (g x) • backSeed (E := E) g v) e
  rw [iotaHom]
  change _ = UniversalEnvelopingAlgebra.ι K (g x) •
    Induction.unit (PBW.envelopingMap g) (e ⊗ₜ[K] v) -
    Induction.unit (PBW.envelopingMap g) (⁅g x,e⁆ ⊗ₜ[K] v)
  simp only [Induction.unit_apply]
  rw [Induction.smul_tensor, mul_one, ← PBW.envelopingMap_iota,
    ← one_mul (PBW.envelopingMap g (UniversalEnvelopingAlgebra.ι K x)), Induction.tensor_balance]
  rw [iotaEV]
  change _ = Induction.unit (PBW.envelopingMap g) (⁅x,e ⊗ₜ[K] v⁆) - _
  rw [TensorProduct.LieModule.lie_tmul_right, map_add, h]
  change _ = _ + Induction.unit (PBW.envelopingMap g) (e ⊗ₜ[K] ⁅x,v⁆) - _
  simp only [Induction.unit_apply]
  abel

def backCurried : IndV (V := V) g →ₗ[UL] E →ₗ[K] IndEV (E := E) (V := V) g :=
  Induction.universal (PBW.envelopingMap g) (backSeed g)
    (Induction.equivariant_of_iota g _ (backSeed_lie g h))

def backLinear : E ⊗[K] IndV (V := V) g →ₗ[K] IndEV (E := E) (V := V) g :=
  TensorProduct.lift (backCurried g h |>.restrictScalars K |>.flip)

@[simp] theorem backLinear_tmul (e : E) (n : IndV (V := V) g) :
    backLinear g h (e ⊗ₜ[K] n) = backCurried g h n e := rfl

theorem backLinear_lie (x : L) (t : E ⊗[K] IndV (V := V) g) :
    backLinear (E := E) g h (UniversalEnvelopingAlgebra.ι K x • t) =
      UniversalEnvelopingAlgebra.ι K x • backLinear g h t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul e n =>
    rw [iotaTarget]
    change backLinear g h (⁅x,e⁆ ⊗ₜ[K] n + e ⊗ₜ[K]
      (UniversalEnvelopingAlgebra.ι K x • n)) = _
    rw [map_add, backLinear_tmul, backLinear_tmul, map_smul]
    rw [iotaHom]
    change backCurried g h n ⁅x,e⁆ +
      (UniversalEnvelopingAlgebra.ι K x • backCurried g h n e - backCurried g h n ⁅x,e⁆) = _
    simp only [backLinear_tmul]
    abel

/-- The inverse comparison is enveloping-linear, not merely a vector-space inverse. -/
def back : E ⊗[K] IndV (V := V) g →ₗ[UL] IndEV (E := E) (V := V) g :=
  Induction.linearOfIota (backLinear g h) (backLinear_lie g h)

@[simp] theorem back_generator (e : E) (v : V) :
    back g h (e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v) =
      Induction.tensor (PBW.envelopingMap g) 1 (e ⊗ₜ[K] v) := by
  change backCurried g h (Induction.tensor (PBW.envelopingMap g) 1 v) e = _
  rw [backCurried, Induction.universal_tensor, one_smul]
  rfl
/-- An induced tensor is generated by the elementary inducing tensors. -/
theorem back_forward : (back (E := E) (V := V) g h).comp (forward g h) = LinearMap.id := by
  apply Induction.hom_ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp [Induction.tensor]
  | add a b ha hb =>
    change back g h (forward g h (Induction.unit (PBW.envelopingMap g) (a+b))) = Induction.unit (PBW.envelopingMap g) (a+b)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  | tmul e v => simp

/-- Equality on inducing tensors determines any enveloping-linear map out of the diagonal tensor. -/
theorem tensor_hom_ext {W : Type*} [AddCommGroup W] [Module K W] [Module UL W]
    [IsScalarTower K UL W]
    {p q : E ⊗[K] IndV (V := V) g →ₗ[UL] W}
    (hpq : ∀ e v, p (e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v) =
      q (e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v)) : p = q := by
  let S : Submodule K (IndV (V := V) g) :=
    { carrier := {n | ∀ e : E, p (e ⊗ₜ[K] n) = q (e ⊗ₜ[K] n)}
      zero_mem' := by intro e; simp
      add_mem' := by
        intro n m hn hm e
        simp only [TensorProduct.tmul_add, map_add, hn e, hm e]
      smul_mem' := by
        intro r n hn e
        simpa only [TensorProduct.smul_tmul, TensorProduct.tmul_smul] using hn (r • e) }
  have hs (x : L) (n : IndV (V := V) g) (hn : n ∈ S) :
      UniversalEnvelopingAlgebra.ι K x • n ∈ S := by
    intro e
    have he : p (UniversalEnvelopingAlgebra.ι K x • (e ⊗ₜ[K] n)) =
        q (UniversalEnvelopingAlgebra.ι K x • (e ⊗ₜ[K] n)) := by
      rw [map_smul, map_smul, hn e]
    rw [iotaTarget, TensorProduct.LieModule.lie_tmul_right, map_add, map_add,
      hn ⁅x,e⁆] at he
    exact add_left_cancel he
  have hall (n : IndV (V := V) g) : n ∈ S := by
    obtain ⟨t, rfl⟩ := (Induction.relations (V := V) (PBW.envelopingMap g)).mkQ_surjective n
    induction t using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
    | tmul a v =>
      have he := enveloping_smul_mem S hs a (Induction.tensor (PBW.envelopingMap g) 1 v) (fun e => hpq e v)
      change Induction.tensor (PBW.envelopingMap g) a v ∈ S
      simpa only [Induction.smul_tensor, mul_one] using he
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul e n => exact hall n e

theorem forward_back : (forward (E := E) (V := V) g h).comp (back g h) = LinearMap.id := by
  apply tensor_hom_ext g
  intro e v
  simp

/-- Tensor induction identity for actual balanced enveloping-algebra induction.
The tensor factor need not be finite-dimensional. -/
def equiv : IndEV (E := E) (V := V) g ≃ₗ[UL] E ⊗[K] IndV (V := V) g :=
  LinearEquiv.ofLinear (forward g h) (back g h) (forward_back g h) (back_forward g h)

@[simp] theorem equiv_generator (e : E) (v : V) :
    equiv g h (Induction.tensor (PBW.envelopingMap g) 1 (e ⊗ₜ[K] v)) =
      e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v := forward_generator g h e v
/-- The same tensor identity for the actual Lie actions: the source is the restricted
induced action and the target is the diagonal tensor action. -/
def equivLie : IndEV (E := E) (V := V) g ≃ₗ⁅K,L⁆ E ⊗[K] IndV (V := V) g where
  __ := (equiv g h).restrictScalars K
  map_lie' := by
    intro x n
    change equiv g h (UniversalEnvelopingAlgebra.ι K x • n) = ⁅x,equiv g h n⁆
    rw [map_smul, iotaTarget]

@[simp] theorem equivLie_generator (e : E) (v : V) :
    equivLie g h (Induction.tensor (PBW.envelopingMap g) 1 (e ⊗ₜ[K] v)) =
      e ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v := equiv_generator g h e v
end BGG.TensorIdentity














attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftDistribMulAction LinearMap.instSMul LinearMap.instDistribMulAction
