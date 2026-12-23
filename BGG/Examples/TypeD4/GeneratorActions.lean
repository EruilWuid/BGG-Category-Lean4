import BGG.Verma.RootEmbeddingDensity
import BGG.Center.DotInvariant

/-! The simple-root data and enveloping action for the (D_4) example. -/

noncomputable section

namespace BGG.Examples.TypeD4

open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

/-- A labeling of the actual simple roots of type (D_4), with the central node numbered zero. -/
structure Diagram where
  index : Fin 4 ≃ Δ.support
  cartan : ∀ i j : Fin 4, Δ.cartanMatrix (index i) (index j) =
    if i=j then (2:ℤ) else if i=0 ∨ j=0 then -1 else 0

namespace Diagram

variable {H Δ} (d : Diagram H Δ)

local notation "G" => generatorBasis H Δ

/-- The Cartan matrix in the chosen four labels. -/
def entry (i j : Fin 4) : ℤ :=
  if i=j then 2 else if i=0 ∨ j=0 then -1 else 0

def simpleRoot (i : Fin 4) : H →ₗ[K] K := (rootSystem H).root (d.index i).val

def coroot (i : Fin 4) : H := (G).h' (d.index i)

def raise (i : Fin 4) : U := ι ((G).e (d.index i))

def lowerRoot (i : Fin 4) : nNeg H Δ :=
  ⟨(G).f (d.index i),LieSubalgebra.subset_lieSpan ⟨d.index i,rfl⟩⟩

def lower (i : Fin 4) : U := ι (d.lowerRoot i : L)

theorem simpleRoot_coroot (i j : Fin 4) :
    d.simpleRoot i (d.coroot j) = (entry i j : K) := by
  rw [simpleRoot,← generatorBasis_baseSupp,coroot,(G).baseSupp_apply_h',
    generatorBasis_matrix,d.cartan]
  rfl

/-- The actual Example 4.14 Verma weight is zero on the central coroot and minus
one on each outer coroot, so its rho shift is the central fundamental weight. -/
def highestWeight : H →ₗ[K] K :=
  (Center.cartanBasis H Δ).constr K (fun j => if j=d.index 0 then 0 else -1)

theorem highestWeight_coroot (i : Fin 4) :
    d.highestWeight (d.coroot i) = if i=0 then 0 else -1 := by
  rw [highestWeight,coroot,← Center.cartanBasis_apply,Module.Basis.constr_basis]
  simp only [d.index.apply_eq_iff_eq]

theorem highestWeight_add_rho_coroot (i : Fin 4) :
    (d.highestWeight+Center.rho H Δ) (d.coroot i) = if i=0 then 1 else 0 := by
  rw [LinearMap.add_apply,highestWeight_coroot,coroot,Center.rho_coroot]
  split <;> ring

/-- Each negative simple generator has its actual negative-root weight. -/
theorem lie_cartan_lowerRoot (h : H) (i : Fin 4) :
    ⁅(h:L),(d.lowerRoot i : L)⁆ = -d.simpleRoot i h • (d.lowerRoot i : L) := by
  let f : H →ₗ[K] L :=
    { toFun := fun r => ⁅(r:L),(d.lowerRoot i : L)⁆
      map_add' := by intro _ _; exact add_lie _ _ _
      map_smul' := by intro _ _; exact smul_lie _ _ _ }
  let g : H →ₗ[K] L := (-d.simpleRoot i).smulRight (d.lowerRoot i : L)
  have he : f=g := by
    apply (Center.cartanBasis H Δ).ext
    intro j
    obtain ⟨k,rfl⟩ := d.index.surjective j
    change ⁅((Center.cartanBasis H Δ) (d.index k):L), (d.lowerRoot i : L)⁆ =
      (-d.simpleRoot i (Center.cartanBasis H Δ (d.index k))) • (d.lowerRoot i : L)
    rw [Center.cartanBasis_apply]
    change ⁅(d.coroot k:L),(d.lowerRoot i:L)⁆ = -d.simpleRoot i (d.coroot k) • (d.lowerRoot i : L)
    rw [d.simpleRoot_coroot]
    have h := (G).lie_h_f (d.index i) (d.index k)
    rw [generatorBasis_matrix,d.cartan] at h
    change ⁅(G).h (d.index k),(G).f (d.index i)⁆ = -(entry i k : K) • (G).f (d.index i)
    rw [← Int.cast_neg,Int.cast_smul_eq_zsmul]
    exact h
  exact LinearMap.congr_fun he h

theorem lie_iota_cartan_lower (h : H) (i : Fin 4) :
    ⁅ι (h:L),d.lower i⁆ = -d.simpleRoot i h • d.lower i := by
  rw [lower,← LieHom.map_lie,d.lie_cartan_lowerRoot,map_smul]

theorem lie_raise_lower_same (i : Fin 4) :
    ⁅d.raise i,d.lower i⁆ = ι (d.coroot i : L) := by
  change ⁅ι ((G).e (d.index i)),ι ((G).f (d.index i))⁆ = ι ((G).h (d.index i))
  rw [← LieHom.map_lie,((G).sl2 (d.index i)).lie_e_f]

theorem lie_raise_lower_other {i j : Fin 4} (hij : i≠j) :
    ⁅d.raise i,d.lower j⁆ = 0 := by
  change ⁅ι ((G).e (d.index i)),ι ((G).f (d.index j))⁆ = 0
  rw [← LieHom.map_lie,(G).lie_e_f_ne _ _ (fun h => hij (d.index.injective h)),map_zero]

/-- Raising and lowering at distinct nodes commute on every actual representation. -/
theorem raise_lower_smul_other {V : Type u} [AddCommGroup V] [Module U V]
    {i j : Fin 4} (hij : i≠j) (x : V) :
    d.raise i • (d.lower j • x) = d.lower j • (d.raise i • x) := by
  have h := d.lie_raise_lower_other hij
  rw [Ring.lie_def,sub_eq_zero] at h
  rw [← mul_smul,h,mul_smul]

theorem raise_lower_smul_same {V : Type u} [AddCommGroup V] [Module U V] (i : Fin 4) (x : V) :
    d.raise i • (d.lower i • x) = d.lower i • (d.raise i • x) + ι (d.coroot i : L) • x := by
  have h := d.lie_raise_lower_same i
  rw [Ring.lie_def,sub_eq_iff_eq_add] at h
  rw [← mul_smul,h,add_smul,mul_smul,add_comm]

theorem lowerRoot_ne_zero (i : Fin 4) : (d.lowerRoot i : L) ≠ 0 :=
  ((G).sl2 (d.index i)).f_ne_zero

/-- At distinct outer nodes the negative root generators commute. -/
theorem lower_commute_outer {i j : Fin 4} (hi : i≠0) (hj : j≠0) (hij : i≠j) :
    Commute (d.lower i) (d.lower j) := by
  let t := (G).sl2 (d.index i)
  have h : t.HasPrimitiveVectorWith (d.lowerRoot j : L) (0:K) := by
    refine ⟨d.lowerRoot_ne_zero j,?_,?_⟩
    · change ⁅(d.coroot i:L),(d.lowerRoot j:L)⁆ = _
      rw [d.lie_cartan_lowerRoot,d.simpleRoot_coroot]
      simp [entry,Ne.symm hij,hi,hj]
    · exact (G).lie_e_f_ne _ _ (fun h => hij (d.index.injective h))
  have hz : ⁅(d.lowerRoot i:L),(d.lowerRoot j:L)⁆ = 0 := by
    change ⁅(G).f (d.index i),(d.lowerRoot j:L)⁆ = 0
    simpa only [Nat.zero_add,pow_one,LieModule.toEnd_apply_apply] using
      h.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
  have he := congrArg (ι) hz
  rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero] at he
  exact he

/-- The indicated bracket belongs to the actual negative nilradical. -/
def centralBracket (i : Fin 4) : nNeg H Δ := ⁅d.lowerRoot 0,d.lowerRoot i⁆

theorem centralBracket_ne_zero {i : Fin 4} (hi : i≠0) : (d.centralBracket i : L) ≠ 0 := by
  intro hz
  have he := leibniz_lie ((G).e (d.index i)) (d.lowerRoot 0 : L) (d.lowerRoot i : L)
  change ⁅(G).e (d.index i),(d.centralBracket i : L)⁆ =
    ⁅⁅(G).e (d.index i),(G).f (d.index 0)⁆,(d.lowerRoot i : L)⁆ +
      ⁅(d.lowerRoot 0 : L),⁅(G).e (d.index i),(G).f (d.index i)⁆⁆ at he
  rw [hz,lie_zero,(G).lie_e_f_ne _ _ (fun h => hi (d.index.injective h)),zero_lie,zero_add,
    ((G).sl2 (d.index i)).lie_e_f] at he
  have h := d.lie_cartan_lowerRoot (d.coroot i) 0
  rw [d.simpleRoot_coroot] at h
  simp [entry,Ne.symm hi] at h
  change 0 = ⁅(d.lowerRoot 0:L),(d.coroot i:L)⁆ at he
  exact d.lowerRoot_ne_zero 0 (h.symm.trans (by rw [← lie_skew,← he,neg_zero]))

theorem lie_cartan_centralBracket (h : H) (i : Fin 4) :
    ⁅(h:L),(d.centralBracket i : L)⁆ =
      (-(d.simpleRoot 0+d.simpleRoot i) h) • (d.centralBracket i : L) := by
  change ⁅(h:L),⁅(d.lowerRoot 0:L),(d.lowerRoot i:L)⁆⁆ = _
  rw [leibniz_lie,d.lie_cartan_lowerRoot,d.lie_cartan_lowerRoot,smul_lie,lie_smul,
    ← add_smul,LinearMap.add_apply,neg_add]
  rfl

end Diagram

end BGG.Examples.TypeD4