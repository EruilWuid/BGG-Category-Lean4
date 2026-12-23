import BGG.Center.RootLetter

/-! Removing the outer letters of a product under the Cartan projection. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.RootProduct
open BGG.PBW BGG.Enveloping
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "π" => harishChandraProjection H Δ
local notation "F" => wordFiltration (cartanBasis H Δ)


theorem positive_part (x : Letter H) :
    ∃ p : Letter H, p.wt = x.wt ∧ p.val ∈ nPos H Δ ∧
      ∀ u : U, π (ι x.val * u) = π (ι p.val * u) := by
  obtain ⟨⟨⟨n,t⟩,y⟩,he⟩ := (triangularEquiv H Δ).surjective x.val
  have hc (h : H) :
      (0:H) = x.wt h • t ∧ ⁅(h:L),(y:L)⁆ = x.wt h • (y:L) := by
    let a : nNeg H Δ := ⟨⁅(h:L),(n:L)⁆,BGG.Lie.Triangular.cartan_lie_nNeg
      (generatorBasis H Δ) h.property n.property⟩
    let b : nPos H Δ := ⟨⁅(h:L),(y:L)⁆,BGG.Lie.Triangular.cartan_lie_nPos
      (generatorBasis H Δ) h.property y.property⟩
    have eq : ((a,(0:H)),b) = x.wt h • ((n,t),y) := by
      apply (triangularEquiv H Δ).injective
      rw [map_smul,he,← x.eig,← he]
      have hz : ⁅(h:L),(t:L)⁆ = 0 := by
        let := (generatorBasis H Δ).isLieAbelian_cartan
        exact congrArg Subtype.val (trivial_lie_zero H H h t)
      rw [triangularEquiv_apply,triangularEquiv_apply,lie_add,lie_add,hz]
      rfl
    exact ⟨congrArg (fun z => z.1.2) eq,
      congrArg (fun z => (z.2 : L)) eq⟩
  have ht : t = 0 := by
    by_contra ht
    apply x.ne
    ext h
    exact (smul_eq_zero.mp (hc h).1.symm).resolve_right ht
  refine ⟨⟨y,x.wt,x.ne,fun h => (hc h).2⟩,rfl,y.property,?_⟩
  intro u
  have hx : (n:L) + (y:L) = x.val := by
    subst t
    simpa only [triangularEquiv_apply,ZeroMemClass.coe_zero,add_zero] using he
  rw [← hx,map_add,add_mul,map_add,harishChandraProjection_negative_mul,zero_add]

theorem projection_positive (y : Letter H) (hy : y.val ∈ nPos H Δ) (u : U) :
    π (u * ι y.val) = 0 :=
  positiveRelationIdeal_projection_zero H Δ (positive_iota_mem_relationIdeal H Δ ⟨_,hy⟩) u

theorem projection_insert_cartan (u v : List (Letter H)) (h : H) :
    π (product u * ι (h:L) * product v) =
      π (product (u++v)) * ι h + ((v.map Letter.wt).sum h) • π (product (u++v)) := by
  have he := harishChandraProjection_mul_borel H Δ (product u * product v)
    (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h)
  rw [borelCartan_cartan] at he
  rw [mul_assoc,push_cartan,mul_add,map_add,← mul_assoc,product_append,mul_smul_comm,map_smul]
  exact congrArg (fun z => z + _) he

theorem insert_cartan_bound (u v : List (Letter H)) (h : H) {d : ℕ}
    (he : π (product (u++v)) ∈ F d) :
    π (product u * ι (h:L) * product v) ∈ F (d+1) := by
  rw [projection_insert_cartan]
  exact (F (d+1)).add_mem
    (mul_mem_wordFiltration _ he (iota_mem_wordFiltration _ h))
    ((F (d+1)).smul_mem _ (wordFiltration_mono _ (Nat.le_succ _) he))

end BGG.Center.RootProduct
