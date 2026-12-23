import BGG.CategoryO.StandardFiltrationExtensionDelete
import BGG.CategoryO.StandardFiltrationCharacter
import BGG.Verma.Hom

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- A nonzero Verma map whose weight is maximal among the flag labels embeds,
and its actual quotient has a standard flag shorter by one layer. -/
theorem maximal_verma_map_quotient (F : VermaFiltration (M:=M) H Δ) (μ : H →ₗ[K] K)
    (hmax : ∀ i : Fin F.length,
      WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ (F.label i) → μ = F.label i)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : f ≠ 0) :
    Function.Injective f ∧ ∃ G : VermaFiltration (M:= M ⧸ f.range) H Δ, G.length + 1 = F.length := by
  classical
  have hex : ∃ n : ℕ, f.range ≤ F.step n := ⟨F.length, by rw [F.exhaustive]; exact le_top⟩
  have hk := Nat.find_spec hex
  have hkle : Nat.find hex ≤ F.length := Nat.find_min' hex (by rw [F.exhaustive]; exact le_top)
  have hk0 : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz,F.zero] at hk
    exact hf (LinearMap.range_eq_bot.mp (le_bot_iff.mp hk))
  let i : Fin F.length := ⟨Nat.find hex-1,by omega⟩
  have hik : i.val+1 = Nat.find hex := by dsimp [i]; omega
  have hupper : f.range ≤ F.step (i.val+1) := hik ▸ hk
  have hlower : ¬ f.range ≤ F.step i.val := Nat.find_min hex (by dsimp [i]; omega)
  let P := F.step i.val
  let Q := F.step (i.val+1)
  let fQ : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Q :=
    f.codRestrict Q (fun v => hupper ⟨v,rfl⟩)
  let q := (P.comap Q.subtype).mkQ
  let ψ := (F.factor i).toLinearMap.comp (q.comp fQ)
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hlower
    rintro m ⟨v,rfl⟩
    have he : (F.factor i) (q (fQ v)) = 0 := LinearMap.congr_fun hz v
    have hqv : q (fQ v) = 0 := (F.factor i).injective (he.trans (map_zero (F.factor i)).symm)
    exact (Submodule.Quotient.mk_eq_zero (P.comap Q.subtype)).mp hqv
  have hμ := hmax i (Verma.highestWeight_le_of_hom_ne_zero H Δ ψ hψ)
  have hψinj : Function.Injective ψ := Verma.hom_injective H Δ ψ hψ
  have hs_aux (a b : H →ₗ[K] K)
      (e : Verma.Space H Δ a →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ b)
      (he : e ≠ 0) (hab : a = b) : Function.Surjective e := by
    subst b
    obtain ⟨c,hc,_⟩ := Verma.endomorphism_eq_scalar H Δ a e
    have hc0 : c ≠ 0 := by
      intro hz
      apply he
      rw [hc,hz,zero_smul]
    intro v
    refine ⟨c⁻¹ • v, ?_⟩
    rw [hc]
    simp [LinearMap.smul_apply, smul_smul, hc0]
  have hψsurj : Function.Surjective ψ := hs_aux μ (F.label i) ψ hψ hμ
  have hfinj : Function.Injective f := by
    intro x y he
    apply hψinj
    change (F.factor i) (q (fQ x)) = (F.factor i) (q (fQ y))
    apply congrArg (F.factor i)
    apply congrArg q
    exact Subtype.ext he
  have hd : Disjoint f.range P := by
    rw [Submodule.disjoint_def]
    rintro m ⟨v,rfl⟩ hm
    have hqv : q (fQ v) = 0 := (Submodule.Quotient.mk_eq_zero (P.comap Q.subtype)).mpr hm
    have he : ψ v = 0 := by change (F.factor i) (q (fQ v)) = 0; rw [hqv,map_zero]
    have hv : v = 0 := hψinj (he.trans (map_zero ψ).symm)
    rw [hv,map_zero]
  have hs : f.range ⊔ P = Q := by
    apply le_antisymm (sup_le hupper (F.step_le_successor _))
    intro m hm
    obtain ⟨v,hv⟩ := hψsurj ((F.factor i) (q ⟨m,hm⟩))
    have he : q (fQ v) = q ⟨m,hm⟩ := (F.factor i).injective hv
    have hz : q (⟨m,hm⟩ - fQ v) = 0 := by rw [map_sub,← he,sub_self]
    have hmP : m-f v ∈ P := (Submodule.Quotient.mk_eq_zero (P.comap Q.subtype)).mp hz
    exact Submodule.mem_sup.mpr ⟨f v,⟨v,rfl⟩,m-f v,hmP,by abel⟩
  refine ⟨hfinj, removeSplitFactor F i f.range hd hs, ?_⟩
  rw [removeSplitFactor_length]
  omega
end BGG.StandardFiltration

