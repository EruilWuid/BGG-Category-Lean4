import BGG.CategoryO.BGGVermaDimension
import BGG.Verma.WeakBGGCanonicalBiproduct

noncomputable section
namespace BGG.BGGGlobalDimension
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling
open Verma Verma.BGGSyzygies Verma.WeakBGGRegularSplitting Verma.WeakBGGCanonicalBiproduct
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt HasFiniteBiproducts.of_hasFiniteProducts
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "m" => RootWords.length (rootSystem H) Δ w₀
local notation "Y" => NativeVermaExtensions.simpleObj H Δ lam
set_option maxHeartbeats 2000000

theorem term_ext_above (j k : ℕ) (hk : j < k) :
    Subsingleton (Ext (termObj H Δ lam hlam j) Y k) := by
  obtain ⟨F,e,hlabel,_⟩ := exists_orderedSum H Δ lam hlam j
  apply StandardFiltration.ext_subsingleton_of_factors H Δ _ _ F k
  intro i
  rw [hlabel i]
  apply VermaHigherExtBounds.ext_subsingleton_above_length H Δ lam hlam
  rw [Weight.weylLength_eq_rootWords_length, (e i).property]
  exact hk

private theorem top_g_iso : IsIso (toCycle H Δ lam hlam m) := by
  have hT : IsZero (termObj H Δ lam hlam (m+1)) := by
    apply IsZero.of_iso _ (splitIso H Δ lam hlam (m+1))
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext _ _
    intro i
    have hh := RootWords.length_longest (rootSystem H) Δ i.val
    have hi := i.property
    omega
  letI : Epi (toCycle H Δ lam hlam (m+1)) := (row_shortExact H Δ lam hlam (m+1)).epi_g
  have hz : IsZero (cycleObj H Δ lam hlam (m+1)) :=
    IsZero.of_epi (C := CategoryO.{u,u,u} K L H (Lie.RootTriangular.nPos H Δ))
      (toCycle H Δ lam hlam (m+1)) hT
  exact (row_shortExact H Δ lam hlam m).isIso_g_iff.mpr hz

theorem top_cycle_nonzero :
    ∃ e : Ext (cycleObj H Δ lam hlam m) Y m, e ≠ 0 := by
  letI := top_g_iso H Δ lam hlam
  let i : Layer H Δ m := ⟨w₀,rfl⟩
  let s := (asIso (toCycle H Δ lam hlam m)).symm ≪≫ splitIso H Δ lam hlam m
  let p := s.hom ≫ biproduct.π (summand H Δ lam) i
  let q := biproduct.ι (summand H Δ lam) i ≫ s.inv
  have hqp : q ≫ p = 𝟙 _ := by
    unfold q p
    let f := biproduct.ι (summand H Δ lam) i
    let g := biproduct.π (summand H Δ lam) i
    exact (Category.assoc f s.inv (s.hom ≫ g)).trans
      ((congrArg (fun z => f ≫ z) (s.inv_hom_id_assoc g)).trans (biproduct.ι_π_self _ i))
  have hex : ∃ a : Ext (summand H Δ lam i) Y m, a ≠ 0 := by
    have h := BGGVermaDimension.exists_ext_ne_zero H Δ lam hlam w₀
    rw [Weight.weylLength_eq_rootWords_length H Δ w₀] at h
    exact h
  obtain ⟨a,ha⟩ := hex
  refine ⟨(Ext.mk₀ p).comp a (zero_add m), ?_⟩
  intro he
  apply ha
  have h := congrArg (fun b => (Ext.mk₀ q).comp b (zero_add m)) he
  simpa only [Ext.mk₀_comp_mk₀_assoc,hqp,Ext.mk₀_id_comp,Ext.comp_zero] using h

include hlam in
theorem simple_self_ext_nonzero : ∃ e : Ext Y Y (2*m), e ≠ 0 := by
  have step (k : ℕ) : ∀ j, j+k=m → ∃ e : Ext (cycleObj H Δ lam hlam j) Y (m+k), e ≠ 0 := by
    induction k with
    | zero =>
      intro j hj
      have hj' : j = m := by omega
      subst j
      simpa using top_cycle_nonzero H Δ lam hlam
    | succ k ih =>
      intro j hj
      obtain ⟨a,ha⟩ := ih (j+1) (by omega)
      let S := row H Δ lam hlam j
      have hs := row_shortExact H Δ lam hlam j
      refine ⟨hs.extClass.comp a (by omega : 1+(m+k) = m+(k+1)), ?_⟩
      intro hz
      obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₁ hs Y a (by omega : 1+(m+k) = m+(k+1)) hz
      have hv := term_ext_above H Δ lam hlam j (m+k) (by omega)
      have hb0 := @Subsingleton.elim _ hv b 0
      rw [hb0] at hb
      exact ha (hb.symm.trans (Ext.comp_zero (Ext.mk₀ (row H Δ lam hlam j).f) Y (m+k) (m+k) (zero_add _)))
  have hh : ∃ e : Ext Y Y (m+m), e ≠ 0 := step m 0 (Nat.zero_add m)
  exact (congrArg (fun k : ℕ => ∃ e : Ext Y Y k, e ≠ 0) (two_mul m)).mpr hh

include hlam in
theorem dominant_projectiveDimension :
    projectiveDimension Y = (2*m : ℕ) := by
  apply le_antisymm
  · have h := RegularProjectiveDimension.simple_projectiveDimension_le H Δ lam hlam 1
    rw [Weight.weylLength_one, Nat.sub_zero, Weight.weylLength_eq_rootWords_length H Δ w₀] at h
    simpa only [Subgroup.coe_one,Center.dotAction_one] using h
  · apply le_of_not_gt
    intro h
    letI : HasProjectiveDimensionLT Y (2*m) := projectiveDimension_lt_iff.mp h
    obtain ⟨e,he⟩ := simple_self_ext_nonzero H Δ lam hlam
    exact he (e.eq_zero_of_hasProjectiveDimensionLT _ le_rfl)

end BGG.BGGGlobalDimension
