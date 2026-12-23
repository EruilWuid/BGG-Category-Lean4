import BGG.CategoryO.StandardFiltrationExtensionSegments

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
variable {A M Λ : Type*} [Ring A] [AddCommGroup M] [Module A M]
  {Δ : Λ → Type*} [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]

/-- Delete one split factor from an actual flag. The complement is expressed
inside the ambient module, and the resulting quotient flag loses exactly one layer. -/
def removeSplitFactor (F : StandardFiltration (A:=A) Δ M) (i : Fin F.length)
    (I : Submodule A M) (hd : Disjoint I (F.step i.val))
    (hs : I ⊔ F.step i.val = F.step (i.val+1)) : StandardFiltration (A:=A) Δ (M ⧸ I) := by
  let P := F.step i.val
  let Q := F.step (i.val+1)
  have hIQ : I ≤ Q := by change I ≤ F.step (i.val+1); rw [← hs]; exact le_sup_left
  have hPQ : P ≤ Q := F.step_le_successor _
  let f := I.mkQ.comp P.subtype
  let q := Submodule.factor hIQ
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hxI : (x : M) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hx
    exact Subtype.ext ((Submodule.disjoint_def.mp hd) x hxI x.property)
  have hq : Function.Surjective q := Submodule.factor_surjective hIQ
  have hex : Function.Exact f q := by
    intro z
    obtain ⟨m,rfl⟩ := I.mkQ_surjective z
    change Q.mkQ m = 0 ↔ ∃ x : P, I.mkQ (x : M) = I.mkQ m
    constructor
    · intro hm
      have hmQ : m ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hm
      have hmIP : m ∈ I ⊔ P := hs.symm ▸ hmQ
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hmIP
      refine ⟨⟨b,hb⟩, ?_⟩
      rw [← he, map_add]
      have hz : I.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero I).mpr ha
      rw [hz, zero_add]
    · rintro ⟨x,hx⟩
      have he := congrArg q hx
      change Q.mkQ (x : M) = Q.mkQ m at he
      rw [← he]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr (hPQ x.property)
  exact ofExact (F.initialSegment i.val (by omega)) (F.suffix (i.val+1) (by omega)) f q hf hq hex

@[simp] theorem removeSplitFactor_length (F : StandardFiltration (A:=A) Δ M)
    (i : Fin F.length) (I : Submodule A M) (hd : Disjoint I (F.step i.val))
    (hs : I ⊔ F.step i.val = F.step (i.val+1)) :
    (removeSplitFactor F i I hd hs).length = F.length-1 := by
  change i.val + (F.length-(i.val+1)) = F.length-1
  omega
end BGG.StandardFiltration


