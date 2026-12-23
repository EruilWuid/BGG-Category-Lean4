import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Artinian.Module

noncomputable section
namespace BGG.LoewyRadicalSeries
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem radical_finite_intersection [IsArtinian R M] :
    ∃ s : Finset {p : Submodule R M // IsCoatom p},
      s.inf Subtype.val = Module.jacobson R M := by
  obtain ⟨s,hs⟩ := Finset.exists_inf_le (Subtype.val (p := fun p : Submodule R M => IsCoatom p))
  refine ⟨s, le_antisymm (le_sInf fun p hp => hs ⟨p,hp⟩) ?_⟩
  exact Finset.le_inf fun i _ => sInf_le i.property

theorem head_embedding [IsArtinian R M] :
    ∃ s : Finset {p : Submodule R M // IsCoatom p},
      ∃ f : (M ⧸ Module.jacobson R M) →ₗ[R] ((i : s) → M ⧸ i.val.val), Function.Injective f := by
  classical
  obtain ⟨s,hs⟩ := radical_finite_intersection (R := R) (M := M)
  let f : M →ₗ[R] ((i : s) → M ⧸ i.val.val) := LinearMap.pi fun i => i.val.val.mkQ
  have hk : Module.jacobson R M = f.ker := by
    rw [← hs]
    ext x
    rw [Submodule.mem_finsetInf,LinearMap.mem_ker]
    constructor
    · intro h; funext i; exact (Submodule.Quotient.mk_eq_zero _).mpr (h i.val i.property)
    · intro h i hi; exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun h ⟨i,hi⟩)
  exact ⟨s,_,LinearMap.ker_eq_bot.mp ((Module.jacobson R M).ker_liftQ_eq_bot' f hk)⟩

theorem head_semisimple [IsArtinian R M] : IsSemisimpleModule R (M ⧸ Module.jacobson R M) := by
  classical
  obtain ⟨s,f,hf⟩ := head_embedding (R := R) (M := M)
  letI (i : s) : IsSimpleModule R (M ⧸ i.val.val) := isSimpleModule_iff_isCoatom.mpr i.val.property
  exact IsSemisimpleModule.of_injective f hf

def radicalWithin (N : Submodule R M) : Submodule R M :=
  (Module.jacobson R N).map N.subtype

theorem radicalWithin_le (N : Submodule R M) : radicalWithin N ≤ N := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem comap_radicalWithin (N : Submodule R M) :
    (radicalWithin N).comap N.subtype = Module.jacobson R N :=
  Submodule.comap_map_eq_of_injective N.subtype_injective _

theorem radicalWithin_lt [IsNoetherian R M] (N : Submodule R M) (h : N ≠ ⊥) :
    radicalWithin N < N := by
  letI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr h
  refine lt_of_le_of_ne (radicalWithin_le N) ?_
  intro he
  have htop := comap_radicalWithin N
  rw [he,Submodule.comap_subtype_self] at htop
  exact (Module.jacobson_lt_top R N).ne htop.symm

def series (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : ℕ → Submodule R M
  | 0 => ⊤
  | n+1 => radicalWithin (series R M n)

theorem antitone : Antitone (series R M) :=
  antitone_nat_of_succ_le (fun n => radicalWithin_le _)

theorem layer_semisimple [IsArtinian R M] (n : ℕ) :
    IsSemisimpleModule R ((series R M n) ⧸ ((series R M (n+1)).comap (series R M n).subtype)) := by
  let N := series R M n
  have he : (series R M (n+1)).comap N.subtype = Module.jacobson R N := comap_radicalWithin N
  exact (congrArg (fun S : Submodule R N => IsSemisimpleModule R (N ⧸ S)) he).mpr head_semisimple

theorem eventually_bot (h : IsFiniteLength R M) :
    ∃ n, ∀ m ≥ n, series R M m = ⊥ := by
  obtain ⟨hN,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  letI := hN
  letI := hA
  let f : ℕ →o (Submodule R M)ᵒᵈ := ⟨series R M, antitone⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes f
  have he : series R M n = series R M (n+1) := hn (n+1) (Nat.le_succ n)
  have hz : series R M n = ⊥ := by
    by_contra hne
    exact (radicalWithin_lt (series R M n) hne).ne he.symm
  exact ⟨n,fun m hm => (hn m hm).symm.trans hz⟩

end BGG.LoewyRadicalSeries
