import BGG.CategoryO.StandardFiltrationExtensionSegments

noncomputable section
namespace BGG.StandardFiltration
variable {A M N Λ : Type*} [Ring A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {Δ : Λ → Type*} [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module A (Δ wt)]

/-- The actual standard flag on a finite direct sum, represented as a product. -/
def prod (F : StandardFiltration (A:=A) Δ M) (G : StandardFiltration (A:=A) Δ N) :
    StandardFiltration (A:=A) Δ (M × N) :=
  ofExact F G (LinearMap.inl A M N) (LinearMap.snd A M N)
    (fun _ _ h => congrArg Prod.fst h) (fun y => ⟨(0,y),rfl⟩) (by
      rintro ⟨x,y⟩
      change y = 0 ↔ ∃ z, (z,0) = (x,y)
      constructor
      · intro h
        exact ⟨x,Prod.ext rfl h.symm⟩
      · rintro ⟨z,h⟩
        exact (congrArg Prod.snd h).symm)

@[simp] theorem prod_length (F : StandardFiltration (A:=A) Δ M)
    (G : StandardFiltration (A:=A) Δ N) : (F.prod G).length = F.length + G.length := rfl
end BGG.StandardFiltration
