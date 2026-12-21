import Islands.Glue
import Islands.Groups

open SimpleGraph
namespace Islands.Groups
variable {I V : Type*} [Fintype I] [Nontrivial I] [DecidableEq I] [DecidableEq V]
  {G : SimpleGraph V} {L : I → Finset V} {q : I → V}

theorem joinable (g : Groups G L q)
    (internal : ∀ i x, G.Adj (q i) x → x ∈ region L q) :
    Joinable G (region L q) (Finset.univ.biUnion L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem xi⟩
  · let i : I := Classical.arbitrary I
    have sub : L i ⊆ Finset.univ.biUnion L :=
      fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,hx⟩
    exact le_trans (by decide : 2 ≤ 3) ((g.size i).trans (Finset.card_le_card sub))
  · intro x hx y hy e
    obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp xi with rfl|xi
    · exact (hy (internal i y e)).elim
    exact Finset.mem_biUnion.mpr ⟨i,hi,xi⟩
  · intro x hx y hy ne
    obtain ⟨i,_,xi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,_,yj⟩ := Finset.mem_biUnion.mp hy
    exact g.prescribed xi yj ne

/-- A direct application to an entrance region with an arbitrary exterior satisfying
the hypotheses of the gluing theorem. The exterior need not be a clique. -/
theorem glueIslands [Fintype V] {A B : Finset V} (g : Groups G L q)
    (internal : ∀ i x, G.Adj (q i) x → x ∈ region L q) (rob : Robust G)
    (o : OutsideParts G (region L q) A B) (small : OutsideSmall G (region L q)) :
    ∃ e f, ∃ p : G.Walk e f, p.IsHamiltonian :=
  glue rob (g.joinable internal) o small
end Islands.Groups

