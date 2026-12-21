import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

open SimpleGraph
namespace Islands
variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {a b c d : V}

/-- A simple path of the ambient graph, with exact vertex set and ordered ends. -/
def Route (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x ∈ S

namespace Route
theorem single (G : SimpleGraph V) (x : V) : Route G {x} x x := by
  exact ⟨.nil, by simp, by simp⟩

theorem start (h : Route G S a b) : a ∈ S := by
  obtain ⟨p,_,hp⟩ := h
  exact (hp a).mp p.start_mem_support

theorem finish (h : Route G S a b) : b ∈ S := by
  obtain ⟨p,_,hp⟩ := h
  exact (hp b).mp p.end_mem_support

theorem rev (h : Route G S a b) : Route G S b a := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p.reverse, by simpa [Walk.isPath_def] using hp.support_nodup, by simpa using hs⟩

theorem join [DecidableEq V] (h : Route G S a b) (g : Route G T c d)
    (e : G.Adj b c) (sep : ∀ x ∈ S, x ∉ T) : Route G (S ∪ T) a d := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,ht⟩ := g
  let r := p.append (.cons e q)
  have supp : r.support = p.support ++ q.support := by simp [r, Walk.support_append]
  refine ⟨r, (Walk.isPath_def _).mpr ?_, fun x => ?_⟩
  · rw [supp, List.nodup_append]
    refine ⟨hp.support_nodup, hq.support_nodup, ?_⟩
    rintro x hx _ hy rfl
    exact sep x ((hs x).mp hx) ((ht x).mp hy)
  · rw [supp, List.mem_append, hs, ht, Finset.mem_union]

theorem hamilton [Fintype V] [DecidableEq V] (h : Route G Finset.univ a b) :
    ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p, hp.isHamiltonian_of_mem fun x => (hs x).mpr (Finset.mem_univ x)⟩
end Route
end Islands

