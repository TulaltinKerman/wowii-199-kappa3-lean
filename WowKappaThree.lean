import ConflictNarrow
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

theorem profilePath (m : Docks (adjBool G) c a b d)
    (pos : Positive (adjBool G) c a b d)
    (h : Profile (adjBool G) a b d) (k : ConflictAt (adjBool G) a b d) :
    Traceable G := by
  classical
  obtain ⟨p,q,r,t,i,j,sep,s,ra,rb,rd,_⟩ := k
  have n : q ≠ t := fun eq => sep (eq ▸ (show Section (adjBool G) a b d q q from .refl _ i.1))
  obtain ⟨one,_,_,_,u,_,_,_,_,_,cases'⟩ := h
  have board : Board (adjBool G) a b d c p q r t := by
    refine ⟨⟨m,pos,i,j,n,s,ra,rb,rd⟩,one,?_⟩
    rcases cases' with l|l
    · exact .inl l
    · have eq : t = u := l.1 _ _ j (by simp [rankTwo,rb,rd])
      exact .inr (fun _ _ e h => (l.1 _ _ e h).trans eq.symm)
  choose label rule using board.mark
  exact (show Deck (adjBool G) a b d c p q r t from ⟨board,label,rule⟩).path

theorem terminalPath (h : AllConflicts (adjBool G)) : Traceable G := by
  obtain ⟨⟨_,⟨c,a,b,d,r,s,fr,reg⟩,all⟩,obs⟩ := h
  have m := (all _ _ _ _ _ _ fr reg).1
  obtain ⟨pos,_,_,l⟩ := obs _ _ _ _ m
  rcases l with h|h|h
  · exact profilePath m pos h.1 h.2
  · exact profilePath m.spin (fun _ _ e => pos _ _ (turn (turn e))) h.1 h.2
  · exact profilePath m.spin.spin (fun _ _ e => pos _ _ (turn e)) h.1 h.2

#print axioms profilePath
#print axioms terminalPath
end Wow199.Last

namespace Wow199.MathlibBridge
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]

/-- WOWII 199, restricted only to vertex connectivity three. -/
theorem conjecture199_kappaThree (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  rcases residual_all_conflicts G hk hTree with h | ⟨_,_,_,_,_,_,_,bad,stuck⟩
  · exact h
  · exact (bad (Wow199.Last.terminalPath stuck)).elim

theorem conjecture199_kappaThree_five (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3) (hTree : G.largestInducedTreeSize ≤ 5) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian :=
  conjecture199_kappaThree G hk (by omega)

#check conjecture199_kappaThree
#print axioms conjecture199_kappaThree
#print axioms conjecture199_kappaThree_five
end Wow199.MathlibBridge
