import WowKappaThree

open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]

example (G : SimpleGraph V) (hk : G.vertexConnectivity = 3)
    (ht : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian :=
  Wow199.MathlibBridge.conjecture199_kappaThree G hk ht

example (G : SimpleGraph V) (hk : G.vertexConnectivity = 3)
    (ht : G.largestInducedTreeSize ≤ 5) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian :=
  Wow199.MathlibBridge.conjecture199_kappaThree_five G hk ht

#print axioms Wow199.MathlibBridge.conjecture199_kappaThree
#print axioms Wow199.MathlibBridge.conjecture199_kappaThree_five
