import WowStar
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.Splice Wow199.ZeroBridge
variable {V : Type}

/-- The remaining obstruction in the original language. -/
theorem boundary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ c l, ¬ IsStar G.Adj c l 4) ∧
      ∃ W : List V, W.length = 5 ∧ W.Nodup ∧ Independent G.Adj W) := by
  classical
  by_cases star : ∃ c l, IsStar G.Adj c l 4
  · exact .inl (conjecture199_kappaThree_star G hk hTree star)
  by_cases obs : ∃ W : List V, W.length = 5 ∧ W.Nodup ∧ Independent G.Adj W
  · exact .inr ⟨fun c l h => star ⟨c,l,h⟩,obs⟩
  left
  have hc := small_delete_of_vertexConnectivity_three G hk
  have bound (W : List V) (nd : W.Nodup) (ind : Independent (Bedge (adjBool G)) W) :
      W.length ≤ 4 := by
    by_contra bad
    have sub := List.take_sublist 5 W
    refine obs ⟨W.take 5,by rw [List.length_take]; omega,sub.nodup nd,?_⟩
    exact fun x hx y hy e => ind x (sub.subset hx) y (sub.subset hy) ((adjBool_eq_true G x y).mpr e)
  obtain ⟨l,hl,hall⟩ := traceable_of_independence_le_four (adjBool_symm G) (adjBool_loop G)
    (avoidTwo_of_induced_connected G hc) bound (Finset.univ : Finset V).toList (by simp)
  obtain ⟨x⟩ := (hc [] (by simp)).nonempty
  have nz : l ≠ [] := by intro e; have h := hall x.val; simp [e] at h
  have ch := mathlib_chain G hl.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1 (hall a)

#print axioms boundary
end Wow199.MathlibBridge
