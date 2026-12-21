import ClawExtreme
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.AvoidClaw
variable {V : Type}

theorem conjecture199_kappaThree_clawFree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (claw : ∀ x l, ¬ IsStar G.Adj x l 3) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  have hc := small_delete_of_vertexConnectivity_three G hk
  obtain ⟨l,hl⟩ := exists_longest (Bedge (adjBool G)) (Finset.univ : Finset V).toList (by simp)
  have hall := allLongest (adjBool_symm G) (adjBool_loop G) (avoidTwo_of_induced_connected G hc)
    (sixTreeFree_of_largest_le_five G (by omega))
    (fun x p h => claw x p ((isStar_bool_iff G x p 3).mp h)) hl
  obtain ⟨x⟩ := (hc [] (by simp)).nonempty
  have nz : l ≠ [] := by intro e; have h := hall x.val; simp [e] at h
  have ch := mathlib_chain G hl.1.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1.1 (hall a)

/-- The remaining case contains a claw, has no four-leaf star, and
admits one independent five satisfying both universal restrictions. -/
theorem residual [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ c l, ¬ IsStar G.Adj c l 4) ∧
      (∃ c a b d, IsStar G.Adj c [a,b,d] 3) ∧
      ∃ W : List V, W.length = 5 ∧ W.Nodup ∧ Independent G.Adj W ∧
        EdgeMisses G W ∧ ClawMisses G W) := by
  classical
  rcases boundary_claws G hk hTree with ok | ⟨no,ob⟩
  · exact .inl ok
  by_cases h : ∃ c l, IsStar G.Adj c l 3
  · obtain ⟨c,l,st⟩ := h
    have n := st.1
    match l with
    | [a,b,d] => exact .inr ⟨no,⟨c,a,b,d,st⟩,ob⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at n
  · exact .inl (conjecture199_kappaThree_clawFree G hk hTree (fun c l st => h ⟨c,l,st⟩))

#print axioms conjecture199_kappaThree_clawFree
#print axioms residual
end Wow199.MathlibBridge
