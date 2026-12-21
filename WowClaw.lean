import ClawFive
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Claw
variable {V : Type}

def HitsTwo (G : SimpleGraph V) (a b d z : V) : Prop :=
  (G.Adj a z ∧ G.Adj b z) ∨ (G.Adj a z ∧ G.Adj d z) ∨ (G.Adj b z ∧ G.Adj d z)

def ClawMisses (G : SimpleGraph V) (W : List V) : Prop :=
  ∀ c a b d, IsStar G.Adj c [a,b,d] 3 →
    ∃ z ∈ W, ¬ G.Adj c z ∧ ¬ HitsTwo G a b d z

theorem boundary_claws [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ c l, ¬ IsStar G.Adj c l 4) ∧
      ∃ W : List V, W.length = 5 ∧ W.Nodup ∧ Independent G.Adj W ∧
        EdgeMisses G W ∧ ClawMisses G W) := by
  rcases boundary_edges G hk hTree with ok|⟨no,W,len,nd,ind,edges⟩
  · exact .inl ok
  refine .inr ⟨no,W,len,nd,ind,edges,?_⟩
  intro c a b d st
  have ind' : Independent (Bedge (adjBool G)) W :=
    fun i hi j hj h => ind i hi j hj ((adjBool_eq_true G i j).mp h)
  obtain ⟨z,hz,nz,lt⟩ := light (adjBool_symm G) (adjBool_loop G)
    (sixTreeFree_of_largest_le_five G (by omega))
    (fun c l h => no c l ((isStar_bool_iff G c l 4).mp h)) len nd ind'
    ((isStar_bool_iff G c [a,b,d] 3).mpr st)
  refine ⟨z,hz,fun e => Bool.eq_false_iff.mp nz ((adjBool_eq_true G c z).mpr e),?_⟩
  unfold HitsTwo
  simp only [← adjBool_eq_true]
  unfold hits at lt
  rintro (⟨h,i⟩|⟨h,i⟩|⟨h,i⟩) <;> rw [h,i] at lt <;> simp at lt <;> omega

theorem conjecture199_kappaThree_claw [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c a b d : V} (star : IsStar G.Adj c [a,b,d] 3)
    (dense : ∀ z, G.Adj c z ∨ HitsTwo G a b d z) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  rcases boundary_claws G hk hTree with ok|⟨_,W,_,_,_,_,claw⟩
  · exact ok
  obtain ⟨z,_,x,y⟩ := claw c a b d star
  exact False.elim ((dense z).elim x y)

#print axioms boundary_claws
#print axioms conjecture199_kappaThree_claw
end Wow199.MathlibBridge
