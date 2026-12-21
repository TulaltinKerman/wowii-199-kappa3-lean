import WowBoundary
namespace Wow199.MathlibBridge
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type}

/-- An independent five cannot fit into the union of two adjacent
open neighborhoods in the four-star-free, six-tree-free case. -/
theorem miss_edge {B : V → V → Bool} (free : SixTreeFree B)
    (sym : ∀ u v, B u v = B v u) (loop : ∀ u, B u u = false)
    (no : ∀ c l, ¬ IsStar (Bedge B) c l 4)
    {W : List V} (len : W.length = 5) (nd : W.Nodup) (ind : Independent (Bedge B) W)
    {x y : V} (xy : B x y = true) : ∃ z ∈ W, B x z = false ∧ B y z = false := by
  classical
  let P := W.filter (B x)
  let D := W.filter (fun a => !B x a)
  have per : (P++D).Perm W := List.filter_append_perm _ _
  have sub : P++D ⊆ W := fun a h => per.mem_iff.mp h
  have den : (P++D).Nodup := per.nodup_iff.mpr nd
  have size : P.length + D.length = 5 := by simpa using per.length_eq.trans len
  have deg (v : V) : (W.filter (B v)).length ≤ 3 := by
    simpa using independent_five_neighbor_bound (fun a b => B a b = true)
      (noFive_of_sixTreeFree free sym loop) (fun c l h => (no c l h).elim) W len nd ind v
  have px : P.length ≤ 3 := deg x
  have far (v : V) (h : v ∈ D) : B x v = false := by simpa using (List.mem_filter.mp h).2
  by_contra bad
  have seen (v : V) (h : v ∈ D) : B y v = true := by
    cases e : B y v
    · exact False.elim (bad ⟨v,(List.mem_filter.mp h).1,far v h,e⟩)
    · rfl
  have fd : D.filter (B y) = D := List.filter_eq_self.mpr seen
  have sy : (P++D).filter (B y) ⊆ W.filter (B y) := by
    intro v h
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨sub a,b⟩
  have py := Nat.le_trans ((List.filter_sublist.nodup den).length_le_of_subset sy) (deg y)
  rw [List.filter_append,fd,List.length_append] at py
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (show 0 < P.length by omega)
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < D.length by omega)
  have near (a : V) (h : a ∈ P) : B x a = true := (List.mem_filter.mp h).2
  have apart : x ∉ P++D := fun h => ind x (sub h) u (List.mem_filter.mp hu).1 (near u hu)
  have dl := opposite_pendant_count free sym loop x y xy P D den
    (fun a ha b hb => Bool.eq_false_iff.mpr (ind a (sub ha) b (sub hb))) apart near far
    ⟨v,hv,seen v hv⟩
  rw [fd] at dl
  omega

def EdgeMisses (G : SimpleGraph V) (W : List V) : Prop :=
  ∀ x y, G.Adj x y → ∃ z ∈ W, ¬ G.Adj x z ∧ ¬ G.Adj y z

theorem boundary_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ c l, ¬ IsStar G.Adj c l 4) ∧
      ∃ W : List V, W.length = 5 ∧ W.Nodup ∧ Independent G.Adj W ∧ EdgeMisses G W) := by
  rcases boundary G hk hTree with ok|⟨no,W,len,nd,ind⟩
  · exact .inl ok
  refine .inr ⟨no,W,len,nd,ind,?_⟩
  intro x y xy
  have ind' : Independent (Bedge (adjBool G)) W :=
    fun a ha b hb h => ind a ha b hb ((adjBool_eq_true G a b).mp h)
  obtain ⟨z,hz,p,q⟩ := miss_edge (sixTreeFree_of_largest_le_five G (by omega))
    (adjBool_symm G) (adjBool_loop G)
    (fun c l h => no c l ((isStar_bool_iff G c l 4).mp h)) len nd ind'
    ((adjBool_eq_true G x y).mpr xy)
  exact ⟨z,hz,fun e => Bool.eq_false_iff.mp p ((adjBool_eq_true G x z).mpr e),
    fun e => Bool.eq_false_iff.mp q ((adjBool_eq_true G y z).mpr e)⟩

theorem conjecture199_kappaThree_dominatingEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {x y : V} (xy : G.Adj x y) (dom : ∀ z, G.Adj x z ∨ G.Adj y z) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  rcases boundary_edges G hk hTree with ok|⟨_,W,_,_,_,miss⟩
  · exact ok
  obtain ⟨z,_,a,b⟩ := miss x y xy
  exact False.elim ((dom z).elim a b)
#print axioms boundary_edges
#print axioms conjecture199_kappaThree_dominatingEdge
end Wow199.MathlibBridge
