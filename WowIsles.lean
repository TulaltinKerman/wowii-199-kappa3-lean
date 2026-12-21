import ClawMasks

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five Wow199.Isle
variable {V : Type}
set_option maxHeartbeats 1600000

def ClawRemote (G : SimpleGraph V) (a b d : V) : Set V :=
  {z | (a ≠ z ∧ ¬ G.Adj a z) ∧ (b ≠ z ∧ ¬ G.Adj b z) ∧ (d ≠ z ∧ ¬ G.Adj d z)}

theorem disconnected_of_frame (G : SimpleGraph V) {c a b d r s}
    (fr : Frame (adjBool G) c a b d r s) :
    ¬ (G.induce (ClawRemote G a b d)).Preconnected := by
  have eq : ClawRemote G a b d = {x | Quiet (adjBool G) a b d x} := by
    ext x
    simp only [ClawRemote,Set.mem_ofPred_eq,Quiet,Apart,Bool.eq_false_iff,ne_eq,adjBool_eq_true]
  rw [eq]
  intro h
  obtain ⟨w⟩ := h ⟨r,fr.first⟩ ⟨s,fr.second⟩
  exact fr.diff (restricted_of_induced_walk G _ w)

theorem extended_misses [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (no : ∀ x l, ¬ IsStar G.Adj x l 4)
    {x a b c r s} (ext : ExtendedClaw G x a b c r s) :
    EdgeMisses G [a,b,c,r,s] ∧ ClawMisses G [a,b,c,r,s] := by
    classical
    have ind : Independent (Bedge (adjBool G)) [a,b,c,r,s] :=
      fun i hi j hj g => ext.2.2.1 i hi j hj ((adjBool_eq_true G i j).mp g)
    have sym := adjBool_symm G
    have loop := adjBool_loop G
    have free := sixTreeFree_of_largest_le_five G (by omega)
    have n := fun i l g => no i l ((isStar_bool_iff G i l 4).mp g)
    constructor
    · intro i j ij
      obtain ⟨z,hz,p,q⟩ := miss_edge free sym loop n rfl ext.2.1 ind ((adjBool_eq_true G i j).mpr ij)
      exact ⟨z,hz,fun e => Bool.eq_false_iff.mp p ((adjBool_eq_true G i z).mpr e),
        fun e => Bool.eq_false_iff.mp q ((adjBool_eq_true G j z).mpr e)⟩
    · intro y i j k st
      obtain ⟨z,hz,nz,lt⟩ := Wow199.Claw.light sym loop free n rfl ext.2.1 ind
        ((isStar_bool_iff G y [i,j,k] 3).mpr st)
      refine ⟨z,hz,fun e => Bool.eq_false_iff.mp nz ((adjBool_eq_true G y z).mpr e),?_⟩
      unfold HitsTwo
      simp only [← adjBool_eq_true]
      unfold Wow199.Claw.hits at lt
      rintro (⟨h,i⟩|⟨h,i⟩|⟨h,i⟩) <;> rw [h,i] at lt <;> simp at lt <;> omega

theorem sep_of_extended (G : SimpleGraph V) (g : Ground (adjBool G)) {x h u v r s : V}
    (ext : ExtendedClaw G x h u v r s) : Separated (adjBool G) := by
  have apart (i j : V) (hi : i ∈ [h,u,v,r,s]) (hj : j ∈ [h,u,v,r,s]) (n : i ≠ j) :
      Apart (adjBool G) i j := ⟨n,Bool.eq_false_iff.mpr
      (fun e => ext.2.2.1 i hi j hj ((adjBool_eq_true G i j).mp e))⟩
  have nd := ext.2.1
  simp at nd
  have f : Fork (adjBool G) x h u v :=
    ⟨(adjBool_eq_true G _ _).mpr (ext.1.2.2.2 _ (by simp)),
     (adjBool_eq_true G _ _).mpr (ext.1.2.2.2 _ (by simp)),
     (adjBool_eq_true G _ _).mpr (ext.1.2.2.2 _ (by simp)),
     apart _ _ (by simp) (by simp) (by tauto),apart _ _ (by simp) (by simp) (by tauto),
     apart _ _ (by simp) (by simp) (by tauto)⟩
  apply g.split (r := r) (s := s) f
  · exact ⟨apart _ _ (by simp) (by simp) (by tauto),apart _ _ (by simp) (by simp) (by tauto),
      apart _ _ (by simp) (by simp) (by tauto)⟩
  · exact ⟨apart _ _ (by simp) (by simp) (by tauto),apart _ _ (by simp) (by simp) (by tauto),
      apart _ _ (by simp) (by simp) (by tauto)⟩
  · exact apart _ _ (by simp) (by simp) (by tauto)

theorem residual_isles [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ x l, ¬ IsStar G.Adj x l 4) ∧
      ∃ c a b d r s, ExtendedClaw G c a b d r s ∧
        EdgeMisses G [a,b,d,r,s] ∧ ClawMisses G [a,b,d,r,s] ∧
        ¬ (G.induce (ClawRemote G a b d)).Preconnected ∧
        Frame (adjBool G) c a b d r s ∧
        ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v) := by
  classical
  rcases residual_five G hk hTree with ok|⟨no,x,h,u,v,r,s,ext,_,_⟩
  · exact .inl ok
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  obtain ⟨c,a,b,d,i,j,fr,reg⟩ := g.clean (Finset.univ : Finset V).toList (by simp)
    (sep_of_extended G g ext)
  have f := fr.fork
  have ur := fr.first
  have us := fr.second
  have diff := fr.diff
  have rs : Apart (adjBool G) i j :=
    ⟨fun e => by subst j; exact diff (.refl _ ur),g.apart ur us diff⟩
  have ex := triple_of_five G no f.ca f.cb f.cd
    (show Wow199.Five.Five (adjBool G) a b d i j from
      ⟨⟨f.ab,ur.1,us.1,ur.2.1,us.2.1,rs⟩,f.ad,f.bd,ur.2.2,us.2.2⟩)
  have lights := extended_misses G hk hTree no ex
  exact .inr ⟨no,c,a,b,d,i,j,ex,lights.1,lights.2,disconnected_of_frame G fr,fr,reg⟩

theorem conjecture199_kappaThree_clawRemote [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (remote : ∀ c a b d, IsStar G.Adj c [a,b,d] 3 →
      (G.induce (ClawRemote G a b d)).Preconnected) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  rcases residual_isles G hk hTree with ok|⟨_,c,a,b,d,_,_,ex,_,_,diff,_⟩
  · exact ok
  · exact (diff (remote c a b d ex.1)).elim


def Traceable [DecidableEq V] (G : SimpleGraph V) :=
  ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian

theorem tour_of_induced [DecidableEq V] (G : SimpleGraph V) (K : Set V)
    (h : Traceable (G.induce K)) : Tour (adjBool G) K := by
  obtain ⟨x,y,p,hp⟩ := h
  have chain (l : List K) (e : List.IsChain (G.induce K).Adj l) :
      Chain (Bedge (adjBool G)) (l.map Subtype.val) := by
    induction e with
    | nil => exact .nil
    | singleton => exact .one _
    | cons_cons h _ ih => exact .cons ((adjBool_eq_true G _ _).mpr h) ih
  refine ⟨_,⟨hp.isPath.support_nodup.map (f := Subtype.val) Subtype.val_injective,
    chain p.support p.isChain_adj_support⟩,?_⟩
  exact fun i hi => List.mem_map.mpr ⟨⟨i,hi⟩,hp.mem_support _,rfl⟩

theorem traceable_of_retained [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (g : Ground (adjBool G)) {a b d}
    (reg : ∀ q, Quiet (adjBool G) a b d q → Regular (adjBool G) a b d q)
    (K : Set V) (ret : Retains (adjBool G) a b d K)
    (h : Traceable (G.induce K)) : Traceable G := by
  obtain ⟨l,hl,hall⟩ := g.extend reg ret (tour_of_induced G K h) (Finset.univ : Finset V).toList (by simp)
  have nz : l ≠ [] := by intro e; have ha := hall a trivial; simp [e] at ha
  have ch := mathlib_chain G hl.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun z => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1 (hall z trivial)

theorem reach_induce (G : SimpleGraph V) (D : Set V) {u v : V}
    (w : Wow199.K14.RestrictedReach (adjBool G) D u v) (hu : u ∈ D) (hv : v ∈ D) :
    (G.induce D).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction w with
  | refl => exact ⟨.nil⟩
  | @step x y w yD xy ih =>
    have r := ih w.right_mem
    have e : (G.induce D).Adj ⟨x,w.right_mem⟩ ⟨y,yD⟩ := (adjBool_eq_true G _ _).mp xy
    exact r.trans e.reachable

theorem connected_of_retained (G : SimpleGraph V)
    (g : Ground (adjBool G)) {c a b d r s} (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ q, Quiet (adjBool G) a b d q → Regular (adjBool G) a b d q)
    (K : Set V) (ret : Retains (adjBool G) a b d K) (L : List V) (n : L.length ≤ 2) :
    (G.induce {v : V | v ∈ K ∧ v ∉ L}).Connected := by
  have m : Trim (adjBool G) c a b d r s K L := ⟨g,fr,reg,ret,n⟩
  obtain ⟨z,_,hz⟩ := m.survivor fr.first
  refine { preconnected := ?_, nonempty := ⟨⟨z,hz⟩⟩ }
  intro x y
  exact reach_induce G _ (m.linked x.property y.property) x.property y.property

/-- The remaining obstruction is already present after keeping one representative
    per remote component, independently of all choices of representatives. -/
theorem residual_compressed [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ x l, ¬ IsStar G.Adj x l 4) ∧
      ∃ c a b d r s, ExtendedClaw G c a b d r s ∧
        EdgeMisses G [a,b,d,r,s] ∧ ClawMisses G [a,b,d,r,s] ∧
        ¬ (G.induce (ClawRemote G a b d)).Preconnected ∧
        Frame (adjBool G) c a b d r s ∧
        (∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v) ∧
        MaskCases (adjBool G) c a b d ∧
        (∃ K : Set V, Selection (adjBool G) a b d K) ∧
        ∀ K : Set V, Selection (adjBool G) a b d K →
          (∀ L : List V, L.length ≤ 2 → (G.induce {v : V | v ∈ K ∧ v ∉ L}).Connected) ∧
          (∀ i ∈ K, ∀ j ∈ K, i ∈ ClawRemote G a b d → j ∈ ClawRemote G a b d → ¬ G.Adj i j) ∧
          ¬ Traceable (G.induce K)) := by
  classical
  by_cases ok : Traceable G
  · exact .inl ok
  rcases residual_isles G hk hTree with t|⟨no,c,a,b,d,r,s,ex,me,mc,ds,fr,reg⟩
  · exact .inl t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  refine .inr ⟨no,c,a,b,d,r,s,ex,me,mc,ds,fr,reg,
    (show Wow199.Isle.System _ _ _ _ _ _ _ from ⟨g,fr⟩).classify,g.select a b d,?_⟩
  intro K sel
  refine ⟨connected_of_retained G g fr reg K sel.1,?_,
    fun t => ok (traceable_of_retained G g reg K sel.1 t)⟩
  have quiet (x) (h : x ∈ ClawRemote G a b d) : Quiet (adjBool G) a b d x := by
    simpa only [ClawRemote,Set.mem_ofPred_eq,Quiet,Apart,Bool.eq_false_iff,ne_eq,adjBool_eq_true] using h
  intro i hi j hj u v ij
  have eq := sel.2 i j (.step (.refl _ (quiet i u)) (quiet j v) ((adjBool_eq_true G i j).mpr ij)) hi hj
  exact ij.ne eq

#print axioms residual_isles
#print axioms conjecture199_kappaThree_clawRemote
#print axioms residual_compressed
end Wow199.MathlibBridge
