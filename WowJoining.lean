import MixedLift
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


/-- Necessary conditions only. No claim of joint sufficiency. -/
structure Pending (B : V → V → Bool) (c a b d : V) : Prop where
  masks : MaskCases B c a b d
  seesCenter : ∃ p, Gate B a b d p ∧ B p c = true
  rank : OneMask B a b d → ∀ p, Gate B a b d p → rankTwo B a b d p = true
  coreWide : Compatible B c a b d → ¬ CoreBound B c a b d ∧ ¬ Centered B c a b d
  smallConflict : OneMask B a b d → Positive B c a b d → ¬ Many B a b d ∧ Dispute B a b d

theorem Docks.pending [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (bad : ¬ Traceable G) : Pending (adjBool G) c a b d := by
  refine ⟨m.classify,?_,fun h => oneChoice h (fun f => bad (m.singlePath f)),?_,?_⟩
  · by_contra f
    exact bad (m.darkPath (fun p e => Bool.eq_false_iff.mpr (fun u => f ⟨p,e,u⟩)))
  · intro comp
    exact ⟨fun h => bad (m.corePath comp h),fun h => bad (m.corePath comp (m.centerBound h))⟩
  · intro one pos
    refine ⟨fun h => bad (m.uniformPath pos one (.inr h)),?_⟩
    by_contra safe
    exact bad (m.uniformPath pos one (.inl (m.sharedOfNoDispute (m.positiveAcross pos one) safe)))

end Wow199.Isle

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five Wow199.Isle
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 2300000

/-- Sufficient conditions directly on the original graph. -/
theorem conjecture199_kappaThree_joinedClaw (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c a b d r s : V}
    (f : Fork (adjBool G) c a b d)
    (u : Quiet (adjBool G) a b d r) (v : Quiet (adjBool G) a b d s)
    (diff : ¬ Section (adjBool G) a b d r s)
    (reg : ∀ x, Quiet (adjBool G) a b d x → Regular (adjBool G) a b d x)
    (kind : Covered (adjBool G) c a b d) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  rcases residual_isles G hk hTree with t|⟨no,_⟩
  · exact t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  exact covered_lift g (g.framing f u v diff) reg kind

/-- Conditional classifications are applied to *every* selection for one
    clean claw. The first disjunct is the original Hamiltonian path goal. -/
theorem residual_joining (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian) ∨
    ((∀ x l, ¬ IsStar G.Adj x l 4) ∧
      ∃ c a b d r s, ExtendedClaw G c a b d r s ∧
        EdgeMisses G [a,b,d,r,s] ∧ ClawMisses G [a,b,d,r,s] ∧
        ¬ (G.induce (ClawRemote G a b d)).Preconnected ∧
        Frame (adjBool G) c a b d r s ∧
        (∀ x, Quiet (adjBool G) a b d x → Regular (adjBool G) a b d x) ∧
        MaskCases (adjBool G) c a b d ∧ ¬ Covered (adjBool G) c a b d ∧
        (∃ K : Set V, Selection (adjBool G) a b d K) ∧
        ∀ K : Set V, Selection (adjBool G) a b d K →
          (∀ L : List V, L.length ≤ 2 → (G.induce {v : V | v ∈ K ∧ v ∉ L}).Connected) ∧
          (∀ i ∈ K, ∀ j ∈ K, i ∈ ClawRemote G a b d → j ∈ ClawRemote G a b d → ¬ G.Adj i j) ∧
          ¬ Traceable (G.induce K) ∧
          ∃ C A D E : K, C.val = c ∧ A.val = a ∧ D.val = b ∧ E.val = d ∧
            Docks (adjBool (G.induce K)) C A D E ∧ Pending (adjBool (G.induce K)) C A D E) := by
  classical
  by_cases ok : Traceable G
  · exact .inl ok
  rcases residual_compressed G hk hTree with t|⟨no,c,a,b,d,r,s,ex,me,mc,ds,fr,reg,cases',ks,all⟩
  · exact .inl t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  refine .inr ⟨no,c,a,b,d,r,s,ex,me,mc,ds,fr,reg,cases',fun h => ok (covered_lift g fr reg h),ks,?_⟩
  intro K sel
  obtain ⟨conn,iso,bad⟩ := all K sel
  obtain ⟨C,A,D,E,hc,ha,hb,hd,m⟩ := reduceDocks g fr reg (K := K) sel
  exact ⟨conn,iso,bad,C,A,D,E,hc,ha,hb,hd,m,m.pending bad⟩

#print axioms conjecture199_kappaThree_joinedClaw
#print axioms residual_joining
end Wow199.MathlibBridge
