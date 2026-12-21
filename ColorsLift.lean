import SplitAssembly
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


variable [Fintype V] [DecidableEq V]

theorem Docks.withNegative (m : Docks (adjBool G) c a b d) (h : ¬ Positive (adjBool G) c a b d) :
    Traceable G := by
  by_cases dark : Dark (adjBool G) c a b d
  · exact m.darkPath dark
  unfold Dark at dark
  unfold Positive at h
  push Not at dark h
  obtain ⟨p,q,i,n⟩ := h
  obtain ⟨r,⟨t,j⟩,e⟩ := dark
  have pc := Bool.eq_false_iff.mpr n
  have rc : adjBool G r c = true := by cases v : adjBool G r c <;> first | rfl | exact (e v).elim
  obtain ⟨u,z,k⟩ := m.other i.1
  obtain ⟨w,l⟩ := m.outgoing z
  rcases (m.pair i l k).two pc with t1|t1|t1
  · exact (show SplitPair (adjBool G) c a b d from
      ⟨m,⟨p,q,i,pc,t1⟩,⟨r,t,j,rc⟩⟩).path
  · exact (show SplitPair (adjBool G) c b d a from
      ⟨m.spin,⟨p,q,turn i,pc,t1⟩,⟨r,t,turn j,rc⟩⟩).path
  · exact (show SplitPair (adjBool G) c d a b from
      ⟨m.spin.spin,⟨p,q,turn (turn i),pc,t1⟩,⟨r,t,turn (turn j),rc⟩⟩).path

/-- Positive and nonconstant leaf contacts are simultaneously necessary. -/
theorem Docks.uniformOrNegative (m : Docks (adjBool G) c a b d)
    (h : OneMask (adjBool G) a b d ∨ ¬ Positive (adjBool G) c a b d) : Traceable G := by
  by_cases pos : Positive (adjBool G) c a b d
  · exact m.positiveUniform pos (h.resolve_right (not_not.mpr pos))
  · exact m.withNegative pos

theorem colors_lift (g : Ground (adjBool G)) (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : OneMask (adjBool G) a b d ∨ ¬ Positive (adjBool G) c a b d) : Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  apply m.uniformOrNegative
  rcases h with one|neg
  · exact .inl (subOneMask G one)
  right
  intro pos
  apply neg
  intro p q e
  have pk := k.1.1 _ (g.bright e)
  obtain ⟨t,w,tk⟩ := k.1.2 q e.1
  have adj := (reg q e.1).2 p ⟨q,.refl _ e.1,e⟩ t w
  have j : Entry (adjBool (G.induce K)) A D E ⟨p,pk⟩ ⟨t,tk⟩ := by
    refine ⟨(subquiet G).mpr w.right_mem,?_,(subedge _ _ _ _).trans adj⟩
    simpa only [Hits,subedge] using e.2.1
  exact (subedge G K ⟨p,pk⟩ C).symm.trans (pos _ _ j)

#print axioms Docks.withNegative
#print axioms colors_lift
end Wow199.Isle
