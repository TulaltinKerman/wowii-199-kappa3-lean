import RivalFringe
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000

variable [Fintype V] [DecidableEq V]

theorem Bright.rivalPath {R : V → Prop} (m : Bright (adjBool G) c a b d R)
    (k : Rival (adjBool G) a b d x y) : Traceable G := by
  classical
  obtain ⟨H,P,U,rob,j,rest,elite⟩ := m.layout m.across (fun i j k => m.small i j k)
  let T := U.erase c
  have sub : T ⊆ U := Finset.erase_subset _ _
  have rack : Islands.Corridor G H P T :=
    ⟨j.j,j.cap,(fun _ i _ k _ l => j.small _ (sub i) _ (sub k) _ (sub l)),
      (fun _ i _ k => j.link _ i _ (sub k)),fun _ i k => j.sep _ i (sub k)⟩
  let D := Finset.univ.filter (Brush (adjBool G) c a b d)
  have xs (i) : i ∈ D ↔ Brush (adjBool G) c a b d i := by simp [D]
  have out (i) (h : i ∈ D) : i ∉ H ∪ U := (rest i).mpr ((xs _).mp h).1.1
  obtain ⟨s,hs,sc,hit⟩ := m.fixedAnchor k
  have bound : Islands.Joinable G (H ∪ T ∪ D) (P ∪ T) := by
    refine rack.crown rob (fun i hi t => out _ t (Finset.mem_union_left _ hi))
      (fun i hi t => out _ t (Finset.mem_union_right _ (sub hi))) ?_ ?_
      (Finset.mem_erase.mpr ⟨sc,(elite _).mpr hs⟩) ?_
    · exact fun i hi l hl n => (adjBool_eq_true G _ _).mp (m.clique k ((xs _).mp hi) ((xs _).mp hl) n)
    · rintro i ni ⟨l,hl,e⟩
      obtain ⟨u,nc⟩ := m.adjacent k ((xs _).mp hl) (fun h => ni ((xs _).mpr h))
        ((adjBool_eq_true G _ _).mpr e.symm)
      exact Finset.mem_erase.mpr ⟨nc,(elite _).mpr u⟩
    · exact fun i hi => (adjBool_eq_true G _ _).mp (hit _ ((xs _).mp hi))
  let A := H ∪ T ∪ D
  have ix (i) : i ∉ A ↔ Fringe (adjBool G) c a b d i := by
    have hc := (elite _).mpr m.centerFull
    have nh : c ∉ H := fun e => j.sep _ e hc
    have nd : c ∉ D := fun e => out _ e (Finset.mem_union_right _ hc)
    unfold Fringe Clear
    by_cases n : i = c
    · subst i; simp [A,T,nh,nd]
    rw [← rest,← xs]
    simp [A,T,n,and_assoc]
  have arms : Islands.OutsideParts G A (Aᶜ) ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,by simp,?_,?_⟩
    · have eq : (↑(Aᶜ) : Set V) = {z | Fringe (adjBool G) c a b d z} := by
        ext z
        exact Finset.mem_compl.trans (ix z)
      rw [eq]
      intro u v
      exact reach_induce G _ (restricted_trans (restricted_rev m.g.sym (m.fringeReach k u.property))
        (m.fringeReach k v.property)) u.property v.property
    · intro i l
      exact (Finset.notMem_empty _ i.property).elim
  apply Islands.glue rob bound arms
  intro i l t u hi hl ht hu h
  exact m.fringeWidth ((ix _).mp hi) ((ix _).mp hl) ((ix _).mp ht) ((ix _).mp hu) (fourApart h)

theorem Docks.doubleLeafPath (m : Docks (adjBool G) c a b d)
    (h : BrightMask (adjBool G) c a b d) : Traceable G := by
  by_cases k : Dispute (adjBool G) a b d
  · obtain ⟨x,y,q,p,w,e,f,u,_,_,_,_,_,_,_,n⟩ := k
    exact (m.brightFrame h).rivalPath (x:=x) (y:=y) ⟨e,f,u,n⟩
  · exact m.brightPath h (.inl (m.sharedOfNoDispute (m.brightFrame h).across k))

theorem Docks.positiveUniform (m : Docks (adjBool G) c a b d)
    (pos : Positive (adjBool G) c a b d) (one : OneMask (adjBool G) a b d) : Traceable G := by
  by_cases s : ThreeSingle (adjBool G) a b d
  · exact m.singlePath s
  rcases m.forms pos one s with e|e|e
  · exact m.doubleLeafPath e
  · exact m.spin.doubleLeafPath e
  · exact m.spin.spin.doubleLeafPath e

theorem positive_lift (g : Ground (adjBool G)) (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (pos : Positive (adjBool G) c a b d) (one : OneMask (adjBool G) a b d) :
    Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  refine m.positiveUniform ?_ (subOneMask G one)
  intro p q e
  exact (subedge _ _ _ _).trans (pos _ _ (subEntry G e))

#print axioms Bright.rivalPath
#print axioms Docks.doubleLeafPath
#print axioms positive_lift
end Wow199.Isle
