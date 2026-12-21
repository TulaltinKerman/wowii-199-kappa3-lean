import Dispute
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def PairwiseMiss (B : V → V → Bool) (a b d : V) :=
  ∀ x y, Rest B a b d x → Rest B a b d y → B x y = false → PairMiss B a b d x y

def FourSections (B : V → V → Bool) (a b d : V) :=
  ∀ i j k, ∃ t, Quiet B a b d t ∧
    ¬ Section B a b d i t ∧ ¬ Section B a b d j t ∧ ¬ Section B a b d k t

def JoinedClass (B : V → V → Bool) (c a b d : V) :=
  Dark B c a b d ∨ ThreeSingle B a b d ∨
  (Positive B c a b d ∧ OneMask B a b d ∧ (PairwiseMiss B a b d ∨ FourSections B a b d))

theorem Docks.withPairs [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (pos : Positive (adjBool G) c a b d) (one : OneMask (adjBool G) a b d)
    (good : PairwiseMiss (adjBool G) a b d ∨ Many (adjBool G) a b d) : Traceable G := by
  apply m.uniformPath pos one
  rcases good with h|h
  · left
    apply m.sharedOfNoDispute (m.positiveAcross pos one)
    rintro ⟨x,y,q,p,w,rx,ry,xy,_,_,_,_,_,_,_,fail⟩
    exact fail (h _ _ rx ry xy.2)
  · exact .inr h

variable {K : Set V} {i j k h : K}

theorem subEntry (G : SimpleGraph V) {p q : K}
    (e : Entry (adjBool (G.induce K)) i j k p q) :
    Entry (adjBool G) i.val j.val k.val p.val q.val := by
  obtain ⟨u,h,z⟩ := e
  simp only [Hits,subedge] at h z
  exact ⟨(subquiet G).mp u,h,z⟩

theorem subOneMask (G : SimpleGraph V) (o : OneMask (adjBool G) i.val j.val k.val) :
    OneMask (adjBool (G.induce K)) i j k := by
  intro p q w t e f v hv
  rw [subedge,subedge]
  apply o _ _ _ _ (subEntry G e) (subEntry G f)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl <;> simp

theorem subMany (G : SimpleGraph V) (g : Ground (adjBool G))
    (ret : Retains (adjBool G) i.val j.val k.val K)
    (h : FourSections (adjBool G) i.val j.val k.val) :
    Many (adjBool (G.induce K)) i j k := by
  intro x y z
  obtain ⟨t,u,n,m,l⟩ := h x.val y.val z.val
  obtain ⟨w,e,hw⟩ := ret.2 t u
  have b : Section (adjBool G) i.val j.val k.val w t := restricted_rev g.sym e
  have ne (v : K) (s : ¬ Section (adjBool G) i.val j.val k.val v.val t) :
      v ≠ (⟨w,hw⟩ : K) := by
    rintro rfl
    exact s b
  exact ⟨⟨w,hw⟩,(subquiet G).mpr e.right_mem,ne x n,ne y m,ne z l⟩

theorem subPairs (G : SimpleGraph V) (g : Ground (adjBool G))
    (reg : ∀ v, Quiet (adjBool G) i.val j.val k.val v → Regular (adjBool G) i.val j.val k.val v)
    (ret : Retains (adjBool G) i.val j.val k.val K)
    (h : PairwiseMiss (adjBool G) i.val j.val k.val) :
    PairwiseMiss (adjBool (G.induce K)) i j k := by
  have liftGate (p : K) (e : Gate (adjBool G) i.val j.val k.val p.val) :
      Gate (adjBool (G.induce K)) i j k p := by
    obtain ⟨q,u,hit,pq⟩ := e
    obtain ⟨t,s,kt⟩ := ret.2 q u
    have adj := (reg q u).2 p ⟨q,.refl _ u,u,hit,pq⟩ t s
    refine ⟨⟨t,kt⟩,(subquiet G).mpr s.right_mem,?_,(subedge _ _ _ _).trans adj⟩
    simpa only [Hits,subedge] using hit
  have liftRest (x : K) (e : Rest (adjBool (G.induce K)) i j k x) :
      Rest (adjBool G) i.val j.val k.val x.val := by
    obtain ⟨n,m,p,pg,px⟩ := e
    exact ⟨fun z => n ((subquiet G).mpr z),fun z => m (liftGate x z),
      p.val,subgate G pg,(subedge _ _ _ _).symm.trans px⟩
  intro x y rx ry xy
  obtain ⟨p,e,px,py⟩ := h _ _ (liftRest x rx) (liftRest y ry) ((subedge _ _ _ _).symm.trans xy)
  have pk : p ∈ K := ret.1 _ (by obtain ⟨q,f⟩ := e; exact g.bright f)
  exact ⟨⟨p,pk⟩,liftGate _ e,(subedge _ _ _ _).trans px,(subedge _ _ _ _).trans py⟩

theorem joined_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : JoinedClass (adjBool G) c a b d) : Traceable G := by
  classical
  rcases h with neg|sing|⟨pos,one,good⟩
  · exact dark_lift g fr reg neg
  · exact single_lift g fr reg sing
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  refine m.withPairs ?_ (subOneMask G one) ?_
  · intro p q e
    exact (subedge _ _ _ _).trans (pos _ _ (subEntry G e))
  · exact good.imp (subPairs G g reg k.1) (subMany G g k.1)

#print axioms joined_lift
end Wow199.Isle
