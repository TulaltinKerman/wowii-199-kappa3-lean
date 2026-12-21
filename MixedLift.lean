import CoreJoin
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000

variable {K : Set V} {i j k l : K}

theorem subCompatible (G : SimpleGraph V)
    (h : Compatible (adjBool G) l.val i.val j.val k.val) :
    Compatible (adjBool (G.induce K)) l i j k := by
  obtain ⟨pos,u,leaf,off⟩ := h
  refine ⟨fun _ _ e => (subedge _ _ _ _).trans (pos _ _ (subEntry G e)),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at leaf
  rcases leaf with eq|eq|eq
  · subst u
    exact ⟨i,by simp,fun _ e => (subedge _ _ _ _).trans (off _ (subgate G e))⟩
  · subst u
    exact ⟨j,by simp,fun _ e => (subedge _ _ _ _).trans (off _ (subgate G e))⟩
  · subst u
    exact ⟨k,by simp,fun _ e => (subedge _ _ _ _).trans (off _ (subgate G e))⟩

theorem core_sub (G : SimpleGraph V)
    (reg : ∀ v, Quiet (adjBool G) i.val j.val k.val v → Regular (adjBool G) i.val j.val k.val v)
    (ret : Retains (adjBool G) i.val j.val k.val K) (x : K)
    (e : Core (adjBool (G.induce K)) l i j k x) :
    Core (adjBool G) l.val i.val j.val k.val x.val := by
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
  rcases e with h|h
  · left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp
  · exact .inr (liftRest x h)

theorem subCoreBound (G : SimpleGraph V)
    (reg : ∀ v, Quiet (adjBool G) i.val j.val k.val v → Regular (adjBool G) i.val j.val k.val v)
    (ret : Retains (adjBool G) i.val j.val k.val K)
    (h : CoreBound (adjBool G) l.val i.val j.val k.val) :
    CoreBound (adjBool (G.induce K)) l i j k := by
  intro x y z w u v s t f
  apply h _ _ _ _ (core_sub G reg ret x u) (core_sub G reg ret y v) (core_sub G reg ret z s)
    (core_sub G reg ret w t)
  simpa only [Four,Apart,ne_eq,subedge,Subtype.val_inj] using f

theorem mixed_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : Compatible (adjBool G) c a b d)
    (good : CoreBound (adjBool G) c a b d ∨ Centered (adjBool G) c a b d) : Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  apply m.corePath (subCompatible G h)
  rcases good with width|seen
  · exact subCoreBound G reg k.1 width
  apply m.centerBound
  intro x hx
  have rest := core_sub (l:=C) G reg k.1 x (Or.inr hx)
  rcases rest with z|z
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Subtype.val_inj] at z
    rcases z with p|p|p|p
    · exact .inl p
    · exact .inr (p.symm ▸ m.f.ca)
    · exact .inr (p.symm ▸ m.f.cb)
    · exact .inr (p.symm ▸ m.f.cd)
  · exact (seen _ z).imp Subtype.ext (fun h => (subedge _ _ _ _).trans h)

def Covered (B : V → V → Bool) (c a b d : V) :=
  JoinedClass B c a b d ∨ Compatible B c a b d ∧ (CoreBound B c a b d ∨ Centered B c a b d)

theorem covered_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : Covered (adjBool G) c a b d) : Traceable G :=
  h.elim (joined_lift g fr reg) (fun i => mixed_lift g fr reg i.1 i.2)

#print axioms covered_lift
end Wow199.Isle
