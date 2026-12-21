import NearHub
import SingleLift
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def BrightMask (B : V → V → Bool) (c a b d : V) :=
  ∀ p, Gate B a b d p → B p a = true ∧ B p b = true ∧ B p c = true ∧ B p d = false

theorem turnRest (h : Rest B a b d x) : Rest B b d a x := by
  obtain ⟨u,v,p,hp,f⟩ := h
  exact ⟨fun e => u (rotateQ (rotateQ e)),fun e => v (turnG (turnG e)),p,turnG hp,f⟩

theorem turnShared (h : Shared B a b d) : Shared B b d a := by
  intro x y z u v w xy xz yz
  obtain ⟨p,e,g⟩ := h _ _ _ (turnRest (turnRest u)) (turnRest (turnRest v)) (turnRest (turnRest w))
    xy xz yz
  exact ⟨p,turnG e,g⟩

theorem turnMany (h : Many B a b d) : Many B b d a := by
  intro i j k
  obtain ⟨t,e,g⟩ := h i j k
  exact ⟨t,rotateQ e,g⟩

namespace Docks
variable (m : Docks B c a b d)
include m

theorem classify : MaskCases B c a b d := by
  obtain ⟨q,t,u,v,n⟩ := m.two
  have fr := m.g.framing m.f u v (fun e => n (m.same e))
  exact (show System _ _ _ _ _ _ _ from ⟨m.g,fr⟩).classify

theorem lastRest (h : BrightMask B c a b d) : Rest B a b d d := by
  obtain ⟨p,hp⟩ := m.hasGate
  exact ⟨fun u => u.2.2.1 rfl,fun ⟨_,u,_,g⟩ => Bool.eq_false_iff.mp u.2.2.2 g,
    p,hp,(h p hp).2.2.2⟩

theorem brightFrame [Fintype V] (h : BrightMask B c a b d) :
    Bright B c a b d (Deep B a b d) := by
  have cross : Across B a b d := by
    intro p q w t e k n
    obtain ⟨pa,_,pc,_⟩ := h p ⟨q,e⟩
    obtain ⟨wa,_,wc,_⟩ := h w ⟨t,k⟩
    rcases (m.pair e k n).law with u|⟨_,u|u⟩
    · exact u.1
    · exact (u.1 (pc.trans wc.symm)).elim
    · exact (u.2.2 a (by simp) (pa.trans wa.symm)).elim
  refine ⟨m,h,fun e => e.1,⟨m.lastRest h,?_⟩,m.commonDeep cross⟩
  intro i
  obtain ⟨q,t,u,v,n⟩ := m.two
  have hit (w) (e : Quiet B a b d w) (nw : i ≠ w) :
      ∃ z p, Entry B a b d p z ∧ i ≠ z ∧ B p d = false := by
    obtain ⟨p,k⟩ := m.outgoing e
    exact ⟨w,p,k,nw,(h p ⟨w,k⟩).2.2.2⟩
  by_cases e : i = q
  · exact hit t v (e.symm ▸ n)
  · exact hit q u e

theorem forms (pos : Positive B c a b d) (one : OneMask B a b d)
    (fail : ¬ ThreeSingle B a b d) :
    BrightMask B c a b d ∨ BrightMask B c b d a ∨ BrightMask B c d a b := by
  obtain ⟨p,q,e⟩ := m.hasGate
  have same {x} (g : Gate B a b d x) : B x a = B p a ∧ B x b = B p b ∧ B x d = B p d ∧ B x c = true := by
    obtain ⟨w,k⟩ := g
    have s := one _ _ _ _ k e
    exact ⟨s _ (by simp),s _ (by simp),s _ (by simp),pos x w k⟩
  have rank := oneChoice one fail p ⟨q,e⟩
  simp only [rankTwo,Bool.or_eq_true,Bool.and_eq_true] at rank
  rcases rank with (h|h)|h
  · have pd := m.g.misses m.f e.1 e.2.2 h.1 h.2
    left
    intro x v
    obtain ⟨i,j,k,l⟩ := same v
    exact ⟨i.trans h.1,j.trans h.2,l,k.trans pd⟩
  · have pa := m.g.misses m.spin.f (turn e).1 e.2.2 h.1 h.2
    right; left
    intro x v
    obtain ⟨i,j,k,l⟩ := same (turnG (turnG v))
    exact ⟨j.trans h.1,k.trans h.2,l,i.trans pa⟩
  · have pb := m.g.misses m.spin.spin.f (turn (turn e)).1 e.2.2 h.1 h.2
    right; right
    intro x v
    obtain ⟨i,j,k,l⟩ := same (turnG v)
    exact ⟨k.trans h.1,i.trans h.2,l,j.trans pb⟩

end Docks

theorem Docks.brightPath [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (h : BrightMask (adjBool G) c a b d)
    (good : Shared (adjBool G) a b d ∨ Many (adjBool G) a b d) : Traceable G := by
  rcases good with u|u
  · have e : Bright (adjBool G) c a b d (Rest (adjBool G) a b d) :=
      ⟨m,h,fun t => t,m.lastRest h,u⟩
    exact e.path (fun _ => Iff.rfl)
  · exact (m.brightFrame h).manyPath u

theorem Docks.singlePath [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (h : ThreeSingle (adjBool G) a b d) : Traceable G := by
  rcases h with h|h|h
  · exact m.one h
  · exact m.spin.one h
  · exact m.spin.spin.one h

theorem Docks.uniformPath [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (pos : Positive (adjBool G) c a b d) (one : OneMask (adjBool G) a b d)
    (good : Shared (adjBool G) a b d ∨ Many (adjBool G) a b d) : Traceable G := by
  by_cases s : ThreeSingle (adjBool G) a b d
  · exact m.singlePath s
  rcases m.forms pos one s with e|e|e
  · exact m.brightPath e good
  · exact m.spin.brightPath e (good.imp turnShared turnMany)
  · exact m.spin.spin.brightPath e ((good.imp turnShared turnMany).imp turnShared turnMany)

#print axioms Docks.uniformPath
end Wow199.Isle
