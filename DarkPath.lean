import DockFinish
import DockShift

namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def Dark (B : V → V → Bool) (c a b d : V) :=
  ∀ p, Gate B a b d p → B p c = false

namespace Negative
variable (m : Negative B c a b d)
include m

theorem centerReach (h : Rest B a b d v) : RestrictedReach B (Rest B a b d) c v := by
  rcases m.joinedStar h with e|e
  · exact .step (.refl _ m.spine.1) h (m.g.flip e)
  · exact .step (.step (.refl _ m.spine.1) m.spine.2 m.f.cd) h (m.g.flip e)

theorem linked : LinkedRest B a b d :=
  fun hx hy => restricted_trans (restricted_rev m.g.sym (m.centerReach hx)) (m.centerReach hy)
end Negative

theorem Negative.path [Fintype V] [DecidableEq V] (m : Negative (adjBool G) c a b d) :
    Traceable G :=
  m.finish (fun e k h => m.cross e k h) (fun i j k => m.small i j k)
    (fun i j k l => m.width i j k l) m.linked

theorem turnG (h : Gate B a b d x) : Gate B b d a x := by
  obtain ⟨q,u⟩ := h
  exact ⟨q,turn u⟩

namespace Docks
variable (m : Docks B c a b d)
include m

theorem spin : Docks B c b d a := by
  obtain ⟨q,t,u,v,n⟩ := m.two
  exact ⟨m.g,m.g.spin m.f,⟨q,t,rotateQ u,rotateQ v,n⟩,
    fun _ _ h k => m.isolated _ _ (rotateQ (rotateQ h)) (rotateQ (rotateQ k))⟩

theorem darkSame (h : Dark B c a b d) {p q w t}
    (e : Entry B a b d p q) (k : Entry B a b d w t) (n : q ≠ t) : EqualLeaves B a b d p w := by
  have u := h p ⟨q,e⟩
  exact Classical.byContradiction (fun l => Bool.eq_false_iff.mp u ((m.pair e k n).different l).1)

theorem allMasks (h : Dark B c a b d) (k : Gate B a b d p) (l : Gate B a b d w) :
    EqualLeaves B a b d p w := by
  obtain ⟨q,e⟩ := k
  obtain ⟨t,u⟩ := l
  by_cases n : q = t
  · subst t
    obtain ⟨i,z,diff⟩ := m.other e.1
    obtain ⟨v,vz⟩ := m.outgoing z
    exact transLeaves (m.darkSame h e vz diff) (m.darkSame h vz u diff.symm)
  · exact m.darkSame h e u n

theorem asNegative (h : Dark B c a b d) (k : Gate B a b d p)
    (pa : B p a = true) (pb : B p b = true) : Negative B c a b d := by
  refine ⟨m,?_⟩
  intro w l
  have eq := m.allMasks h l k
  have wa := (eq a (by simp)).trans pa
  have wb := (eq b (by simp)).trans pb
  have wc := h w l
  obtain ⟨q,u,_,wq⟩ := l
  exact ⟨wa,wb,wc,m.g.misses m.f u wq wa wb⟩

theorem darkForms (h : Dark B c a b d) :
    Negative B c a b d ∨ Negative B c b d a ∨ Negative B c d a b := by
  obtain ⟨p,q,k⟩ := m.hasGate
  have pg : Gate B a b d p := ⟨q,k⟩
  obtain ⟨t,z,n⟩ := m.other k.1
  obtain ⟨w,u⟩ := m.outgoing z
  rcases (m.pair k u n).two (h p pg) with v|v|v
  · exact .inl (m.asNegative h pg v.1 v.2)
  · exact .inr (.inl (m.spin.asNegative (fun x hx => h x (turnG (turnG hx))) (turnG pg) v.1 v.2))
  · exact .inr (.inr (m.spin.spin.asNegative (fun x hx => h x (turnG hx)) (turnG (turnG pg)) v.1 v.2))

end Docks

theorem Docks.darkPath [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (h : Dark (adjBool G) c a b d) : Traceable G := by
  rcases m.darkForms h with v|v|v <;> exact v.path

theorem dark_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : Dark (adjBool G) c a b d) : Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  apply m.darkPath
  intro x hx
  exact (subedge G K x C).trans (h x.val (subgate G hx))

#print axioms Docks.darkPath
#print axioms dark_lift
end Wow199.Isle
