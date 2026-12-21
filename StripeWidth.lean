import StripeEnd
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def Sight (B : V → V → Bool) (c p x : V) := B c x = true ∨ B p x = true

namespace Stripe
variable (m : Stripe B c a b d p q)
include m

theorem quietOff (h : Strip B c a b d x) : Apart B x q :=
  ⟨fun n => h.1 (n.symm ▸ m.pin.1),Bool.eq_false_iff.mpr
    (fun e => h.2.1 ⟨q,m.g.offGate m.pin.1 h.1 e⟩)⟩

omit m in theorem eitherLeaf (h : Strip B c a b d x) (g : Ground B) :
    x = a ∨ x = b ∨ B x a = true ∨ B x b = true := by
  by_cases n : x = a
  · exact .inl n
  by_cases l : x = b
  · exact .inr (.inl l)
  rcases g.getHit h.1 (Ne.symm n) (Ne.symm l) h.2.2.2.1.symm with u|u|u
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr u))
  · exact (Bool.eq_false_iff.mp h.2.2.2.2 u).elim

theorem blind (h : Strip B c a b d x) (n : ¬ Sight B c p x) :
    B a x = true ∧ B c x = false ∧ B x b = false := by
  have g := m.g
  have cx := Bool.eq_false_iff.mpr (fun k => n (.inl k))
  have px := Bool.eq_false_iff.mpr (fun k => n (.inr k))
  have xb : B x b = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact twigs g.sym g.loop g.free (g.flip m.f.cd) (g.flip m.pd) (g.flip m.f.bd.2)
      m.pin.1.2.2.2 (g.flip h.2.2.2.2) (g.flip m.pc) m.f.cb (g.silent m.f m.pin.1)
      cx m.pb m.pin.2.2 px m.pin.1.2.1.2 (g.flip e) (g.flip (m.quietOff h).2)
  refine ⟨?_,cx,xb⟩
  rcases eitherLeaf h g with e|e|e|e
  · exact (Bool.eq_false_iff.mp cx (e.symm ▸ m.f.ca)).elim
  · exact (Bool.eq_false_iff.mp cx (e.symm ▸ m.f.cb)).elim
  · exact g.flip e
  · exact (Bool.eq_false_iff.mp xb e).elim

theorem force (h : Strip B c a b d x) (k : Strip B c a b d y)
    (xy : Apart B x y) (n : ¬ Sight B c p x) : Sight B c p y := by
  by_contra l
  have g := m.g
  obtain ⟨ax,cx,xb⟩ := m.blind h n
  obtain ⟨ay,cy,yb⟩ := m.blind k l
  exact Wow199.Multi.double g.sym g.loop g.free xy.1 m.f.bd.1 (g.flip m.f.ca) ax ay
    m.f.ab.2 m.f.ad.2 cx cy m.f.cb m.f.cd xy.2 xb h.2.2.2.2 yb k.2.2.2.2 m.f.bd.2

theorem incline (h : Strip B c a b d x) (k : Strip B c a b d y)
    (xy : Apart B x y) (i : Sight B c p x) (j : Sight B c p y)
    (cx : B c x = false) : B p y = true := by
  have g := m.g
  have px := i.resolve_left (Bool.eq_false_iff.mp cx)
  cases py : B p y
  · have cy := j.resolve_right (Bool.eq_false_iff.mp py)
    exact (Wow199.Multi.double g.sym g.loop g.free (m.quietOff h).1.symm k.2.2.2.1.symm
      m.pc m.pin.2.2 px m.pd py (g.silent m.f m.pin.1) cx m.f.cd cy
      (g.flip (m.quietOff h).2) (g.flip m.pin.1.2.2.2) (g.flip (m.quietOff k).2)
      h.2.2.2.2 xy.2 (g.flip k.2.2.2.2)).elim
  · rfl

theorem triple (h : Strip B c a b d x) (k : Strip B c a b d y) (u : Strip B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (i : Sight B c p x) (j : Sight B c p y) (l : Sight B c p z) : False := by
  have g := m.g
  have stop (px : B p x = true) (py : B p y = true) (pz : B p z = true) :=
    g.noStar ⟨xy,xz,m.quietOff h,yz,m.quietOff k,m.quietOff u⟩ px py pz m.pin.2.2
  cases cx : B c x
  · exact stop (i.resolve_left (Bool.eq_false_iff.mp cx)) (m.incline h k xy i j cx)
      (m.incline h u xz i l cx)
  cases cy : B c y
  · exact stop (m.incline k h (g.rev xy) j i cy) (j.resolve_left (Bool.eq_false_iff.mp cy))
      (m.incline k u yz j l cy)
  cases cz : B c z
  · exact stop (m.incline u h (g.rev xz) l i cz) (m.incline u k (g.rev yz) l j cz)
      (l.resolve_left (Bool.eq_false_iff.mp cz))
  exact g.noStar ⟨xy,xz,h.2.2.2,yz,k.2.2.2,u.2.2.2⟩ cx cy cz m.f.cd

theorem width (e : Strip B c a b d x) (f : Strip B c a b d y)
    (h : Strip B c a b d z) (l : Strip B c a b d w) (u : Four B x y z w) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  by_cases k : Sight B c p x
  swap
  · exact m.triple f h l yz yw zw (m.force e f xy k) (m.force e h xz k) (m.force e l xw k)
  by_cases t : Sight B c p y
  swap
  · exact m.triple e h l xz xw zw k (m.force f h yz t) (m.force f l yw t)
  by_cases s : Sight B c p z
  · exact m.triple e f h xy xz yz k t s
  · exact m.triple e f l xy xw yw k t (m.force h l zw s)

#print axioms width
end Stripe
end Wow199.Isle
