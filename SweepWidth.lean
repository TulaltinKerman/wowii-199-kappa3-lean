import SweepContact
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


namespace Sweep
variable (m : Sweep B c a b d p q t)
include m

theorem notBoth (h : Rest B a b d x) (px : B p x = true) (xb : B x b = true) (xd : B x d = true) :
    False := by
  obtain ⟨v,⟨s,e⟩,vx⟩ := h.2.2
  by_cases n : q = s
  · subst s
    have vb := Bool.eq_false_iff.mpr (fun k => m.diff (m.loc _ _ e (.inl k)))
    have vd := Bool.eq_false_iff.mpr (fun k => m.diff (m.loc _ _ e (.inr k)))
    have l : Sweep B c a b d v q t := ⟨m.toDocks,m.pos,m.common,e,
      ⟨m.common _ ⟨q,e⟩,vb,vd⟩,m.diff,m.loc,m.left,m.right⟩
    obtain ⟨r,j,k⟩ := m.left
    exact Bool.eq_false_iff.mp vx ((l.align h xd j (m.hits j k) m.diff).trans
      ((m.align h xd j (m.hits j k) m.diff).symm.trans px))
  cases vd : B v d
  · exact Bool.eq_false_iff.mp vx ((m.align h xd e vd n).symm.trans px)
  · exact Bool.eq_false_iff.mp vx ((m.swap.align (shiftRest h) xb (exchange e)
      (m.swap.hits (exchange e) vd) n).symm.trans px)

theorem toFar (h : PartV B a b d x) (px : B p x = true) (cx : B c x = false)
    (xb : B x b = true) (k : PartV B a b d y) (py : B p y = false) (xy : Apart B x y)
    (e : Entry B a b d s t) (sd : B s d = true) : B s y = true := by
  have g := m.g
  by_cases n : y = d
  · exact n.symm ▸ sd
  cases yd : B y d
  · have xd := Bool.eq_false_iff.mpr (m.notBoth h.1 px xb)
    exact (Wow199.Multi.double g.sym g.loop g.free (m.far h.1 m.pin.1).1.symm (Ne.symm n)
      (m.pos _ _ m.pin) m.pin.2.2 px m.solo.2.2 py (g.silent m.f m.pin.1) cx m.f.cd
      (m.low k py) (g.flip (g.external m.pin.1 h.1)) (g.flip m.pin.1.2.2.2)
      (g.flip (g.external m.pin.1 k.1)) xd xy.2 (g.flip yd)).elim
  · exact m.swap.lowHit (shiftRest k.1) yd py (exchange e) sd

theorem avoid3 (h : PartV B a b d x) (k : PartV B a b d y) (l : PartV B a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (px : B p x = true) (cx : B c x = false) (py : B p y = false) (pz : B p z = false)
    (xb : B x b = true) : False := by
  obtain ⟨s,e,sd⟩ := m.right
  have sx := (m.swap.align (shiftRest h.1) xb (exchange e) (m.swap.hits (exchange e) sd)
    m.diff).symm.trans px
  exact m.g.noStar ⟨xy,xz,m.far h.1 e.1,yz,m.far k.1 e.1,m.far l.1 e.1⟩ sx
    (m.toFar h px cx xb k py xy e sd) (m.toFar h px cx xb l pz xz e sd) e.2.2

theorem missCenter (h : PartV B a b d x) (k : PartV B a b d y)
    (l : PartV B a b d z) (f : PartV B a b d w) (u : Four B x y z w)
    (cx : B c x = false) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  have px : B p x = true := by
    cases n : B p x
    · exact (Bool.eq_false_iff.mp cx (m.low h n)).elim
    · rfl
  have fail {i j} (v : PartV B a b d i) (r : PartV B a b d j)
      (xi : Apart B x i) (xj : Apart B x j) (ij : Apart B i j) (e : B p i = B p j) : False := by
    cases pi : B p i
    · have pj := e.symm.trans pi
      rcases m.dom h with n|n|n|n
      · exact Bool.eq_false_iff.mp cx (n.symm ▸ m.f.cb)
      · exact Bool.eq_false_iff.mp cx (n.symm ▸ m.f.cd)
      · exact m.avoid3 h v r xi xj ij px cx pi pj n
      · exact m.swap.avoid3 (shiftPart h) (shiftPart v) (shiftPart r) xi xj ij px cx pi pj n
    · exact m.g.noStar ⟨xi,xj,m.far h.1 m.pin.1,ij,m.far v.1 m.pin.1,m.far r.1 m.pin.1⟩
        px pi (e.symm.trans pi) m.pin.2.2
  have pairs : B p y = B p z ∨ B p y = B p w ∨ B p z = B p w := by
    cases B p y <;> cases B p z <;> cases B p w <;> decide
  rcases pairs with e|e|e
  · exact fail k l xy xz yz e
  · exact fail k f xy xw yw e
  · exact fail l f xz xw zw e

theorem width (h : PartV B a b d x) (k : PartV B a b d y)
    (l : PartV B a b d z) (f : PartV B a b d w) (u : Four B x y z w) : False := by
  have g := m.g
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  cases cx : B c x
  · exact m.missCenter h k l f ⟨xy,xz,xw,yz,yw,zw⟩ cx
  cases cy : B c y
  · exact m.missCenter k h l f ⟨g.rev xy,yz,yw,xz,xw,zw⟩ cy
  cases cz : B c z
  · exact m.missCenter l h k f ⟨g.rev xz,g.rev yz,zw,xy,xw,yw⟩ cz
  cases cw : B c w
  · exact m.missCenter f h k l ⟨g.rev xw,g.rev yw,g.rev zw,xy,xz,yz⟩ cw
  · exact g.noStar ⟨xy,xz,xw,yz,yw,zw⟩ cx cy cz cw

#print axioms width
end Sweep
end Wow199.Isle
