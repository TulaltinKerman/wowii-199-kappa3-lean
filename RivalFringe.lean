import BlankClique
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def Fringe (B : V → V → Bool) (c a b d z : V) :=
  z = c ∨ Clear B c a b d z

def Low (B : V → V → Bool) (c a b d z : V) :=
  Clear B c a b d z ∧ ¬ Last B c a b z

namespace Bright
variable {R : V → Prop}
variable (m : Bright B c a b d R)
include m

theorem lowPair (e : Low B c a b d x) (f : Low B c a b d y) (l : Low B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : PairMiss B a b d x y := by
  by_contra none
  have k : Rival B a b d x y := ⟨e.1.1,f.1.1,xy,none⟩
  exact l.1.2 ⟨m.rivalBarrier m.across k l.1.1 xz yz,l.2⟩

theorem lowThree (e : Low B c a b d x) (f : Low B c a b d y) (l : Low B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  obtain ⟨p,hp,px,py,pz⟩ := m.tripleMiss m.across e.1.1 f.1.1 l.1.1 xy.2 xz.2 yz.2
    (m.lowPair e f l xy xz yz) (m.lowPair e l f xz xy (m.g.rev yz))
    (m.lowPair f l e yz (m.g.rev xy) (m.g.rev xz))
  exact (m.restrictGate hp).three ⟨e.1.1,px⟩ ⟨f.1.1,py⟩ ⟨l.1.1,pz⟩ xy xz yz e.2 f.2 l.2

theorem firstRest (e : Rest B a b d x) : a ≠ x := by
  obtain ⟨p,h,n⟩ := e.2.2
  intro eq
  exact Bool.eq_false_iff.mp n (eq ▸ (m.mask p h).1)

theorem separate (e : Fringe B c a b d x) (f : Fringe B c a b d y)
    (xy : Apart B x y) (n : ¬ Low B c a b d x) : Low B c a b d y := by
  have up {t} (k : Fringe B c a b d t) (l : ¬ Low B c a b d t) :
      t = c ∨ (Rest B a b d t ∧ Last B c a b t) := by
    rcases k with eq|r
    · exact .inl eq
    · exact .inr ⟨r.1,Classical.byContradiction (fun h => l ⟨r,h⟩)⟩
  by_contra h
  rcases up e n with ex|⟨u,ux⟩ <;> rcases up f h with ey|⟨v,vy⟩
  · exact xy.1 (ex.trans ey.symm)
  · subst x
    exact Bool.eq_false_iff.mp xy.2 (m.g.flip vy.2.2)
  · subst y
    exact Bool.eq_false_iff.mp xy.2 ux.2.2
  · exact m.g.noStar ⟨m.f.ab,⟨m.firstRest u,m.g.flip ux.1⟩,⟨m.firstRest v,m.g.flip vy.1⟩,
      ⟨m.swap.firstRest (changeRest u),m.g.flip ux.2.1⟩,⟨m.swap.firstRest (changeRest v),m.g.flip vy.2.1⟩,xy⟩
      m.f.ca m.f.cb (m.g.flip ux.2.2) (m.g.flip vy.2.2)

theorem fringeWidth (e : Fringe B c a b d x) (f : Fringe B c a b d y)
    (h : Fringe B c a b d z) (l : Fringe B c a b d w) (u : Four B x y z w) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  by_cases k : Low B c a b d x
  swap
  · exact m.lowThree (m.separate e f xy k) (m.separate e h xz k) (m.separate e l xw k) yz yw zw
  by_cases t : Low B c a b d y
  swap
  · exact m.lowThree k (m.separate f h yz t) (m.separate f l yw t) xz xw zw
  by_cases s : Low B c a b d z
  · exact m.lowThree k t s xy xz yz
  · exact m.lowThree k t (m.separate h l zw s) xy xw yw

theorem fringeReach (k : Rival B a b d x y) (e : Fringe B c a b d z) :
    RestrictedReach B (Fringe B c a b d) c z := by
  have cc : Fringe B c a b d c := .inl rfl
  have one {i} (r : Fringe B c a b d i) (ci : B c i = true) :
      RestrictedReach B (Fringe B c a b d) c i := .step (.refl _ cc) r ci
  have fan {i j} (k : Rival B a b d i j) :
      RestrictedReach B (Fringe B c a b d) c i :=
    one (.inr ⟨k.left,fun e => k.notBlank e.1⟩) (m.g.flip (m.rivalC k))
  rcases e with eq|r
  · subst z; exact .refl _ cc
  by_cases xx : x = z
  · subst z; exact fan k
  by_cases yy : y = z
  · subst z; exact fan (k.swap m.g)
  cases xz : B x z
  case true => exact .step (fan k) (.inr r) xz
  cases yz : B y z
  case true => exact .step (fan (k.swap m.g)) (.inr r) yz
  have u := m.rivalBarrier m.across k r.1 ⟨xx,xz⟩ ⟨yy,yz⟩
  have l : Last B c a b z := Classical.byContradiction (fun n => r.2 ⟨u,n⟩)
  exact one (.inr r) (m.g.flip l.2.2)

#print axioms fringeWidth
#print axioms fringeReach
end Bright
end Wow199.Isle
