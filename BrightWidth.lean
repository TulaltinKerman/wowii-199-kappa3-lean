import BrightDocks
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


variable {R : V → Prop}
def Larger (R : V → Prop) (a x : V) := x = a ∨ R x
def Upper (B : V → V → Bool) (c a b : V) (R : V → Prop) (x : V) := R x ∧ Last B c a b x

namespace Bright
variable (m : Bright B c a b d R)
include m

theorem sideAll (e : Slim B c a b R x) (h : Slim B c a b R y) (xy : Apart B x y)
    (xa : B x a = true) : False := by
  have g := m.g
  have f := m.f
  obtain ⟨xb,xd⟩ := m.slimA e xa
  cases ya : B y a
  case true => exact m.sameSide e h xy xa ya
  cases yb : B y b
  case true => exact Bool.eq_false_iff.mp xy.2 (m.sides e.1 h.1 xa xb ya yb)
  obtain ⟨yd,yc⟩ := m.bare h.1 ya yb h.2.1
  have xc := m.forceC h.1 e.1 yd yc (g.flip xy.2) xd
  exact twigs g.sym g.loop g.free (g.flip f.cb) (g.flip f.ab.2) f.bd.2 (g.flip xb)
    (g.flip yb) f.ca f.cd (g.flip xc) (g.flip yc) f.ad.2 (g.flip xa) (g.flip ya)
    (g.flip xd) (g.flip yd) xy.2

theorem slimClique (e : Slim B c a b R x) (h : Slim B c a b R y) (xy : Apart B x y) :
    False := by
  have g := m.g
  have f := m.f
  cases xa : B x a
  case true => exact m.sideAll e h xy xa
  cases xb : B x b
  case true => exact m.swap.sideAll (changeSlim e) (changeSlim h) xy xb
  cases ya : B y a
  case true => exact m.sideAll h e (g.rev xy) ya
  cases yb : B y b
  case true => exact m.swap.sideAll (changeSlim h) (changeSlim e) (g.rev xy) yb
  obtain ⟨xd,xc⟩ := m.bare e.1 xa xb e.2.1
  obtain ⟨yd,yc⟩ := m.bare h.1 ya yb h.2.1
  exact Wow199.Multi.double g.sym g.loop g.free f.ab.1 xy.1 f.cd f.ca f.cb (g.flip xc)
    (g.flip yc) (g.flip f.ad.2) (g.flip f.bd.2) (g.flip xd) (g.flip yd) f.ab.2
    (g.flip xa) (g.flip ya) (g.flip xb) (g.flip yb) xy.2

theorem leftBound (e : R x) (h : R y) (k : R z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (xa : B x a = true) (ya : B y a = true) (za : B z a = true) : False := by
  obtain ⟨p,hp,px,py,pz⟩ := m.key _ _ _ e h k xy.2 xz.2 yz.2
  have away {v} (u : R v) (n : B p v = false) : Apart B p v :=
    ⟨fun r => (m.rest u).2.1 (r ▸ hp),n⟩
  have g := m.g
  exact g.noStar ⟨away e px,away h py,away k pz,xy,xz,yz⟩
    (g.flip (m.mask p hp).1) (g.flip xa) (g.flip ya) (g.flip za)

theorem exposed (e : R x) (h : R y)
    (xa : B x a = false) (xd : B x d = true) (xc : B x c = false)
    (xy : B x y = false) (ya : B y a = true) : B y d = false ∧ B y c = false := by
  obtain ⟨p,q,k,px,py⟩ := m.common e h xy
  obtain ⟨pa,_,_,pd⟩ := m.mask p ⟨q,k⟩
  have g := m.g
  have yd : B y d = false := by
    apply Bool.eq_false_iff.mpr
    intro yd
    exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip k.2.2) (g.flip k.1.1.2)
      (g.flip (g.external k.1 (m.rest h))) (g.flip k.1.2.2.2) (g.flip (g.external k.1 (m.rest e)))
      pa py pd px (g.flip ya) m.f.ad.2 (g.flip xa) yd (g.flip xy) (g.flip xd)
  exact ⟨yd,m.forceC e h xd xc xy yd⟩

theorem twoRich (e : R x) (h : R y) (k : R z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (rx : Rich B a b x) (ry : Rich B a b y) (nz : ¬ Last B c a b z) : False := by
  cases za : B z a
  case true => exact m.leftBound e h k xy xz yz rx.1 ry.1 za
  cases zb : B z b
  case true => exact m.swap.leftBound e h k xy xz yz rx.2 ry.2 zb
  have g := m.g
  obtain ⟨zd,zc⟩ := m.bare k za zb nz
  obtain ⟨xd,xc⟩ := m.exposed k e za zd zc (g.flip xz.2) rx.1
  obtain ⟨yd,yc⟩ := m.exposed k h za zd zc (g.flip yz.2) ry.1
  exact Wow199.Multi.broom g.sym g.loop g.free xy.1 (g.flip m.f.ca) m.f.ad.2 (g.flip za)
    (g.flip rx.1) (g.flip ry.1) m.f.cd (g.flip zc) (g.flip xc) (g.flip yc)
    (g.flip zd) (g.flip xd) (g.flip yd) (g.flip xz.2) (g.flip yz.2) xy.2

theorem three (e : R x) (h : R y) (k : R z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (nx : ¬ Last B c a b x) (ny : ¬ Last B c a b y) (nz : ¬ Last B c a b z) : False := by
  by_cases rx : Rich B a b x
  · by_cases ry : Rich B a b y
    · exact m.twoRich e h k xy xz yz rx ry nz
    by_cases rz : Rich B a b z
    · exact m.twoRich e k h xz xy (m.g.rev yz) rx rz ny
    exact m.slimClique ⟨h,ny,ry⟩ ⟨k,nz,rz⟩ yz
  by_cases ry : Rich B a b y
  · by_cases rz : Rich B a b z
    · exact m.twoRich h k e yz (m.g.rev xy) (m.g.rev xz) ry rz nx
    exact m.slimClique ⟨e,nx,rx⟩ ⟨k,nz,rz⟩ xz
  exact m.slimClique ⟨e,nx,rx⟩ ⟨h,ny,ry⟩ xy

theorem upperClique (xy : Apart B x y) (e : Upper B c a b R x) : ¬ Upper B c a b R y := by
  intro h
  have off {v} (r : Upper B c a b R v) : Apart B a v ∧ Apart B b v ∧ B c v = true :=
    ⟨⟨m.first r.1,m.g.flip r.2.1⟩,⟨m.swap.first r.1,m.g.flip r.2.2.1⟩,
      m.g.flip r.2.2.2⟩
  obtain ⟨ax,bx,cx⟩ := off e
  obtain ⟨ay,by',cy⟩ := off h
  exact m.g.noStar ⟨m.f.ab,ax,ay,bx,by',xy⟩ m.f.ca m.f.cb cx cy

theorem lower (e : Larger R a x) (h : Larger R a y) (k : Larger R a z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (nx : ¬ Upper B c a b R x) (ny : ¬ Upper B c a b R y) (nz : ¬ Upper B c a b R z) : False := by
  have side {v} (r : Larger R a v) (n : ¬ Upper B c a b R v) (av : Apart B a v) :
      Slim B c a b R v := by
    have t := r.resolve_left av.1.symm
    exact ⟨t,fun u => n ⟨t,u⟩,fun u => Bool.eq_false_iff.mp av.2 (m.g.flip u.1)⟩
  rcases e with eq|e
  · subst x; exact m.slimClique (side h ny xy) (side k nz xz) yz
  rcases h with eq|h
  · subst y; exact m.slimClique (side (.inr e) nx (m.g.rev xy)) (side k nz yz) xz
  rcases k with eq|k
  · subst z; exact m.slimClique (side (.inr e) nx (m.g.rev xz)) (side (.inr h) ny (m.g.rev yz)) xy
  exact m.three e h k xy xz yz (fun u => nx ⟨e,u⟩) (fun u => ny ⟨h,u⟩) (fun u => nz ⟨k,u⟩)

theorem width (e : Larger R a x) (h : Larger R a y)
    (k : Larger R a z) (l : Larger R a w) (u : Four B x y z w) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  by_cases xa : Upper B c a b R x
  · exact m.lower h k l yz yw zw (m.upperClique xy xa) (m.upperClique xz xa) (m.upperClique xw xa)
  by_cases ya : Upper B c a b R y
  · exact m.lower e k l xz xw zw xa (m.upperClique yz ya) (m.upperClique yw ya)
  by_cases za : Upper B c a b R z
  · exact m.lower e h l xy xw yw xa ya (m.upperClique zw za)
  · exact m.lower e h k xy xz yz xa ya za

#print axioms width
end Bright
end Wow199.Isle
