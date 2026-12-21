import NegativeDocks
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


variable {R : V → Prop}
def Common (B : V → V → Bool) (a b d : V) (R : V → Prop) :=
  ∀ x y z, R x → R y → R z →
    B x y = false → B x z = false → B y z = false →
    ∃ p, Gate B a b d p ∧ B p x = false ∧ B p y = false ∧ B p z = false

def Shared (B : V → V → Bool) (a b d : V) := Common B a b d (Rest B a b d)
structure Bright (B : V → V → Bool) (c a b d : V) (R : V → Prop) : Prop extends Docks B c a b d where
  mask : ∀ p, Gate B a b d p → B p a = true ∧ B p b = true ∧ B p c = true ∧ B p d = false
  rest : ∀ {x}, R x → Rest B a b d x
  last : R d
  key : Common B a b d R

def Last (B : V → V → Bool) (c a b x : V) :=
  B x a = false ∧ B x b = false ∧ B x c = true
def Rich (B : V → V → Bool) (a b x : V) := B x a = true ∧ B x b = true
def Slim (B : V → V → Bool) (c a b : V) (R : V → Prop) (x : V) :=
  R x ∧ ¬ Last B c a b x ∧ ¬ Rich B a b x

theorem changeRest (h : Rest B a b d x) : Rest B b a d x := by
  simpa only [Rest,Gate,Entry,Quiet,Hits,and_left_comm,or_left_comm] using h

theorem changeSlim (h : Slim B c a b R x) : Slim B c b a R x :=
  ⟨h.1,fun k => h.2.1 ⟨k.2.1,k.1,k.2.2⟩,fun k => h.2.2 ⟨k.2,k.1⟩⟩

theorem changeEntry (h : Entry B a b d p q) : Entry B b a d p q := by
  simpa only [Entry,Quiet,Hits,and_left_comm,or_left_comm] using h

namespace Bright
variable (m : Bright B c a b d R)
include m

theorem swap : Bright B c b a d R := by
  have f := m.f
  refine ⟨⟨m.g,⟨f.cb,f.ca,f.cd,m.g.rev f.ab,f.bd,f.ad⟩,?_,?_⟩,?_,fun e => changeRest (m.rest e),m.last,?_⟩
  · obtain ⟨i,j,u,v,n⟩ := m.two
    exact ⟨i,j,⟨u.2.1,u.1,u.2.2⟩,⟨v.2.1,v.1,v.2.2⟩,n⟩
  · intro i j u v
    exact m.isolated _ _ ⟨u.2.1,u.1,u.2.2⟩ ⟨v.2.1,v.1,v.2.2⟩
  · rintro x ⟨q,e⟩
    obtain ⟨xa,xb,k⟩ := m.mask x ⟨q,changeEntry e⟩
    exact ⟨xb,xa,k⟩
  · intro x y z hx hy hz xy xz yz
    obtain ⟨p,⟨q,e⟩,h⟩ := m.key x y z hx hy hz xy xz yz
    exact ⟨p,⟨q,changeEntry e⟩,h⟩

theorem cross (e : Entry B a b d p q) (k : Entry B a b d w t) (n : q ≠ t) :
    B p w = true := by
  obtain ⟨pa,_,pc,_⟩ := m.mask p ⟨q,e⟩
  obtain ⟨wa,_,wc,_⟩ := m.mask w ⟨t,k⟩
  rcases (m.pair e k n).law with h|⟨_,h|h⟩
  · exact h.1
  · exact (h.1 (pc.trans wc.symm)).elim
  · exact (h.2.2 a (by simp) (pa.trans wa.symm)).elim


theorem small (h : Entry B a b d x q) (k : Entry B a b d y q) (j : Entry B a b d z q)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  have off {v} (g : Entry B a b d v q) : Apart B v d :=
    ⟨fun s => by have e := g.2.2; rw [s,g.1.2.2.2] at e; contradiction,(m.mask v ⟨q,g⟩).2.2.2⟩
  have hit {v} (g : Entry B a b d v q) := m.g.flip (m.mask v ⟨q,g⟩).2.2.1
  exact m.g.noStar ⟨xy,xz,off h,yz,off k,off j⟩ (hit h) (hit k) (hit j) m.f.cd



theorem anchor : Full B a b d a :=
  ⟨fun u => u.1.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.1.2 h,
    fun _ e => (m.mask _ e).1⟩
theorem first (e : R x) : a ≠ x := by
  obtain ⟨p,h,n⟩ := (m.rest e).2.2
  intro eq
  exact Bool.eq_false_iff.mp n (eq ▸ (m.mask p h).1)

theorem common (e : R x) (h : R y) (xy : B x y = false) :
    ∃ p q, Entry B a b d p q ∧ B p x = false ∧ B p y = false := by
  obtain ⟨p,⟨q,k⟩,px,py,_⟩ := m.key x y y e h h xy xy (m.g.loop y)
  exact ⟨p,q,k,px,py⟩

theorem bothD (e : R x) (xa : B x a = true) (xd : B x d = true) : B x b = true := by
  obtain ⟨p,⟨q,k⟩,px⟩ := (m.rest e).2.2
  obtain ⟨pa,pb,_,pd⟩ := m.mask p ⟨q,k⟩
  have f := m.f
  cases xb : B x b
  · exact False.elim (Wow199.Multi.broom m.g.sym m.g.loop m.g.free k.1.2.1.1.symm
      pa px pd k.2.2 pb (m.g.flip xa) f.ad.2 k.1.1.2 f.ab.2 xd (m.g.external k.1 (m.rest e)) xb
      k.1.2.2.2 (m.g.flip f.bd.2) (m.g.flip k.1.2.1.2))
  · rfl

theorem slimA (e : Slim B c a b R x) (xa : B x a = true) :
    B x b = false ∧ B x d = false :=
  ⟨Bool.eq_false_iff.mpr (fun xb => e.2.2 ⟨xa,xb⟩),
    Bool.eq_false_iff.mpr (fun xd => e.2.2 ⟨xa,m.bothD e.1 xa xd⟩)⟩

theorem bare (e : R x) (xa : B x a = false) (xb : B x b = false)
    (n : ¬ Last B c a b x) : B x d = true ∧ B x c = false := by
  have xc := Bool.eq_false_iff.mpr (fun h => n ⟨xa,xb,h⟩)
  have neq : d ≠ x := fun e => Bool.eq_false_iff.mp xc (e ▸ m.g.flip m.f.cd)
  have near := m.g.getHit (m.rest e).1 (m.first e) (m.swap.first e) neq
  exact ⟨(near.resolve_left (Bool.eq_false_iff.mp xa)).resolve_left (Bool.eq_false_iff.mp xb),xc⟩

theorem sides (e : R x) (h : R y)
    (xa : B x a = true) (xb : B x b = false) (ya : B y a = false) (yb : B y b = true) :
    B x y = true := by
  cases xy : B x y
  case true => rfl
  obtain ⟨p,q,k,px,py⟩ := m.common e h xy
  obtain ⟨pa,pb,_⟩ := m.mask p ⟨q,k⟩
  have g := m.g
  exact False.elim (Wow199.Five.twigs g.sym g.loop g.free (g.flip k.2.2)
    (g.flip k.1.1.2) (g.flip k.1.2.1.2) (g.flip (g.external k.1 (m.rest e))) (g.flip (g.external k.1 (m.rest h)))
    pa pb px py m.f.ab.2 (g.flip xa) (g.flip ya) (g.flip xb) (g.flip yb) xy)

theorem sameSide (e : Slim B c a b R x) (h : Slim B c a b R y)
    (xy : Apart B x y) (xa : B x a = true) (ya : B y a = true) : False := by
  obtain ⟨p,q,k,px,py⟩ := m.common e.1 h.1 xy.2
  obtain ⟨pa,pb,_⟩ := m.mask p ⟨q,k⟩
  have g := m.g
  exact Wow199.Multi.double g.sym g.loop g.free k.1.2.1.1.symm xy.1 pa k.2.2 pb px py
    k.1.1.2 m.f.ab.2 (g.flip xa) (g.flip ya) (g.flip k.1.2.1.2)
    (g.flip (g.external k.1 (m.rest e.1))) (g.flip (g.external k.1 (m.rest h.1)))
    (g.flip (m.slimA e xa).1) (g.flip (m.slimA h ya).1) xy.2

theorem forceC (e : R x) (h : R y)
    (xd : B x d = true) (xc : B x c = false)
    (xy : B x y = false) (yd : B y d = false) : B y c = false := by
  obtain ⟨p,q,k,px,py⟩ := m.common e h xy
  obtain ⟨_,_,pc,pd⟩ := m.mask p ⟨q,k⟩
  have g := m.g
  apply Bool.eq_false_iff.mpr
  intro yc
  exact Wow199.Five.twigs g.sym g.loop g.free yc (g.flip py) yd (g.external k.1 (m.rest h)) (g.flip xy)
    (g.flip pc) m.f.cd (g.silent m.f k.1) (g.flip xc) pd k.2.2 px k.1.2.2.2
    (g.flip xd) (g.flip (g.external k.1 (m.rest e)))

#print axioms sameSide
end Bright
end Wow199.Isle
