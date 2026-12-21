import ClawProfiles
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


/-- The two other leaves occur together with a, always in the exceptional group t. -/
structure Sweep (B : V → V → Bool) (c a b d p q t : V) : Prop extends Docks B c a b d where
  pos : Positive B c a b d
  common : ∀ v, Gate B a b d v → B v a = true
  pin : Entry B a b d p q
  solo : Solo B a b d p
  diff : q ≠ t
  loc : ∀ v u, Entry B a b d v u → B v b = true ∨ B v d = true → u = t
  left : ∃ r, Entry B a b d r t ∧ B r b = true
  right : ∃ s, Entry B a b d s t ∧ B s d = true

def PartV (B : V → V → Bool) (a b d x : V) := Rest B a b d x ∧ ¬ Blank B a b d x

theorem exchange (e : Entry B a b d p q) : Entry B a d b p q := by
  simpa only [Entry,Quiet,Hits,and_comm,or_comm] using e

theorem shiftGate (e : Gate B a b d p) : Gate B a d b p := by
  obtain ⟨r,h⟩ := e
  exact ⟨r,exchange h⟩

theorem shiftRest (e : Rest B a b d x) : Rest B a d b x := by
  obtain ⟨n,h,p,k,l⟩ := e
  exact ⟨fun u => n ⟨u.1,u.2.2,u.2.1⟩,fun u => h (shiftGate u),p,shiftGate k,l⟩

theorem shiftPart (e : PartV B a b d x) : PartV B a d b x :=
  ⟨shiftRest e.1,fun k => e.2 ⟨e.1,fun _ u => k.2 _ (shiftGate u)⟩⟩

namespace Sweep
variable (m : Sweep B c a b d p q t)
include m

theorem swap : Sweep B c a d b p q t := by
  obtain ⟨i,j,u,v,n⟩ := m.two
  obtain ⟨r,h,k⟩ := m.left
  obtain ⟨s,l,y⟩ := m.right
  exact ⟨⟨m.g,m.g.swap m.f,⟨i,j,⟨u.1,u.2.2,u.2.1⟩,⟨v.1,v.2.2,v.2.1⟩,n⟩,
    fun _ _ e z => m.isolated _ _ ⟨e.1,e.2.2,e.2.1⟩ ⟨z.1,z.2.2,z.2.1⟩⟩,
    fun _ _ e => m.pos _ _ (exchange e),fun _ e => m.common _ (shiftGate e),
    exchange m.pin,⟨m.solo.1,m.solo.2.2,m.solo.2.1⟩,m.diff,
    fun _ _ e z => m.loc _ _ (exchange e) z.symm,⟨s,exchange l,y⟩,⟨r,exchange h,k⟩⟩

theorem cross : Across B a b d := by
  intro i j k l e h n
  cases eq : B i k
  case true => rfl
  have z := eq
  exact False.elim (
    (m.pair e h n).antiCommon z (by simp : a ∈ [a,b,d]) (m.common _ ⟨j,e⟩) (m.common _ ⟨l,h⟩)
      ((m.pos _ _ e).trans (m.pos _ _ h).symm))

theorem hits (e : Entry B a b d r s) (rb : B r b = true) : B r d = false :=
  m.g.misses m.f e.1 e.2.2 (m.common _ ⟨s,e⟩) rb

theorem joinPair (e : Entry B a b d r s) (h : Entry B a b d w s)
    (rb : B r b = true) (wd : B w d = true) : B r w = true := by
  obtain rfl := m.loc _ _ e (.inl rb)
  have g := m.g
  have l := m.pair m.pin e m.diff
  have k := m.pair m.pin h m.diff
  cases rw' : B r w
  · exact (twigs g.sym g.loop g.free (g.flip m.pin.2.2) (g.flip l.swap.ft) (g.flip k.swap.ft)
      (g.flip m.pin.1.2.1.2) (g.flip m.pin.1.2.2.2) (m.cross m.pin e m.diff)
      (m.cross m.pin h m.diff) m.solo.2.1 m.solo.2.2 rw' rb (m.hits e rb)
      (m.swap.hits (exchange h) wd) wd m.f.bd.2).elim
  · rfl

theorem small : SmallGroup B a b d := by
  intro x y z i e h k xy xz yz
  have off {u v} (l : Entry B a b d u i) (r : Entry B a b d v i) (uv : Apart B u v)
      (ub : B u b = true) := Bool.eq_false_iff.mpr
        (fun vd => Bool.eq_false_iff.mp uv.2 (m.joinPair l r ub vd))
  have leaf {v} (l : Entry B a b d v i) {s} (si : B s i = false) (vs : B v s = false) :
      Apart B v s := ⟨fun n => Bool.eq_false_iff.mp si (n ▸ l.2.2),vs⟩
  have no {s} (cs : B c s = true) (si : B s i = false)
      (xs : B x s = false) (ys : B y s = false) (zs : B z s = false) :=
    m.g.noStar ⟨xy,xz,leaf e si xs,yz,leaf h si ys,leaf k si zs⟩ (m.g.flip (m.pos _ _ e))
      (m.g.flip (m.pos _ _ h)) (m.g.flip (m.pos _ _ k)) cs
  cases xb : B x b
  case true => exact no m.f.cd e.1.2.2.2 (m.hits e xb) (off e h xy xb) (off e k xz xb)
  cases yb : B y b
  case true => exact no m.f.cd e.1.2.2.2 (off h e (m.g.rev xy) yb) (m.hits h yb) (off h k yz yb)
  cases zb : B z b
  · exact no m.f.cb e.1.2.1.2 xb yb zb
  · exact no m.f.cd e.1.2.2.2 (off k e (m.g.rev xz) zb) (off k h (m.g.rev yz) zb) (m.hits k zb)

theorem fullA : Full B a b d a :=
  ⟨(m.starOut (x:=a) (by simp)).1,(m.starOut (x:=a) (by simp)).2,m.common⟩

theorem partialB : PartV B a b d b := by
  obtain ⟨r,e,k⟩ := m.left
  have h := m.starOut (x:=b) (by simp)
  exact ⟨⟨h.1,h.2,p,⟨q,m.pin⟩,m.solo.2.1⟩,fun l => Bool.eq_false_iff.mp (l.2 _ ⟨t,e⟩) k⟩

theorem far {x i} (e : Rest B a b d x) (hi : Quiet B a b d i) : Apart B x i :=
  ⟨fun n => e.1 (n.symm ▸ hi),m.g.external hi e⟩

omit m in theorem farGate (e : Rest B a b d x) (i : Entry B a b d r s) (n : B r x = false) :
    Apart B r x := ⟨fun h => e.2.1 ⟨s,h ▸ i⟩,n⟩

theorem farC (e : Rest B a b d x) : x ≠ c := by
  obtain ⟨i,⟨j,k⟩,l⟩ := e.2.2
  exact fun n => Bool.eq_false_iff.mp l (n.symm ▸ m.pos _ _ k)

#print axioms small
end Sweep
end Wow199.Isle
