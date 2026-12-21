import SplitColors
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def FreeV (B : V → V → Bool) (c a b d v : V) :=
  ¬ Land B c a b d false v ∧ ¬ Land B c a b d true v

def Away (B : V → V → Bool) (c a b d v : V) :=
  FreeV B c a b d v ∧ ∃ r, Token B c a b d true r ∧ B r v = false

def TailV (B : V → V → Bool) (c a b d v : V) :=
  Away B c a b d v ∧ B v a = false

def Mid (B : V → V → Bool) (c a b d v : V) :=
  Away B c a b d v ∧ B v a = true

def TopV (B : V → V → Bool) (c a b d v : V) :=
  FreeV B c a b d v ∧ ¬ Away B c a b d v

theorem FreeV.active (v0 : FreeV B c a b d v) : ¬ Quiet B a b d v := by
  intro u
  by_cases h : HasMinus B c a b d v
  · exact v0.1 (.inl ⟨u,h⟩)
  · exact v0.2 (.inl ⟨u,h⟩)

theorem TopV.hit (v0 : TopV B c a b d v) (p0 : Token B c a b d true p) : B p v = true := by
  cases e : B p v
  · exact (v0.2 ⟨v0.1,p,p0,e⟩).elim
  · rfl

namespace SplitPair
variable (m : SplitPair B c a b d)
include m

omit m in theorem freeOutside (n : ¬ Quiet B a b d v)
    (h : ∀ q, Quiet B a b d q → B v q = false) : FreeV B c a b d v := by
  have k (s : Bool) : ¬ Land B c a b d s v := by
    rintro (i|⟨q,_,e,_⟩)
    · exact n i.1
    · exact Bool.eq_false_iff.mp (h q e.1) e.2.2
  exact ⟨k false,k true⟩

theorem core : TopV B c a b d a ∧ TopV B c a b d b ∧ TopV B c a b d c ∧ TailV B c a b d d := by
  have ha := freeOutside (a:=a) (b:=b) (d:=d) (c:=c) (B:=B) (v:=a) (fun u => u.1.1 rfl) (fun _ u => u.1.2)
  have hb := freeOutside (a:=a) (b:=b) (d:=d) (c:=c) (B:=B) (v:=b) (fun u => u.2.1.1 rfl) (fun _ u => u.2.1.2)
  have hd := freeOutside (a:=a) (b:=b) (d:=d) (c:=c) (B:=B) (v:=d) (fun u => u.2.2.1 rfl) (fun _ u => u.2.2.2)
  have hc := freeOutside (a:=a) (b:=b) (d:=d) (c:=c) (B:=B) (v:=c) (fun u => Bool.eq_false_iff.mp u.1.2 (m.g.flip m.f.ca))
    (fun _ u => m.g.silent m.f u)
  obtain ⟨r,t,j⟩ := m.token true
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩,⟨hc,?_⟩,⟨hd,r,⟨t,j⟩,(m.mask j).2.2⟩,m.g.flip m.f.ad.2⟩
  · rintro ⟨_,p,⟨q,e⟩,n⟩
    exact Bool.eq_false_iff.mp n (m.mask e).1
  · rintro ⟨_,p,⟨q,e⟩,n⟩
    exact Bool.eq_false_iff.mp n (m.mask e).2.1
  · rintro ⟨_,p,⟨q,e⟩,n⟩
    exact Bool.eq_false_iff.mp n e.2.2

theorem rest (h : Away B c a b d v) : Rest B a b d v := by
  obtain ⟨k,r,⟨t,s,j,l⟩,rv⟩ := h
  refine ⟨k.active,?_,r,⟨t,j⟩,rv⟩
  rintro ⟨q,e⟩
  cases vc : B v c
  · exact k.1 (.inr ⟨q,⟨e.1,⟨v,e,vc⟩⟩,e,vc⟩)
  by_cases n : t = q
  · subst q
    exact k.2 (.inr ⟨t,s,e,vc⟩)
  exact Bool.eq_false_iff.mp rv (m.equalColor j e n (l.trans vc.symm))

theorem compare (h : Away B c a b d v) (i : Col B c a b d false p q)
    (j : Col B c a b d true r t) (rv : B r v = false)
    (pu : B p u = true) (ru : B r u = true) (uq : B u q = false) (ut : B u t = false) :
    B v u = B p v := by
  have g := m.g
  have z := m.rest h
  have vq := g.external i.1.1 z
  have vt := g.external j.1.1 z
  have n : q ≠ t := fun e => i.1.exclusive (e.symm ▸ j.1)
  have f := m.pair i.2.1 j.2.1 n
  have pr := m.opposite i.2.1 j.2.1 n i.2.2 j.2.2
  cases vu : B v u <;> cases pv : B p v
  · rfl
  · exact (Wow199.Multi.broom g.sym g.loop g.free (show q ≠ v from fun e => z.1 (e ▸ i.1.1))
      pu pr f.ft i.2.1.2.2 pv (g.flip ru) ut uq (g.flip vu) j.2.1.2.2 f.swap.ft rv
      (g.flip f.far) (g.flip vt) (g.flip vq)).elim
  · exact (twigs g.sym g.loop g.free vu (g.flip pv) (g.flip rv) vq vt (g.flip pu)
      (g.flip ru) uq ut pr i.2.1.2.2 f.ft f.swap.ft j.2.1.2.2 f.far).elim
  · rfl

theorem links (h : Away B c a b d v) :
    B v a = B v b ∧ ∀ p, Token B c a b d false p → B p v = B v a := by
  obtain ⟨r,⟨t,j⟩,rv⟩ := h.2
  have same (p) (i : Token B c a b d false p) : B v a = B p v ∧ B v b = B p v := by
    obtain ⟨q,i⟩ := i
    exact ⟨m.compare h i j rv (m.mask i).1 (m.mask j).1 i.1.1.1.2 j.1.1.1.2,
      m.compare h i j rv (m.mask i).2.1 (m.mask j).2.1 i.1.1.2.1.2 j.1.1.2.1.2⟩
  obtain ⟨p,i⟩ := m.token false
  exact ⟨(same p i).1.trans (same p i).2.symm, fun _ k => (same _ k).1.symm⟩

#print axioms links
end SplitPair
end Wow199.Isle
