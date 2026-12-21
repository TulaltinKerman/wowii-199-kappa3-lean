import ConflictSingle
import ConflictDouble
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 2500000

structure Opp (B : V → V → Bool) (a b d c p q r t : V) : Prop extends Docks B c a b d where
  pos : Positive B c a b d
  i : Entry B a b d p q
  j : Entry B a b d r t
  diff : q ≠ t
  h : Solo B a b d p
  ra : B r a = false
  rb : B r b = true
  rd : B r d = true

namespace Opp
variable (m : Opp B a b d c p q r t)
include m

theorem pr : B p r = false := by
  rcases (m.pair m.i m.j m.diff).law with ⟨_,_,ord|ord,_⟩|f
  · exact (Bool.eq_false_iff.mp m.ra (ord a (by simp) m.h.1)).elim
  · exact (Bool.eq_false_iff.mp m.h.2.1 (ord b (by simp) m.rb)).elim
  · exact f.1

theorem host : Frame8 B a b d c p q r t := by
  have g := m.g
  have ne {x y} (h : B x y = true) : x ≠ y :=
    fun e => Bool.eq_false_iff.mp (g.loop y) (e ▸ h)
  have u := m.i.1
  have v := m.j.1
  have f := m.f
  have l := m.pair m.i m.j m.diff
  have nq : c ≠ q := fun h => (m.starOut (x:=c) (by simp)).1 (h.symm ▸ u)
  have nt : c ≠ t := fun h => (m.starOut (x:=c) (by simp)).1 (h.symm ▸ v)
  have pt : p ≠ t := fun h => g.bright m.i (h.symm ▸ v)
  have qr : q ≠ r := fun h => g.bright m.j (h ▸ u)
  have pr' : p ≠ r := fun h => Bool.eq_false_iff.mp m.ra (h ▸ m.h.1)
  have ar : a ≠ r := fun h => Bool.eq_false_iff.mp v.1.2 (h.symm ▸ m.j.2.2)
  have bp : b ≠ p := fun h => Bool.eq_false_iff.mp u.2.1.2 (h.symm ▸ m.i.2.2)
  have dp : d ≠ p := fun h => Bool.eq_false_iff.mp u.2.2.2 (h.symm ▸ m.i.2.2)
  exact ⟨g,f.ab.1,f.ab.2,f.ad.1,f.ad.2,(ne f.ca).symm,g.flip f.ca,
    (ne m.h.1).symm,g.flip m.h.1,u.1.1,u.1.2,ar,g.flip m.ra,v.1.1,v.1.2,
    f.bd.1,f.bd.2,(ne f.cb).symm,g.flip f.cb,bp,g.flip m.h.2.1,u.2.1.1,u.2.1.2,
    (ne m.rb).symm,g.flip m.rb,v.2.1.1,v.2.1.2,
    (ne f.cd).symm,g.flip f.cd,dp,g.flip m.h.2.2,u.2.2.1,u.2.2.2,
    (ne m.rd).symm,g.flip m.rd,v.2.2.1,v.2.2.2,
    (ne (m.pos _ _ m.i)).symm,g.flip (m.pos _ _ m.i),nq,g.silent f u,
    (ne (m.pos _ _ m.j)).symm,g.flip (m.pos _ _ m.j),nt,g.silent f v,
    ne m.i.2.2,m.i.2.2,pr',m.pr,pt,l.ft,qr,g.flip l.swap.ft,
    m.diff,l.far,ne m.j.2.2,m.j.2.2⟩

theorem extraRow (e : Extra a b d c p q r t x) (h : Hits B a b d x) :
    ∃ k, Row B a b d c p q r t x k :=
  m.host.single e h (fun xq xt => m.diff (m.distinct ⟨m.i.1,h,xq⟩ ⟨m.j.1,h,xt⟩))

theorem collision {l k : Kind} (h : Row B a b d c p q r t x l)
    (i : Row B a b d c p q r t y k) (n : x ≠ y) : legal l k (B x y) = true :=
  m.host.pair n h i

#print axioms extraRow
#print axioms collision
end Opp
end Wow199.Last
