import NegativeDocks
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


structure Narrow (B : V → V → Bool) (c a b d : V) : Prop extends Docks B c a b d where
  mask : ∀ p, Gate B a b d p → B p a = true ∧ B p b = false ∧ B p c = true ∧ B p d = false

def Pocket (B : V → V → Bool) (c a b d x : V) :=
  Rest B a b d x ∧ B x c = false ∧ B x b = false ∧ B x d = false

def Resting (B : V → V → Bool) (c a b d x : V) :=
  Rest B a b d x ∧ ¬ Pocket B c a b d x

namespace Narrow
variable (m : Narrow B c a b d)
include m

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
  have off {v} (g : Entry B a b d v q) : Apart B v b :=
    ⟨fun s => by have e := g.2.2; rw [s,g.1.2.1.2] at e; contradiction,(m.mask v ⟨q,g⟩).2.1⟩
  have hit {v} (g : Entry B a b d v q) := m.g.flip (m.mask v ⟨q,g⟩).2.2.1
  exact m.g.noStar ⟨xy,xz,off h,yz,off k,off j⟩ (hit h) (hit k) (hit j) m.f.cb

theorem anchor : Full B a b d a :=
  ⟨fun u => u.1.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.1.2 h,
    fun _ e => (m.mask _ e).1⟩

theorem leafB : Resting B c a b d b := by
  obtain ⟨p,hp⟩ := m.hasGate
  exact ⟨⟨fun u => u.2.1.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.2.1.2 h,
    p,hp,(m.mask p hp).2.1⟩,fun k => Bool.eq_false_iff.mp k.2.1 (m.g.flip m.f.cb)⟩

theorem leafD : Resting B c a b d d := by
  obtain ⟨p,hp⟩ := m.hasGate
  exact ⟨⟨fun u => u.2.2.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.2.2.2 h,
    p,hp,(m.mask p hp).2.2.2⟩,fun k => Bool.eq_false_iff.mp k.2.1 (m.g.flip m.f.cd)⟩

theorem blade (e : Rest B a b d x) : a ≠ x := by
  obtain ⟨p,h,n⟩ := e.2.2
  intro eq
  exact Bool.eq_false_iff.mp n (eq ▸ (m.mask p h).1)

theorem bladeHit (e : Pocket B c a b d x) : B x a = true := by
  have neB : b ≠ x := fun eq => m.leafB.2 (eq.symm ▸ e)
  have neD : d ≠ x := fun eq => m.leafD.2 (eq.symm ▸ e)
  rcases m.g.getHit e.1.1 (m.blade e.1) neB neD with h|h|h
  · exact h
  · exact (Bool.eq_false_iff.mp e.2.2.1 h).elim
  · exact (Bool.eq_false_iff.mp e.2.2.2 h).elim

theorem pocketClique (e : Pocket B c a b d x) (h : Pocket B c a b d y) (n : x ≠ y) :
    B x y = true := by
  have g := m.g
  have f := m.f
  cases xy : B x y
  · exact False.elim (Wow199.Multi.double g.sym g.loop g.free n f.bd.1 (g.flip f.ca)
      (g.flip (m.bladeHit e)) (g.flip (m.bladeHit h)) f.ab.2 f.ad.2
      (g.flip e.2.1) (g.flip h.2.1) f.cb f.cd xy e.2.2.1 e.2.2.2 h.2.2.1 h.2.2.2 f.bd.2)
  · rfl

theorem domin (e : Resting B c a b d v) : v = b ∨ v = d ∨ B v b = true ∨ B v d = true := by
  by_cases vb : v = b
  · exact .inl vb
  by_cases vd : v = d
  · exact .inr (.inl vd)
  refine .inr (.inr ?_)
  apply Classical.byContradiction
  intro n
  simp only [not_or] at n
  have vB := Bool.eq_false_iff.mpr n.1
  have vD := Bool.eq_false_iff.mpr n.2
  cases vc : B v c
  · exact e.2 ⟨e.1,vc,vB,vD⟩
  obtain ⟨p,hp,pv⟩ := e.1.2.2
  obtain ⟨_,pb,pc,pd⟩ := m.mask p hp
  have pn : p ≠ v := fun eq => e.1.2.1 (eq ▸ hp)
  have nb : p ≠ b := fun eq => m.leafB.1.2.1 (eq ▸ hp)
  have nd : p ≠ d := fun eq => m.leafD.1.2.1 (eq ▸ hp)
  exact m.g.noStar ⟨⟨pn,pv⟩,⟨nb,pb⟩,⟨nd,pd⟩,⟨vb,vB⟩,⟨vd,vD⟩,m.f.bd⟩
    (m.g.flip pc) (m.g.flip vc) m.f.cb m.f.cd

theorem compare (e : Rest B a b d v) (h : Entry B a b d p q) (k : Entry B a b d w t)
    (n : q ≠ t) (pv : B p v = false) : B w v = false := by
  have Z := m.pair h k n
  have g := m.g
  obtain ⟨_,pb,_,pd⟩ := m.mask p ⟨q,h⟩
  obtain ⟨_,wb,wc,wd⟩ := m.mask w ⟨t,k⟩
  have bad (wv : B w v = true) (i) (vi : B v i = true) (pi : B p i = false)
      (wi : B w i = false) (iq : B i q = false) (it : B i t = false) : False :=
    Wow199.Five.twigs g.sym g.loop g.free (g.flip k.2.2) (g.flip Z.ft)
      (g.flip (g.external k.1 e)) (g.flip Z.far) (g.flip it) (g.flip (m.cross h k n))
      wv Z.swap.ft wi pv h.2.2 pi (g.external h.1 e) vi (g.flip iq)
  apply Bool.eq_false_iff.mpr
  intro wv
  by_cases x : Pocket B c a b d v
  · have ne : t ≠ v := fun eq => e.1 (eq ▸ k.1)
    exact Wow199.Multi.double g.sym g.loop g.free ne m.f.bd.1 wc k.2.2 wv wb wd
      (g.silent m.f k.1) (g.flip x.2.1) m.f.cb m.f.cd (g.flip (g.external k.1 e))
      (g.flip k.1.2.1.2) (g.flip k.1.2.2.2) x.2.2.1 x.2.2.2 m.f.bd.2
  rcases m.domin ⟨e,x⟩ with vb|vd|vb|vd
  · exact Bool.eq_false_iff.mp wb (vb ▸ wv)
  · exact Bool.eq_false_iff.mp wd (vd ▸ wv)
  · exact bad wv b vb pb wb h.1.2.1.2 k.1.2.1.2
  · exact bad wv d vd pd wd h.1.2.2.2 k.1.2.2.2

theorem missed (e : Rest B a b d v) (wG : Gate B a b d w) : B w v = false := by
  obtain ⟨p,⟨q,h⟩,pv⟩ := (show ∃ p, Gate B a b d p ∧ B p v = false from e.2.2)
  obtain ⟨t,k⟩ := wG
  by_cases n : q = t
  · subst t
    obtain ⟨i,u,ni⟩ := m.other h.1
    obtain ⟨j,g⟩ := m.outgoing u
    exact m.compare e g k ni.symm (m.compare e h g ni pv)
  · exact m.compare e h k n pv



#print axioms missed
end Narrow
end Wow199.Isle
