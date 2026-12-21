import WowGateways
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def Solo (B : V → V → Bool) (a b d p : V) :=
  B p a = true ∧ B p b = false ∧ B p d = false

theorem Solo.low (s : Solo B a b d p) : rankTwo B a b d p = false := by
  simp [rankTwo,s.2.1,s.2.2]

theorem Solo.swap (s : Solo B b d a p) : Solo B b a d p := ⟨s.1,s.2.2,s.2.1⟩

theorem rankLow (e : Entry B a b d p q) (l : rankTwo B a b d p = false) :
    Solo B a b d p ∨ Solo B b d a p ∨ Solo B d a b p := by
  have z := e.2.1
  unfold Hits at z
  unfold rankTwo at l
  unfold Solo
  cases x : B p a <;> cases y : B p b <;> cases w : B p d <;> simp_all

namespace Docks
variable (m : Docks B c a b d)
include m

theorem singleGroup (i : Entry B a b d p q) (j : Entry B a b d r t)
    (h : Solo B a b d p) (k : Solo B b d a r) : q = t := by
  by_contra n
  have diff : ¬ EqualLeaves B a b d p r :=
    fun e => Bool.eq_false_iff.mp k.2.2 ((e _ (by simp : a ∈ [a,b,d])).symm.trans h.1)
  have l : rankTwo B a b d r = false := by simp [rankTwo,k.2.1,k.2.2]
  exact ((m.pair i j n).different diff).2.2 (h.low.trans l.symm)

/-- Distinct singleton masks in a group force both of their leaves on every other group. -/
theorem singleOutside (i : Entry B a b d p q) (j : Entry B a b d r q)
    (h : Solo B a b d p) (k : Solo B b d a r)
    (e : Entry B a b d w t) (n : q ≠ t) : B w a = true := by
  cases wa : B w a
  case true => rfl
  have g := m.g
  have u := m.pair i e n
  have v := m.pair j e n
  have diff : ¬ EqualLeaves B a b d p w :=
    fun z => Bool.eq_false_iff.mp wa ((z a (by simp)).symm.trans h.1)
  have high : rankTwo B a b d w ≠ false := fun l => (u.different diff).2.2 (h.low.trans l.symm)
  simp [rankTwo,wa] at high
  obtain ⟨wb,wd⟩ := high
  have pw : B p w = false := by
    rcases u.law with ⟨_,_,ord|ord,_⟩|f
    · exact (Bool.eq_false_iff.mp wa (ord a (by simp) h.1)).elim
    · exact (Bool.eq_false_iff.mp h.2.1 (ord b (by simp) wb)).elim
    · exact f.1
  have rw' : B r w = true := by
    rcases v.law with f|⟨_,l|l⟩
    · exact f.1
    · exact (Bool.eq_false_iff.mp k.2.1 ((l.2 d (by simp)).trans wd)).elim
    · exact (l.2.2 b (by simp) (k.1.trans wb.symm)).elim
  cases rp : B r p
  · -- t-w-r-q-p-a
    exact (Wow199.Claw.chordless g.sym g.loop g.free (g.flip e.2.2) (g.flip v.ft)
      (g.flip v.far) (g.flip u.ft) (g.flip e.1.1.2) (g.flip rw') u.swap.ft (g.flip pw)
      wa j.2.2 rp k.2.2 (g.flip i.2.2) (g.flip i.1.1.2) h.1).elim
  · -- w-r-p-a with leaves t,d
    exact (Wow199.Multi.broom g.sym g.loop g.free e.1.2.2.1.symm (g.flip rw') (g.flip pw)
      wa e.2.2 wd rp k.2.2 v.ft k.2.1 h.1 u.ft h.2.2 e.1.1.2 m.f.ad.2
      (g.flip e.1.2.2.2)).elim

theorem soloUnique (all : SpanningMasks B a b d)
    (i : Entry B a b d p q) (j : Entry B a b d r t)
    (h : Solo B a b d p) (k : Solo B b d a r) : False := by
  obtain rfl := m.singleGroup i j h k
  have both {u v} (e : Entry B a b d u v) (n : q ≠ v) :
      B u a = true ∧ B u b = true ∧ B u d = false := by
    have ua := m.singleOutside i j h k e n
    have ub := m.reverseAB.singleOutside (changeEntry j) (changeEntry i) k.swap
      ⟨h.1,h.2.2,h.2.1⟩ (changeEntry e) n
    exact ⟨ua,ub,m.g.misses m.f e.1 e.2.2 ua ub⟩
  obtain ⟨u,⟨v,e⟩,ud⟩ := all d (by simp)
  by_cases n : q = v
  swap
  · exact Bool.eq_false_iff.mp (both e n).2.2 ud
  subst v
  obtain ⟨y,z,l⟩ := m.other i.1
  obtain ⟨x,f⟩ := m.outgoing z
  obtain ⟨xa,xb,xd⟩ := both f l
  have diff : ¬ EqualLeaves B a b d u x :=
    fun s => Bool.eq_false_iff.mp xd ((s d (by simp)).symm.trans ud)
  have low := ((m.pair e f l).different diff).2.2
  have su : Solo B d a b u := by
    refine ⟨ud,Bool.eq_false_iff.mpr (fun ua => low ?_),Bool.eq_false_iff.mpr (fun ub => low ?_)⟩
    · simp [rankTwo,ud,xa,xb,ua]
    · simp [rankTwo,ud,xa,xb,ub]
  exact Bool.eq_false_iff.mp xd (m.spin.spin.singleOutside (turn (turn e)) (turn (turn i))
    su h (turn (turn f)) l)

#print axioms soloUnique
end Docks
end Wow199.Isle
