import SweepStart
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


namespace Sweep
variable (m : Sweep B c a b d p q t)
include m

/-- If both gates miss d, a vertex adjacent to d cannot distinguish them. -/
theorem align (x0 : Rest B a b d x) (xd : B x d = true) (e : Entry B a b d r s)
    (rd : B r d = false) (n : q ≠ s) : B p x = B r x := by
  have g := m.g
  have z {w u v i} (h : Entry B a b d w u) (k : Entry B a b d v i) (l : u ≠ i)
      (wd : B w d = false) (vd : B v d = false) (wx : B w x = true) (vx : B v x = false) :
      False := by
    have j := m.pair h k l
    exact twigs g.sym g.loop g.free (g.flip h.2.2) (g.flip j.swap.ft)
      (g.flip (g.external h.1 x0)) j.far (g.flip h.1.2.2.2) (m.cross h k l)
      wx j.ft wd vx k.2.2 vd (g.external k.1 x0) xd (g.flip k.1.2.2.2)
  cases px : B p x <;> cases rx : B r x
  · rfl
  · exact (z e m.pin (Ne.symm n) rd m.solo.2.2 rx px).elim
  · exact (z m.pin e n m.solo.2.2 rd px rx).elim
  · rfl

theorem lowHit (x0 : Rest B a b d x) (xb : B x b = true) (px : B p x = false)
    (e : Entry B a b d r t) (rb : B r b = true) : B r x = true := by
  have g := m.g
  have j := m.pair m.pin e m.diff
  cases rx : B r x
  · -- t-r with r-p-q and r-b-x
    exact (twigs g.sym g.loop g.free (g.flip e.2.2) (g.flip j.ft) (g.flip e.1.2.1.2)
      (g.flip j.far) (g.flip (g.external e.1 x0)) (m.cross e m.pin m.diff.symm)
      rb j.swap.ft rx m.solo.2.1 m.pin.2.2 px m.pin.1.2.1.2 (g.flip xb)
      (g.flip (g.external m.pin.1 x0))).elim
  · rfl

theorem singles (x0 : Rest B a b d x) (xb : Apart B x b) (xd : Apart B x d)
    (e : Entry B a b d r s) (rb : B r b = false) (rd : B r d = false) :
    B r x = B c x := by
  have g := m.g
  have rc := m.pos _ _ e
  have off {v} (h : B v s = false) (k : B r v = false) : Apart B r v :=
    ⟨fun l => Bool.eq_false_iff.mp h (l ▸ e.2.2),k⟩
  cases rx : B r x <;> cases cx : B c x
  · rfl
  · exact (g.noStar ⟨farGate x0 e rx,off e.1.2.1.2 rb,off e.1.2.2.2 rd,xb,xd,m.f.bd⟩
      (g.flip rc) cx m.f.cb m.f.cd).elim
  · exact (Wow199.Multi.double g.sym g.loop g.free (m.far x0 e.1).1.symm m.f.bd.1
      rc e.2.2 rx rb rd (g.silent m.f e.1) cx m.f.cb m.f.cd (g.flip (g.external e.1 x0))
      (g.flip e.1.2.1.2) (g.flip e.1.2.2.2) xb.2 xd.2 m.f.bd.2).elim
  · rfl

theorem doubles (x0 : Rest B a b d x) (xb : Apart B x b) (e : Entry B a b d r t)
    (rb : B r b = true) : B r x = B p x := by
  have g := m.g
  have j := m.pair m.pin e m.diff
  have pb : Apart B p b :=
    ⟨fun n => Bool.eq_false_iff.mp m.pin.1.2.1.2 (n ▸ m.pin.2.2),m.solo.2.1⟩
  cases rx : B r x <;> cases px : B p x
  · rfl
  · -- p and r with leaves q,x and t,b
    exact (Wow199.Multi.double g.sym g.loop g.free (m.far x0 m.pin.1).1.symm e.1.2.1.1.symm
      (m.cross m.pin e m.diff) m.pin.2.2 px j.ft pb.2 j.swap.ft rx e.2.2 rb
      (g.flip (g.external m.pin.1 x0)) j.far (g.flip m.pin.1.2.1.2)
      (g.external e.1 x0) xb.2 (g.flip e.1.2.1.2)).elim
  · exact (g.noStar ⟨farGate x0 m.pin px,pb,⟨fun n => g.bright m.pin (n.symm ▸ e.1),j.ft⟩,
      xb,m.far x0 e.1,e.1.2.1⟩ (m.cross e m.pin m.diff.symm) rx rb e.2.2).elim
  · rfl

theorem dom (h : PartV B a b d x) : x = b ∨ x = d ∨ B x b = true ∨ B x d = true := by
  by_contra n
  simp only [not_or] at n
  have xb : Apart B x b := ⟨n.1,Bool.eq_false_iff.mpr n.2.2.1⟩
  have xd : Apart B x d := ⟨n.2.1,Bool.eq_false_iff.mpr n.2.2.2⟩
  have eq (r) (e0 : Gate B a b d r) : B r x = B p x := by
    obtain ⟨s,e⟩ := e0
    cases rb : B r b
    · cases rd : B r d
      · exact (m.singles h.1 xb xd e rb rd).trans
          (m.singles h.1 xb xd m.pin m.solo.2.1 m.solo.2.2).symm
      · obtain rfl := m.loc _ _ e (.inr rd)
        exact m.swap.doubles (shiftRest h.1) xd (exchange e) rd
    · obtain rfl := m.loc _ _ e (.inl rb)
      exact m.doubles h.1 xb e rb
  obtain ⟨v,k,l⟩ := h.1.2.2
  exact h.2 ⟨h.1,fun _ e => (eq _ e).trans ((eq _ k).symm.trans l)⟩

theorem diffToCenter (x0 : PartV B a b d x) (px : B p x = false) (xb : B x b = true) :
    B c x = true := by
  have g := m.g
  obtain ⟨r,e,rb⟩ := m.left
  have xd : B x d = false := Bool.eq_false_iff.mpr (fun z =>
    Bool.eq_false_iff.mp ((m.align x0.1 z e (m.hits e rb) m.diff).symm.trans px)
      (m.lowHit x0.1 xb px e rb))
  cases cx : B c x
  · exact (twigs g.sym g.loop g.free (g.flip m.f.cd) (g.flip m.solo.2.2) (g.flip m.f.bd.2)
      m.pin.1.2.2.2 (g.flip xd) (g.flip (m.pos _ _ m.pin)) m.f.cb (g.silent m.f m.pin.1)
      cx m.solo.2.1 m.pin.2.2 px m.pin.1.2.1.2 (g.flip xb)
      (g.flip (g.external m.pin.1 x0.1))).elim
  · rfl

theorem low (x0 : PartV B a b d x) (px : B p x = false) : B c x = true := by
  rcases m.dom x0 with u|u|u|u
  · exact u.symm ▸ m.f.cb
  · exact u.symm ▸ m.f.cd
  · exact m.diffToCenter x0 px u
  · exact m.swap.diffToCenter (shiftPart x0) px u

#print axioms dom
#print axioms low
end Sweep
end Wow199.Isle
