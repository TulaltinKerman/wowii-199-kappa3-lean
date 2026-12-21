import ColorsLift
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


structure Stripe (B : V → V → Bool) (c a b d p q : V) : Prop extends Docks B c a b d where
  pos : Positive B c a b d
  off : ∀ x, Gate B a b d x → B x d = false
  pin : Entry B a b d p q
  pa : B p a = true
  pb : B p b = false
  pairPort : ∃ r t, Entry B a b d r t ∧ B r a = true ∧ B r b = true

def EndD (B : V → V → Bool) (a b d x : V) :=
  Rest B a b d x ∧ (x = d ∨ B x d = true)

def Strip (B : V → V → Bool) (c a b d x : V) :=
  ¬ Quiet B a b d x ∧ ¬ Gate B a b d x ∧ x ≠ c ∧ Apart B x d

namespace Stripe
variable (m : Stripe B c a b d p q)
include m

theorem comp : Compatible B c a b d := ⟨m.pos,d,by simp,m.off⟩

theorem pc : B p c = true := m.pos _ _ m.pin
theorem pd : B p d = false := m.off _ ⟨q,m.pin⟩

theorem fullC : Full B a b d c := by
  have h := m.starOut (x:=c) (by simp)
  exact ⟨h.1,h.2,by rintro i ⟨j,e⟩; exact m.pos _ _ e⟩

theorem restB : Rest B a b d b := by
  have h := m.starOut (x:=b) (by simp)
  exact ⟨h.1,h.2,p,⟨q,m.pin⟩,m.pb⟩

theorem endD : EndD B a b d d := by
  have h := m.starOut (x:=d) (by simp)
  exact ⟨⟨h.1,h.2,p,⟨q,m.pin⟩,m.pd⟩,.inl rfl⟩

theorem blank (h : EndD B a b d x) : Blank B a b d x := by
  have z : Blank B a b d d := ⟨m.endD.1,m.off⟩
  rcases h.2 with rfl|e
  · exact z
  exact m.closedBlank (m.compatible m.comp).1 z h.1 e

theorem flatB (h : Blank B a b d x) : Apart B x b := by
  obtain ⟨r,t,i,_,rb⟩ := m.pairPort
  have clash : ¬ Blank B a b d b := fun l => Bool.eq_false_iff.mp (l.2 _ ⟨t,i⟩) rb
  exact ⟨fun e => clash (e ▸ h),Bool.eq_false_iff.mpr
    (fun e => clash (m.closedBlank (m.compatible m.comp).1 h m.restB (m.g.flip e)))⟩

theorem endType (h : EndD B a b d x) : Apart B x a ∧ Apart B x b ∧ B c x = true := by
  have g := m.g
  have z := m.blank h
  have bx := m.flatB z
  have cx : B c x = true := by
    rcases h.2 with e|xd
    · exact e.symm ▸ m.f.cd
    cases k : B c x
    · -- c has branches b, p-q, d-x
      exact (twigs g.sym g.loop g.free (g.flip m.f.cb) (g.flip m.pb) m.f.bd.2
        m.pin.1.2.1.2 (g.flip bx.2) (g.flip m.pc) m.f.cd (g.silent m.f m.pin.1) k
        m.pd m.pin.2.2 (z.2 _ ⟨q,m.pin⟩) m.pin.1.2.2.2 (g.flip xd)
        (g.flip (g.external m.pin.1 h.1))).elim
    · rfl
  refine ⟨⟨fun e => Bool.eq_false_iff.mp (z.2 _ ⟨q,m.pin⟩) (e.symm ▸ m.pa),?_⟩,bx,cx⟩
  rcases h.2 with e|xd
  · exact e.symm ▸ g.flip m.f.ad.2
  apply Bool.eq_false_iff.mpr
  intro xa
  obtain ⟨r,t,i,ra,rb⟩ := m.pairPort
  -- r-a-x-d with leaves t,b
  exact Wow199.Multi.broom g.sym g.loop g.free i.1.2.1.1.symm ra (z.2 _ ⟨t,i⟩)
    (m.off _ ⟨t,i⟩) i.2.2 rb (g.flip xa) m.f.ad.2 i.1.1.2 m.f.ab.2 xd
    (g.external i.1 h.1) bx.2 i.1.2.2.2 (g.flip m.f.bd.2) (g.flip i.1.2.1.2)

theorem endClique (h : EndD B a b d x) (k : EndD B a b d y) (n : x ≠ y) : B x y = true := by
  obtain ⟨xa,xb,cx⟩ := m.endType h
  obtain ⟨ya,yb,cy⟩ := m.endType k
  cases e : B x y
  · exact (m.g.noStar ⟨⟨n,e⟩,xa,xb,ya,yb,m.f.ab⟩ cx cy m.f.ca m.f.cb).elim
  · rfl

theorem endClosed (h : EndD B a b d x) (k : Rest B a b d y)
    (yx : B y x = true) : EndD B a b d y := by
  have g := m.g
  have z := m.blank h
  have l := m.closedBlank (m.compatible m.comp).1 z k yx
  have yb := m.flatB l
  rcases h.2 with e|xd
  · exact ⟨k,.inr (e ▸ yx)⟩
  by_cases e : y = d
  · exact ⟨k,.inl e⟩
  cases yd : B y d
  case true => exact ⟨k,.inr yd⟩
  have ya : B y a = true := by
    have n : a ≠ y := fun i => Bool.eq_false_iff.mp (l.2 p ⟨q,m.pin⟩) (i ▸ m.pa)
    rcases g.getHit k.1 n yb.1.symm (Ne.symm e) with u|u|u
    · exact u
    · exact (Bool.eq_false_iff.mp yb.2 u).elim
    · exact (Bool.eq_false_iff.mp yd u).elim
  -- q-p-a-y-x-d
  exact (Wow199.Claw.chordless g.sym g.loop g.free (g.flip m.pin.2.2) (g.flip m.pin.1.1.2)
    (g.flip (g.external m.pin.1 k)) (g.flip (g.external m.pin.1 h.1))
    (g.flip m.pin.1.2.2.2) m.pa (l.2 p ⟨q,m.pin⟩) (z.2 p ⟨q,m.pin⟩) m.pd
    (g.flip ya) (g.flip (m.endType h).1.2) m.f.ad.2 yx yd xd).elim

theorem endExternal (h : EndD B a b d x) (k : ¬ EndD B a b d y)
    (xy : B x y = true) : Full B a b d y := by
  have n : ¬ Quiet B a b d y := fun u => Bool.eq_false_iff.mp (m.g.external u h.1) xy
  have l : ¬ Gate B a b d y := fun e => Bool.eq_false_iff.mp ((m.blank h).2 _ e) (m.g.flip xy)
  refine ⟨n,l,?_⟩
  intro v e
  cases vy : B v y
  · exact (k (m.endClosed h ⟨n,l,v,e,vy⟩ (m.g.flip xy))).elim
  · rfl

#print axioms endClique
#print axioms endExternal
end Stripe
end Wow199.Isle
