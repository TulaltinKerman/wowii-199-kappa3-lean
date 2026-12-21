import SweepWidth
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


namespace Sweep
variable {i j : V} (m : Sweep B c a b d p q t)
include m

theorem offB (h : Blank B a b d x) : Apart B x b :=
  ⟨fun e => m.partialB.2 (e ▸ h),Bool.eq_false_iff.mpr
    (fun e => m.partialB.2 (m.closedBlank m.cross h m.partialB.1 (m.g.flip e)))⟩

theorem offD (h : Blank B a b d x) : Apart B x d :=
  m.swap.offB ⟨shiftRest h.1,fun _ k => h.2 _ (shiftGate k)⟩

theorem blankType (h : Blank B a b d x) : B a x = true ∧ B c x = false := by
  have g := m.g
  have e := m.offB h
  have k := m.offD h
  have l : a ≠ x := fun n => Bool.eq_false_iff.mp (h.2 _ ⟨q,m.pin⟩) (n ▸ m.solo.1)
  have cx := (m.singles h.1 e k m.pin m.solo.2.1 m.solo.2.2).symm.trans (h.2 _ ⟨q,m.pin⟩)
  rcases g.getHit h.1.1 l e.1.symm k.1.symm with u|u|u
  · exact ⟨g.flip u,cx⟩
  · exact (Bool.eq_false_iff.mp e.2 u).elim
  · exact (Bool.eq_false_iff.mp k.2 u).elim

theorem clique (h : Blank B a b d x) (k : Blank B a b d y) (n : x ≠ y) : B x y = true := by
  have g := m.g
  obtain ⟨ax,cx⟩ := m.blankType h
  obtain ⟨ay,cy⟩ := m.blankType k
  cases xy : B x y
  · exact (Wow199.Multi.double g.sym g.loop g.free n m.f.bd.1 (g.flip m.f.ca) ax ay
      m.f.ab.2 m.f.ad.2 cx cy m.f.cb m.f.cd xy (m.offB h).2 (m.offD h).2
      (m.offB k).2 (m.offD k).2 m.f.bd.2).elim
  · rfl

theorem outside (h : Blank B a b d x) (k : ¬ Blank B a b d y)
    (xy : B x y = true) : Full B a b d y := by
  have n : ¬ Quiet B a b d y := fun u => Bool.eq_false_iff.mp (m.g.external u h.1) xy
  have l : ¬ Gate B a b d y := fun e => Bool.eq_false_iff.mp (h.2 _ e) (m.g.flip xy)
  refine ⟨n,l,?_⟩
  intro v e
  cases vy : B v y
  · exact (k (m.closedBlank m.cross h ⟨n,l,v,e,vy⟩ (m.g.flip xy))).elim
  · rfl
end Sweep

theorem Sweep.path [Fintype V] [DecidableEq V]
    (m : Sweep (adjBool G) c a b d p q t) : Traceable G :=
  m.crowned m.cross m.small (D:=Blank (adjBool G) a b d) (fun _ h => h.1)
    (fun _ _ h k => m.clique h k) (fun _ _ h k => m.outside h k)
    m.fullA (fun _ h => (m.blankType h).1) (R:=PartV (adjBool G) a b d)
    (fun _ => Iff.rfl) (fun _ _ _ _ h k l f => m.width h k l f)
    m.partialB (shiftPart m.swap.partialB) (fun _ h => m.dom h)

#print axioms Sweep.path
end Wow199.Isle
