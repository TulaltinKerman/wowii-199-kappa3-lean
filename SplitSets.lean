import SplitExterior
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


namespace SplitPair
variable (m : SplitPair B c a b d)
include m

theorem seesCenter (h : TailV B c a b d v) : B c v = true := by
  by_cases n : d = v
  · exact n ▸ m.f.cd
  have g := m.g
  have l := m.links h.1
  have va := h.2
  have vb := l.1.symm.trans va
  have vd : B v d = true := by
    rcases g.getHit h.1.1.active (fun e => m.core.1.2 (e.symm ▸ h.1))
      (fun e => m.core.2.1.2 (e.symm ▸ h.1)) n with u|u|u
    · exact (Bool.eq_false_iff.mp va u).elim
    · exact (Bool.eq_false_iff.mp vb u).elim
    · exact u
  obtain ⟨p,q,i⟩ := m.token false
  have u := i.1.1
  have pv := (l.2 _ ⟨q,i⟩).trans va
  cases cv : B c v
  · exact (Wow199.Claw.chordless g.sym g.loop g.free (g.flip i.2.1.2.2) (g.flip u.1.2)
      (g.flip (g.silent m.f u)) (g.flip u.2.2.2) (g.flip (g.external u (m.rest h.1)))
      (m.mask i).1 i.2.2 (m.mask i).2.2 pv (g.flip m.f.ca) m.f.ad.2 (g.flip va)
      m.f.cd cv (g.flip vd)).elim
  · rfl

theorem tailClique (h : TailV B c a b d x) (k : TailV B c a b d y) (n : x ≠ y) :
    B x y = true := by
  have off {v} (i : TailV B c a b d v) : Apart B a v ∧ Apart B b v :=
    ⟨⟨fun e => m.core.1.2 (e.symm ▸ i.1),m.g.flip i.2⟩,
     ⟨fun e => m.core.2.1.2 (e.symm ▸ i.1),m.g.flip ((m.links i.1).1.symm.trans i.2)⟩⟩
  cases e : B x y
  · exact (m.g.noStar ⟨m.f.ab,(off h).1,(off k).1,(off h).2,(off k).2,⟨n,e⟩⟩
      m.f.ca m.f.cb (m.seesCenter h) (m.seesCenter k)).elim
  · rfl

theorem topSmall (i : TopV B c a b d x) (j : TopV B c a b d y) (k : TopV B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  obtain ⟨r,t,h⟩ := m.token true
  have off {v} (e : TopV B c a b d v) : Apart B v t := by
    refine ⟨fun n => e.1.active (n.symm ▸ h.1.1),Bool.eq_false_iff.mpr ?_⟩
    intro vt
    have u := m.g.offGate h.1.1 e.1.active vt
    exact e.1.2 (.inr ⟨t,h.1,u,allPositive h.1 u⟩)
  have r0 : Token B c a b d true r := ⟨t,h⟩
  exact m.g.noStar ⟨xy,xz,off i,yz,off j,off k⟩ (i.hit r0) (j.hit r0) (k.hit r0) h.2.1.2.2

theorem midSmall (i : Mid B c a b d x) (j : Mid B c a b d y) (k : Mid B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  obtain ⟨r,t,h⟩ := m.token false
  have off {v} (e : Mid B c a b d v) : Apart B v t :=
    ⟨fun n => e.1.1.active (n.symm ▸ h.1.1),m.g.external h.1.1 (m.rest e.1)⟩
  have hit {v} (e : Mid B c a b d v) : B r v = true := ((m.links e.1).2 _ ⟨t,h⟩).trans e.2
  exact m.g.noStar ⟨xy,xz,off i,yz,off j,off k⟩ (hit i) (hit j) (hit k) h.2.1.2.2

#print axioms tailClique
#print axioms topSmall
#print axioms midSmall
end SplitPair
end Wow199.Isle
