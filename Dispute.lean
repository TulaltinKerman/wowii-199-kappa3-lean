import SelectDocks
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def PairMiss (B : V → V → Bool) (a b d x y : V) :=
  ∃ p, Gate B a b d p ∧ B p x = false ∧ B p y = false

def Dispute (B : V → V → Bool) (a b d : V) :=
  ∃ x y q p w, Rest B a b d x ∧ Rest B a b d y ∧ Apart B x y ∧
    Entry B a b d p q ∧ Entry B a b d w q ∧
    B p x = true ∧ B p y = false ∧ B w x = false ∧ B w y = true ∧
    (∀ u v, Entry B a b d u v → q ≠ v → B u x = true ∧ B u y = true) ∧
    ¬ PairMiss B a b d x y

namespace Docks
variable (m : Docks B c a b d)
include m

theorem positiveAcross (pos : Positive B c a b d) (one : OneMask B a b d) :
    Across B a b d := by
  intro p q w t e h n
  rcases (m.pair e h n).law with r|⟨_,k|k⟩
  · exact r.1
  · exact (k.1 ((pos _ _ e).trans (pos _ _ h).symm)).elim
  · exact (k.2.2 a (by simp) (one _ _ _ _ e h a (by simp))).elim

theorem fromPair (cross : Across B a b d)
    (rx : Rest B a b d x) (ry : Rest B a b d y) (xy : B x y = false)
    (fail : ¬ PairMiss B a b d x y) : Dispute B a b d := by
  obtain ⟨p,⟨q,e⟩,py⟩ := (show ∃ p, Gate B a b d p ∧ B p y = false from ry.2.2)
  obtain ⟨w,⟨t,h⟩,wx⟩ := (show ∃ p, Gate B a b d p ∧ B p x = false from rx.2.2)
  have px : B p x = true := by
    cases f : B p x
    · exact (fail ⟨p,⟨q,e⟩,f,py⟩).elim
    · rfl
  have wy : B w y = true := by
    cases f : B w y
    · exact (fail ⟨w,⟨t,h⟩,wx,f⟩).elim
    · rfl
  have qt : q = t := Classical.byContradiction (fun n => m.compareFree cross e h n rx ry xy px py wx wy)
  subst t
  have n : x ≠ y := fun k => Bool.eq_false_iff.mp py (k ▸ px)
  refine ⟨x,y,q,p,w,rx,ry,⟨n,xy⟩,e,h,px,py,wx,wy,?_,fail⟩
  intro u v f l
  cases ux : B u x <;> cases uy : B u y
  · exact (fail ⟨u,⟨v,f⟩,ux,uy⟩).elim
  · exact (m.compareFree cross e f l rx ry xy px py ux uy).elim
  · exact (m.compareFree cross f h l.symm rx ry xy ux uy wx wy).elim
  · exact ⟨rfl,rfl⟩

theorem sharedOfNoDispute (cross : Across B a b d) (safe : ¬ Dispute B a b d) :
    Shared B a b d := by
  intro x y z rx ry rz xy xz yz
  have both {i j} (a1 : Rest B a b d i) (a2 : Rest B a b d j) (a3 : B i j = false) :
      PairMiss B a b d i j :=
    Classical.byContradiction (fun no => safe (m.fromPair cross a1 a2 a3 no))
  obtain ⟨p,⟨q,e⟩,py,pz⟩ := both ry rz yz
  obtain ⟨w,⟨t,h⟩,wx,wz⟩ := both rx rz xz
  obtain ⟨u,⟨v,f⟩,ux,uy⟩ := both rx ry xy
  cases px : B p x
  · exact ⟨p,⟨q,e⟩,px,py,pz⟩
  cases wy : B w y
  · exact ⟨w,⟨t,h⟩,wx,wy,wz⟩
  cases uz : B u z
  · exact ⟨u,⟨v,f⟩,ux,uy,uz⟩
  have qt : q = t := Classical.byContradiction (fun n => m.compareFree cross e h n rx ry xy px py wx wy)
  have qv : q = v := Classical.byContradiction (fun n => m.compareFree cross e f n rx rz xz px pz ux uz)
  subst t; subst v
  obtain ⟨i,qi,n⟩ := m.other e.1
  obtain ⟨j,g⟩ := m.outgoing qi
  have x1 : Apart B x y := ⟨fun k => Bool.eq_false_iff.mp py (k ▸ px),xy⟩
  have x2 : Apart B x z := ⟨fun k => Bool.eq_false_iff.mp pz (k ▸ px),xz⟩
  have y2 : Apart B y z := ⟨fun k => Bool.eq_false_iff.mp wz (k ▸ wy),yz⟩
  have off {k} (h : Rest B a b d k) : Apart B k i := ⟨fun s => h.1 (s.symm ▸ qi),m.g.external qi h⟩
  cases jx : B j x <;> cases jy : B j y <;> cases jz : B j z
  · exact ⟨j,⟨i,g⟩,jx,jy,jz⟩
  · exact (m.compareFree cross e g n rx rz xz px pz jx jz).elim
  · exact (m.compareFree cross e g n rx ry xy px py jx jy).elim
  · exact (m.compareFree cross e g n rx ry xy px py jx jy).elim
  · exact (m.compareFree cross g h n.symm rx ry xy jx jy wx wy).elim
  · exact (m.compareFree cross g h n.symm rx ry xy jx jy wx wy).elim
  · exact (m.compareFree cross g f n.symm rx rz xz jx jz ux uz).elim
  · exact (m.g.noStar ⟨x1,x2,off rx,y2,off ry,off rz⟩ jx jy jz g.2.2).elim

#print axioms sharedOfNoDispute
end Docks
end Wow199.Isle
