import AllClaws
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def Blank (B : V → V → Bool) (a b d x : V) :=
  Rest B a b d x ∧ ∀ p, Gate B a b d p → B p x = false

structure Rival (B : V → V → Bool) (a b d x y : V) : Prop where
  left : Rest B a b d x
  right : Rest B a b d y
  apart : Apart B x y
  cover : ¬ PairMiss B a b d x y

theorem Rival.swap (k : Rival B a b d x y) (g : Ground B) : Rival B a b d y x :=
  ⟨k.right,k.left,g.rev k.apart,by rintro ⟨p,e,f,h⟩;exact k.cover ⟨p,e,h,f⟩⟩

theorem Rival.notBlank (k : Rival B a b d x y) (e : Blank B a b d x) : False := by
  obtain ⟨p,h,f⟩ := k.right.2.2
  exact k.cover ⟨p,h,e.2 _ h,f⟩

namespace Docks
variable (m : Docks B c a b d)
include m

theorem locate (cross : Across B a b d)
    (rx : Rest B a b d x) (ry : Rest B a b d y) (xy : B x y = false)
    (fail : ¬ PairMiss B a b d x y) : ∃ q p w, Entry B a b d p q ∧ Entry B a b d w q ∧
    B p x = true ∧ B p y = false ∧ B w x = false ∧ B w y = true ∧
    ∀ u v, Entry B a b d u v → q ≠ v → B u x = true ∧ B u y = true := by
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
  refine ⟨q,p,w,e,h,px,py,wx,wy,?_⟩
  intro u v f l
  cases ux : B u x <;> cases uy : B u y
  · exact (fail ⟨u,⟨v,f⟩,ux,uy⟩).elim
  · exact (m.compareFree cross e f l rx ry xy px py ux uy).elim
  · exact (m.compareFree cross f h l.symm rx ry xy ux uy wx wy).elim
  · exact ⟨rfl,rfl⟩


theorem tripleMiss (cross : Across B a b d)
    (rx : Rest B a b d x) (ry : Rest B a b d y) (rz : Rest B a b d z)
    (xy : B x y = false) (xz : B x z = false) (yz : B y z = false)
    (mxy : PairMiss B a b d x y) (mxz : PairMiss B a b d x z) (myz : PairMiss B a b d y z) :
    ∃ p, Gate B a b d p ∧ B p x = false ∧ B p y = false ∧ B p z = false := by
  obtain ⟨p,⟨q,e⟩,py,pz⟩ := myz
  obtain ⟨w,⟨t,h⟩,wx,wz⟩ := mxz
  obtain ⟨u,⟨v,f⟩,ux,uy⟩ := mxy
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



theorem closedBlank (cross : Across B a b d) (e : Blank B a b d z)
    (r : Rest B a b d v) (vz : B v z = true) : Blank B a b d v := by
  have g := m.g
  have step {p q w t} (i : Entry B a b d p q) (j : Entry B a b d w t) (n : q ≠ t)
      (pv : B p v = false) : B w v = false := by
    have l := m.pair i j n
    apply Bool.eq_false_iff.mpr
    intro wv
    -- t-w-p-q and w-v-z
    exact twigs g.sym g.loop g.free (g.flip j.2.2) (g.flip l.ft)
      (g.flip (g.external j.1 r)) (g.flip l.far) (g.flip (g.external j.1 e.1))
      (cross j i n.symm) wv l.swap.ft (e.2 _ ⟨t,j⟩) pv i.2.2 (e.2 _ ⟨q,i⟩)
      (g.external i.1 r) vz (g.flip (g.external i.1 e.1))
  refine ⟨r,?_⟩
  rintro w ⟨t,j⟩
  obtain ⟨p,⟨q,i⟩,pv⟩ := (show ∃ p, Gate B a b d p ∧ B p v = false from r.2.2)
  by_cases n : q = t
  · subst t
    obtain ⟨u,f,nu⟩ := m.other i.1
    obtain ⟨h,k⟩ := m.outgoing f
    exact step k j nu.symm (step i k nu pv)
  · exact step i j n pv

theorem rivalOff (cross : Across B a b d) (k : Rival B a b d x y)
    (e : Blank B a b d z) : Apart B x z :=
  ⟨fun n => k.notBlank (n.symm ▸ e),
    Bool.eq_false_iff.mpr (fun h => k.notBlank (m.closedBlank cross e k.left h))⟩

theorem rivalBarrier (cross : Across B a b d) (k : Rival B a b d x y)
    (rz : Rest B a b d z) (xz : Apart B x z) (yz : Apart B y z) : Blank B a b d z := by
  obtain ⟨q,p,w,i,j,_,_,_,_,out⟩ := m.locate cross k.left k.right k.apart.2 k.cover
  have stop {u v} (h : Entry B a b d u v) (ux : B u x = true) (uy : B u y = true) :
      B u z = false := by
    have off {l} (e : Rest B a b d l) : Apart B l v :=
      ⟨fun s => e.1 (s.symm ▸ h.1),m.g.external h.1 e⟩
    exact Bool.eq_false_iff.mpr (fun uz => m.g.noStar
      ⟨k.apart,xz,off k.left,yz,off k.right,off rz⟩ ux uy uz h.2.2)
  refine ⟨rz,?_⟩
  rintro u ⟨v,h⟩
  by_cases n : q = v
  · subst v
    obtain ⟨t,qt,ne⟩ := m.other i.1
    obtain ⟨r,l⟩ := m.outgoing qt
    obtain ⟨bx,by'⟩ := out r t l ne
    have bz := stop l bx by'
    apply Bool.eq_false_iff.mpr
    intro uz
    have force {s} (e : Rest B a b d s) (sb : B r s = true) (sz : B s z = false) :
        B u s = true := by
      cases us : B u s
      · exact (m.compareFree cross l h ne.symm e rz sz sb bz us uz).elim
      · rfl
    exact Bool.eq_false_iff.mp (stop h (force k.left bx xz.2) (force k.right by' yz.2)) uz
  · exact stop h (out u v h n).1 (out u v h n).2

#print axioms closedBlank
#print axioms rivalBarrier
end Docks
end Wow199.Isle
