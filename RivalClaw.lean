import RivalBarrier
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000

variable {R : V → Prop}

def Brush (B : V → V → Bool) (c a b d z : V) :=
  Blank B a b d z ∧ ¬ Last B c a b z

def Clear (B : V → V → Bool) (c a b d z : V) :=
  Rest B a b d z ∧ ¬ Brush B c a b d z

theorem turnBlank (e : Blank B a b d z) : Blank B b a d z := by
  refine ⟨changeRest e.1,?_⟩
  rintro p ⟨q,h⟩
  exact e.2 p ⟨q,changeEntry h⟩

theorem turnBrush (e : Brush B c a b d z) : Brush B c b a d z :=
  ⟨turnBlank e.1,fun h => e.2 ⟨h.2.1,h.1,h.2.2⟩⟩

theorem turnRival (k : Rival B a b d x y) : Rival B b a d x y :=
  ⟨changeRest k.left,changeRest k.right,k.apart,by
    rintro ⟨p,⟨q,h⟩,px,py⟩
    exact k.cover ⟨p,⟨q,changeEntry h⟩,px,py⟩⟩

namespace Bright
variable (m : Bright B c a b d R)
include m

theorem across : Across B a b d := fun i j n => m.cross i j n

theorem blankD : Blank B a b d d :=
  ⟨m.rest m.last,fun p e => (m.mask p e).2.2.2⟩

theorem centerFull : Full B a b d c :=
  ⟨fun u => Bool.eq_false_iff.mp u.1.2 (m.g.flip m.f.ca),
    fun ⟨_,g,_,h⟩ => Bool.eq_false_iff.mp (m.g.silent m.f g) h,
    fun _ e => (m.mask _ e).2.2.1⟩

theorem rivalD (k : Rival B a b d x y) : Apart B x d :=
  m.rivalOff m.across k m.blankD

theorem rivalC (k : Rival B a b d x y) : B x c = true := by
  obtain ⟨q,p,w,e,_,px,py,_,_,out⟩ := m.locate m.across k.left k.right k.apart.2 k.cover
  obtain ⟨_,_,pc,pd⟩ := m.mask _ ⟨q,e⟩
  have g := m.g
  have qx : q ≠ x := fun n => k.left.1 (n ▸ e.1)
  have yd := m.rivalD (k.swap g)
  cases xc : B x c
  case true => rfl
  have yc : B y c = true := by
    obtain ⟨t,u,diff⟩ := m.other e.1
    obtain ⟨h,j⟩ := m.outgoing u
    obtain ⟨_,_,hc,_⟩ := m.mask _ ⟨t,j⟩
    have xt : Apart B x t := ⟨fun n => k.left.1 (n.symm ▸ u),g.external u k.left⟩
    have yt : Apart B y t := ⟨fun n => k.right.1 (n.symm ▸ u),g.external u k.right⟩
    have off {v} (r : Rest B a b d v) (vc : B v c = false) : Apart B v c :=
      ⟨fun n => r.2.2.elim (fun p f => Bool.eq_false_iff.mp f.2 (n.symm ▸ m.centerFull.2.2 p f.1)),vc⟩
    have ct : Apart B c t := ⟨fun n => m.centerFull.1 (n.symm ▸ u),g.silent m.f u⟩
    cases yc : B y c
    · obtain ⟨hx,hy⟩ := out h t j diff
      exact (g.noStar ⟨k.apart,off k.left xc,xt,off k.right yc,yt,ct⟩ hx hy hc j.2.2).elim
    · rfl
  -- Double star with centers p and c, leaves q,x and d,y.
  exact (Wow199.Multi.double g.sym g.loop g.free qx yd.1.symm pc e.2.2 px pd py
    (g.silent m.f e.1) (g.flip xc) m.f.cd (g.flip yc) (g.flip (g.external e.1 k.left))
    (g.flip e.1.2.2.2) (g.flip (g.external e.1 k.right)) (m.rivalD k).2 k.apart.2 (g.flip yd.2)).elim

theorem rivalA (k : Rival B a b d x y) : B x a = true ∨ B y a = true := by
  obtain ⟨q,p,w,e,_,_,_,_,_,out⟩ := m.locate m.across k.left k.right k.apart.2 k.cover
  obtain ⟨t,u,diff⟩ := m.other e.1
  obtain ⟨h,j⟩ := m.outgoing u
  obtain ⟨hx,hy⟩ := out h t j diff
  have off {v} (r : Rest B a b d v) : Apart B v t :=
    ⟨fun n => r.1 (n.symm ▸ u),m.g.external u r⟩
  have n {v} (r : Rest B a b d v) : v ≠ a := by
    obtain ⟨p,e,z⟩ := r.2.2
    exact fun v => Bool.eq_false_iff.mp z (v.symm ▸ m.anchor.2.2 p e)
  cases xa : B x a
  case true => exact .inl rfl
  cases ya : B y a
  case true => exact .inr rfl
  exact (m.g.noStar ⟨k.apart,⟨n k.left,xa⟩,off k.left,⟨n k.right,ya⟩,off k.right,u.1⟩
    hx hy (m.mask _ ⟨t,j⟩).1 j.2.2).elim

theorem restrictGate (e : Gate B a b d p) :
    Bright B c a b d (fun x => Rest B a b d x ∧ B p x = false) :=
  ⟨m.toDocks,m.mask,fun h => h.1,⟨m.blankD.1,m.blankD.2 _ e⟩,
    fun _ _ _ i j k _ _ _ => ⟨p,e,i.2,j.2,k.2⟩⟩

#print axioms rivalC
end Bright
end Wow199.Isle
