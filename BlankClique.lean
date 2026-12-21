import RivalClaw
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000

namespace Bright
variable {R : V → Prop}
variable (m : Bright B c a b d R)
include m


theorem singleLeaf (k : Rival B a b d x y) (e : Brush B c a b d z) :
    B z a = true ∨ B z b = true := by
  cases za : B z a
  case true => exact .inl rfl
  cases zb : B z b
  case true => exact .inr rfl
  obtain ⟨q,p,w,i,j,_,_,wx,_,_⟩ := m.locate m.across k.left k.right k.apart.2 k.cover
  have g := m.g
  obtain ⟨_,_,wc,wd⟩ := m.mask _ ⟨q,j⟩
  obtain ⟨zd,zc⟩ := (m.restrictGate (p := w) ⟨q,j⟩).bare ⟨e.1.1,e.1.2 _ ⟨q,j⟩⟩ za zb e.2
  -- x-c-w-q and c-d-z.
  exact (twigs g.sym g.loop g.free (m.rivalC k) (g.flip wx) (m.rivalD k).2
    (g.external i.1 k.left) (m.rivalOff m.across k e.1).2 (g.flip wc) m.f.cd
    (g.silent m.f i.1) (g.flip zc) wd j.2.2 (e.1.2 _ ⟨q,j⟩) i.1.2.2.2
    (g.flip zd) (g.flip (g.external i.1 e.1.1))).elim

theorem bothSee (k : Rival B a b d x y) (e : Blank B a b d z) (za : B z a = true)
    (xa : B x a = true) : B y a = true := by
  obtain ⟨q,p,w,i,j,_,_,wx,wy,_⟩ := m.locate m.across k.left k.right k.apart.2 k.cover
  have g := m.g
  have qy : q ≠ y := fun n => k.right.1 (n ▸ i.1)
  have off := m.rivalOff m.across k e
  cases ya : B y a
  case true => rfl
  -- Centers w,a with leaves q,y and x,z.
  exact (Wow199.Multi.double g.sym g.loop g.free qy off.1 (m.mask _ ⟨q,j⟩).1 j.2.2 wy wx
    (e.2 _ ⟨q,j⟩) i.1.1.2 (g.flip ya) (g.flip xa) (g.flip za) (g.flip (g.external i.1 k.right))
    (g.flip (g.external i.1 k.left)) (g.flip (g.external i.1 e.1)) (g.flip k.apart.2)
    (m.rivalOff m.across (k.swap g) e).2 off.2).elim

theorem leafFans (k : Rival B a b d x y) (e : Blank B a b d z) (za : B z a = true) :
    B x a = true ∧ B y a = true := by
  rcases m.rivalA k with t|t
  · exact ⟨t,m.bothSee k e za t⟩
  · exact ⟨m.bothSee (k.swap m.g) e za t,t⟩

/-- All blank neighbors of a blank vertex touching a common leaf touch it too. -/
theorem sameAnchor (k : Rival B a b d x y) (e : Blank B a b d z) (h : Blank B a b d v)
    (za : B z a = true) (zv : B z v = true) : B v a = true := by
  obtain ⟨q,p,w,i,j,_,_,wx,_,_⟩ := m.locate m.across k.left k.right k.apart.2 k.cover
  have g := m.g
  cases va : B v a
  case true => rfl
  -- x-a-w-q and a-z-v.
  exact (twigs g.sym g.loop g.free (m.leafFans k e za).1 (g.flip wx)
    (m.rivalOff m.across k e).2 (g.external i.1 k.left) (m.rivalOff m.across k h).2
    (g.flip (m.mask _ ⟨q,j⟩).1) (g.flip za) i.1.1.2 (g.flip va)
    (e.2 _ ⟨q,j⟩) j.2.2 (h.2 _ ⟨q,j⟩) (g.external i.1 e.1) zv
    (g.flip (g.external i.1 h.1))).elim

theorem missD (k : Rival B a b d x y) (e : Brush B c a b d z) : Apart B z d := by
  have n : z ≠ d := fun eq => e.2 (eq.symm ▸ (show Last B c a b d from
    ⟨m.g.flip m.f.ad.2,m.g.flip m.f.bd.2,m.g.flip m.f.cd⟩))
  refine ⟨n,Bool.eq_false_iff.mpr ?_⟩
  intro zd
  rcases m.singleLeaf k e with h|h
  · exact Bool.eq_false_iff.mp (m.g.flip m.f.ad.2) (m.sameAnchor k e.1 m.blankD h zd)
  · exact Bool.eq_false_iff.mp (m.g.flip m.f.bd.2)
      (m.swap.sameAnchor (turnRival k) (turnBlank e.1) m.swap.blankD h zd)

theorem missC (k : Rival B a b d x y) (e : Brush B c a b d z) : B c z = false := by
  have l := k.swap m.g
  exact Bool.eq_false_iff.mpr fun cz =>
    m.g.noStar ⟨k.apart,m.rivalOff m.across k e.1,m.rivalD k,
      m.rivalOff m.across l e.1,m.rivalD l,m.missD k e⟩
      (m.g.flip (m.rivalC k)) (m.g.flip (m.rivalC l)) cz m.f.cd

theorem sharedLeafEdge (k : Rival B a b d x y) (e : Blank B a b d z) (h : Blank B a b d v)
    (za : B z a = true) (va : B v a = true) (zv : Apart B z v) : False := by
  have s := k.swap m.g
  obtain ⟨xa,ya⟩ := m.leafFans k e za
  exact m.g.noStar ⟨k.apart,m.rivalOff m.across k e,m.rivalOff m.across k h,
    m.rivalOff m.across s e,m.rivalOff m.across s h,zv⟩
    (m.g.flip xa) (m.g.flip ya) (m.g.flip za) (m.g.flip va)

theorem diffLeafEdge (k : Rival B a b d x y) (e : Brush B c a b d z) (h : Brush B c a b d v)
    (za : B z a = true) (vb : B v b = true) (zv : Apart B z v) : False := by
  cases va : B v a
  case true => exact m.sharedLeafEdge k e.1 h.1 za va zv
  cases zb : B z b
  case true => exact m.swap.sharedLeafEdge (turnRival k) (turnBlank e.1) (turnBlank h.1) zb vb zv
  have g := m.g
  -- d-c-a-z and c-b-v.
  exact twigs g.sym g.loop g.free (g.flip m.f.cd) (g.flip m.f.ad.2) (g.flip m.f.bd.2)
    (g.flip (m.missD k e).2) (g.flip (m.missD k h).2) m.f.ca m.f.cb (m.missC k e) (m.missC k h)
    m.f.ab.2 (g.flip za) (g.flip va) (g.flip zb) (g.flip vb) zv.2

theorem clique (k : Rival B a b d x y) (e : Brush B c a b d z) (h : Brush B c a b d v)
    (n : z ≠ v) : B z v = true := by
  cases zv : B z v
  case true => rfl
  exfalso
  have t : Apart B z v := ⟨n,zv⟩
  rcases m.singleLeaf k e with za|zb <;> rcases m.singleLeaf k h with va|vb
  · exact m.sharedLeafEdge k e.1 h.1 za va t
  · exact m.diffLeafEdge k e h za vb t
  · exact m.diffLeafEdge k h e va zb (m.g.rev t)
  · exact m.swap.sharedLeafEdge (turnRival k) (turnBlank e.1) (turnBlank h.1) zb vb t

theorem adjacentRest (k : Rival B a b d x y) (e : Brush B c a b d z) (vR : Rest B a b d v)
    (zv : B z v = true) : Brush B c a b d v := by
  have u := m.closedBlank m.across e.1 vR (m.g.flip zv)
  refine ⟨u,?_⟩
  intro l
  rcases m.singleLeaf k e with za|zb
  · exact Bool.eq_false_iff.mp l.1 (m.sameAnchor k e.1 u za zv)
  · exact Bool.eq_false_iff.mp l.2.1
      (m.swap.sameAnchor (turnRival k) (turnBlank e.1) (turnBlank u) zb zv)

theorem adjacent (k : Rival B a b d x y) (e : Brush B c a b d z)
    (out : ¬ Brush B c a b d v) (zv : B z v = true) : Full B a b d v ∧ v ≠ c := by
  have u : ¬ Quiet B a b d v := fun g => Bool.eq_false_iff.mp (m.g.external g e.1.1) zv
  have o : ¬ Gate B a b d v := fun g => Bool.eq_false_iff.mp (e.1.2 _ g) (m.g.flip zv)
  refine ⟨⟨u,o,?_⟩,fun h => Bool.eq_false_iff.mp (m.missC k e) (h ▸ m.g.flip zv)⟩
  intro p pg
  cases pv : B p v
  · exact (out (m.adjacentRest k e ⟨u,o,p,pg,pv⟩ zv)).elim
  · rfl

theorem fixedAnchor (k : Rival B a b d x y) :
    ∃ s, Full B a b d s ∧ s ≠ c ∧ ∀ z, Brush B c a b d z → B s z = true := by
  have A := m.anchor
  have B0 : Full B a b d b :=
    ⟨fun u => u.2.1.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.2.1.2 h,
      fun _ e => (m.mask _ e).2.1⟩
  have n {i} (ci : B c i = true) : i ≠ c :=
    fun h => Bool.eq_false_iff.mp (m.g.loop c) (h ▸ ci)
  by_cases f : ∃ z, Brush B c a b d z ∧ B z a = true
  · obtain ⟨z,e,za⟩ := f
    refine ⟨a,A,n m.f.ca,?_⟩
    intro v h
    by_cases eq : z = v
    · exact m.g.flip (eq ▸ za)
    exact m.g.flip (m.sameAnchor k e.1 h.1 za (m.clique k e h eq))
  · refine ⟨b,B0,n m.f.cb,?_⟩
    intro z e
    exact m.g.flip ((m.singleLeaf k e).resolve_left (fun za => f ⟨z,e,za⟩))

#print axioms fixedAnchor
#print axioms adjacent
end Bright
end Wow199.Isle
