import BrightDocks
import DockFinish
import Islands.Comparable
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


def Deep (B : V → V → Bool) (a b d x : V) :=
  Rest B a b d x ∧ ∀ i, ∃ q p, Entry B a b d p q ∧ i ≠ q ∧ B p x = false

def Near (B : V → V → Bool) (a b d x : V) :=
  ¬ Quiet B a b d x ∧ ¬ Gate B a b d x ∧
  ∃ i, ∀ p q, Entry B a b d p q → i ≠ q → B p x = true

def Many (B : V → V → Bool) (a b d : V) :=
  ∀ i j k : V, ∃ t, Quiet B a b d t ∧ i ≠ t ∧ j ≠ t ∧ k ≠ t

theorem awayNear : Deep B a b d x ↔ ¬ Quiet B a b d x ∧ ¬ Gate B a b d x ∧ ¬ Near B a b d x := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e.1,e.2.1,?_⟩
    rintro ⟨_,_,i,l⟩
    obtain ⟨q,p,k,n,f⟩ := h i
    exact Bool.eq_false_iff.mp f (l p q k n)
  · rintro ⟨u,v,h⟩
    have miss (i : V) : ∃ q p, Entry B a b d p q ∧ i ≠ q ∧ B p x = false := by
      by_contra z
      apply h
      refine ⟨u,v,i,?_⟩
      intro p q e n
      cases f : B p x
      · exact (z ⟨q,p,e,n,f⟩).elim
      · rfl
    obtain ⟨q,p,k,_,f⟩ := miss x
    exact ⟨⟨u,v,p,⟨q,k⟩,f⟩,miss⟩

namespace Docks
variable (m : Docks B c a b d)
include m

theorem compareFree (cross : Across B a b d)
    (e : Entry B a b d p q) (h : Entry B a b d w t) (ne : q ≠ t)
    (rx : Rest B a b d x) (ry : Rest B a b d y) (xy : B x y = false)
    (px : B p x = true) (py : B p y = false) (wx : B w x = false) (wy : B w y = true) :
    False := by
  have g := m.g
  have pair := m.pair e h ne
  have qx : q ≠ x := fun n => rx.1 (n ▸ e.1)
  have ty : t ≠ y := fun n => ry.1 (n ▸ h.1)
  exact Wow199.Multi.double g.sym g.loop g.free qx ty (cross e h ne) e.2.2 px pair.ft py
    pair.swap.ft wx h.2.2 wy (g.flip (g.external e.1 rx)) pair.far
    (g.flip (g.external e.1 ry)) (g.external h.1 rx) xy (g.flip (g.external h.1 ry))

theorem commonDeep [Fintype V] (cross : Across B a b d) :
    Common B a b d (Deep B a b d) := by
  classical
  intro x y z hx hy hz xy xz yz
  let L := (Finset.univ : Finset (V × V)).filter (fun r => Entry B a b d r.1 r.2)
  let W : Finset V := {x,y,z}
  let row := fun r : V × V => W.filter (fun v => B r.1 v = true)
  have ent (r : V × V) : r ∈ L ↔ Entry B a b d r.1 r.2 := by simp [L]
  have nz : L.Nonempty := by
    obtain ⟨p,q,e⟩ := m.hasGate
    exact ⟨(p,q),(ent _).mpr e⟩
  have good (v) (hv : v ∈ W) : Deep B a b d v := by
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have blank (v) (hv : v ∈ W) (w) (hw : w ∈ W) : B v w = false := by
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hv hw
    rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
      first | assumption | apply m.g.loop | apply m.g.flip; assumption
  have comp : ∀ i ∈ L, ∀ j ∈ L, i.2 ≠ j.2 → row i ⊆ row j ∨ row j ⊆ row i := by
    intro i hi j hj ij
    by_contra! fail
    obtain ⟨v,hv,nv⟩ := Finset.not_subset.mp fail.1
    obtain ⟨w,hw,nw⟩ := Finset.not_subset.mp fail.2
    obtain ⟨vw,iv⟩ := Finset.mem_filter.mp hv
    obtain ⟨ww,jw⟩ := Finset.mem_filter.mp hw
    exact m.compareFree cross ((ent i).mp hi) ((ent j).mp hj) ij (good _ vw).1 (good _ ww).1
      (blank v vw w ww) iv (Bool.eq_false_iff.mpr (fun h => nw (Finset.mem_filter.mpr ⟨ww,h⟩)))
      (Bool.eq_false_iff.mpr (fun h => nv (Finset.mem_filter.mpr ⟨vw,h⟩))) jw
  have miss : ∀ i ∈ L, ∀ v ∈ row i, ∃ j ∈ L, i.2 ≠ j.2 ∧ v ∉ row j := by
    intro i _ v hv
    obtain ⟨q,p,e,n,f⟩ := (good _ (Finset.mem_filter.mp hv).1).2 i.2
    exact ⟨(p,q),(ent _).mpr e,n,fun h => Bool.eq_false_iff.mp f (Finset.mem_filter.mp h).2⟩
  obtain ⟨i,hi,empty⟩ := Islands.commonMiss L nz Prod.snd row comp miss
  have no (v) (hv : v ∈ W) : B i.1 v = false := by
    apply Bool.eq_false_iff.mpr
    intro f
    have k : v ∈ row i := Finset.mem_filter.mpr ⟨hv,f⟩
    rw [empty] at k
    exact Finset.notMem_empty _ k
  exact ⟨i.1,⟨i.2,(ent i).mp hi⟩,no x (by simp [W]),no y (by simp [W]),no z (by simp [W])⟩

theorem nearBound (many : Many B a b d)
    (e : Near B a b d x) (h : Near B a b d y) (k : Near B a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  obtain ⟨i,ui⟩ := e.2.2
  obtain ⟨j,uj⟩ := h.2.2
  obtain ⟨l,ul⟩ := k.2.2
  obtain ⟨t,qt,it,jt,lt⟩ := many i j l
  obtain ⟨p,f⟩ := m.outgoing qt
  have off {v} (u : Near B a b d v) : Apart B v t :=
    ⟨fun s => u.1 (s.symm ▸ qt),Bool.eq_false_iff.mpr (fun r => u.2.1 ⟨t,m.g.offGate qt u.1 r⟩)⟩
  exact m.g.noStar ⟨xy,xz,off e,yz,off h,off k⟩ (ui p t f it) (uj p t f jt) (ul p t f lt) f.2.2

theorem transfer (cross : Across B a b d)
    (ne : Near B a b d x) (u : Entry B a b d p q) (px : B p x = false)
    (e : Near B a b d y) (xy : B x y = false)
    (k : Entry B a b d w t) (n : q ≠ t) : B w y = true := by
  obtain ⟨i,hi⟩ := ne.2.2
  have iq : i = q := Classical.byContradiction (fun h => Bool.eq_false_iff.mp px (hi _ _ u h))
  subst i
  cases wy : B w y
  case true => rfl
  obtain ⟨j,hj⟩ := e.2.2
  have jt : j = t := Classical.byContradiction (fun h => Bool.eq_false_iff.mp wy (hj _ _ k h))
  subst j
  exact (m.compareFree cross k u n.symm ⟨ne.1,ne.2.1,p,⟨q,u⟩,px⟩
    ⟨e.1,e.2.1,w,⟨t,k⟩,wy⟩ xy (hi _ _ k n) wy px (hj _ _ u n.symm)).elim

#print axioms commonDeep
#print axioms nearBound
end Docks
end Wow199.Isle
