import ClawTrim
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000


def rankTwo (B : V → V → Bool) (a b d p : V) : Bool :=
  (B p a && B p b) || (B p b && B p d) || (B p d && B p a)

theorem reflLeaves : EqualLeaves B a b d p p := fun _ _ => rfl
theorem revLeaves (h : EqualLeaves B a b d p w) : EqualLeaves B a b d w p :=
  fun _ hi => (h _ hi).symm
theorem transLeaves (h : EqualLeaves B a b d p w) (k : EqualLeaves B a b d w v) :
    EqualLeaves B a b d p v := fun _ hi => (h _ hi).trans (k _ hi)
theorem rankEq (h : EqualLeaves B a b d p w) : rankTwo B a b d p = rankTwo B a b d w := by
  unfold rankTwo
  rw [h a (by simp),h b (by simp),h d (by simp)]

private theorem maskRank (a b d x y z : Bool)
    (hit : a = true ∨ b = true ∨ d = true)
    (blank : x = false ∨ y = false ∨ z = false)
    (rank : ((a && b) || (b && d) || (d && a)) = ((x && y) || (y && z) || (z && x)))
    (ord : ((a = true → x = true) ∧ (b = true → y = true) ∧ (d = true → z = true)) ∨
            (a ≠ x ∧ b ≠ y ∧ d ≠ z)) :
    a = x ∧ b = y ∧ d = z := by
  revert hit blank rank ord
  cases a <;> cases b <;> cases d <;> cases x <;> cases y <;> cases z <;> decide

namespace Duo
variable (z0 : Duo B c a b d p q w t)
include z0

theorem ranks (h : rankTwo B a b d p = rankTwo B a b d w)
    (ord : Below B a b d p w ∨ Contrary B a b d p w) : EqualLeaves B a b d p w := by
  have none : B w a = false ∨ B w b = false ∨ B w d = false := by
    obtain ⟨i,hi,g⟩ := z0.swap.blank
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [g]
  have eq := maskRank _ _ _ _ _ _ z0.left.2.1 none h (by
    rcases ord with o|o
    · exact .inl ⟨o a (by simp),o b (by simp),o d (by simp)⟩
    · exact .inr ⟨o a (by simp),o b (by simp),o d (by simp)⟩)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> first | exact eq.1 | exact eq.2.1 | exact eq.2.2

theorem different (h : ¬ EqualLeaves B a b d p w) :
    B p c = true ∧ B w c = true ∧ rankTwo B a b d p ≠ rankTwo B a b d w := by
  rcases z0.law with ⟨_,col,ord,miss⟩|⟨_,k|k⟩
  · have pc : B p c = true := by
      cases r : B p c
      · exact (h (miss r)).elim
      · rfl
    refine ⟨pc,col.symm.trans pc,?_⟩
    intro e
    rcases ord with ord|ord
    · exact h (z0.ranks e (.inl ord))
    · exact h (revLeaves (z0.swap.ranks e.symm (.inl ord)))
  · exact (h k.2).elim
  · exact ⟨k.1,k.2.1,fun e => h (z0.ranks e (.inr k.2.2))⟩

#print axioms different
end Duo
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000



def OneMask (B : V → V → Bool) (a b d : V) :=
  ∀ p q w t, Entry B a b d p q → Entry B a b d w t → EqualLeaves B a b d p w

def Positive (B : V → V → Bool) (c a b d : V) :=
  ∀ p q, Entry B a b d p q → B p c = true

def Ranked (B : V → V → Bool) (a b d : V) :=
  ∀ p q w t, Entry B a b d p q → Entry B a b d w t →
    rankTwo B a b d p = rankTwo B a b d w → EqualLeaves B a b d p w

def OneException (B : V → V → Bool) (c a b d : V) :=
  ∃ q w t, Quiet B a b d q ∧ Entry B a b d w t ∧ ¬ Section B a b d q t ∧
    ∀ p i, Entry B a b d p i → ¬ Section B a b d q i →
      B p c = true ∧ EqualLeaves B a b d w p

def TwoRanks (B : V → V → Bool) (a b d : V) :=
  ∃ q t, Quiet B a b d q ∧ Quiet B a b d t ∧ ¬ Section B a b d q t ∧
    (∀ i, Quiet B a b d i → Section B a b d q i ∨ Section B a b d t i) ∧
    ∀ p i w j, Entry B a b d p i → Entry B a b d w j →
      Section B a b d q i → Section B a b d t j →
      rankTwo B a b d p ≠ rankTwo B a b d w

def MaskCases (B : V → V → Bool) (c a b d : V) :=
  OneMask B a b d ∨ OneException B c a b d ∨
  (Positive B c a b d ∧ (Ranked B a b d ∨ TwoRanks B a b d))

structure System (B : V → V → Bool) (c a b d r s : V) : Prop where
  g : Ground B
  f : Frame B c a b d r s

namespace System
variable (m : System B c a b d r s)
include m

theorem external (q : V) : ∃ w t, Entry B a b d w t ∧ ¬ Section B a b d q t := by
  have alt : ∃ t, Quiet B a b d t ∧ ¬ Section B a b d q t := by
    by_cases h : Section B a b d q r
    · exact ⟨s,m.f.second,fun z => m.f.diff (restricted_trans (restricted_rev m.g.sym h) z)⟩
    · exact ⟨r,m.f.first,h⟩
  obtain ⟨t,u,qt⟩ := alt
  obtain ⟨w,i,h,o,wi⟩ := m.g.port m.f.fork u
  exact ⟨w,i,⟨h.right_mem,o,wi⟩,fun e => qt (restricted_trans e (restricted_rev m.g.sym h))⟩

theorem off (e : Entry B a b d p q) (miss : B p c = false)
    (k : Entry B a b d w t) (diff : ¬ Section B a b d q t) : EqualLeaves B a b d p w := by
  have z : Duo B c a b d p q w t := ⟨m.g,m.f.fork,e,k,diff⟩
  exact Classical.byContradiction (fun h => Bool.eq_false_iff.mp miss (z.different h).1)

theorem negative (e : Entry B a b d p q) (miss : B p c = false) :
    OneMask B a b d ∨ OneException B c a b d := by
  by_cases alt : ∃ w t, Entry B a b d w t ∧ ¬ Section B a b d q t ∧ B w c = false
  · obtain ⟨w,t,h,dis,neg⟩ := alt
    have common (i j) (k : Entry B a b d i j) : EqualLeaves B a b d p i := by
      by_cases same : Section B a b d q j
      · have dif : ¬ Section B a b d t j :=
          fun u => dis (restricted_trans same (restricted_rev m.g.sym u))
        exact transLeaves (m.off e miss h dis) (m.off h neg k dif)
      · exact m.off e miss k same
    exact .inl (fun _ _ _ _ u v => transLeaves (revLeaves (common _ _ u)) (common _ _ v))
  · obtain ⟨w,t,h,dis⟩ := m.external q
    refine .inr ⟨q,w,t,e.1,h,dis,?_⟩
    intro i j k dj
    refine ⟨?_,transLeaves (revLeaves (m.off e miss h dis)) (m.off e miss k dj)⟩
    cases f : B i c
    · exact (alt ⟨i,j,k,dj,f⟩).elim
    · rfl

theorem conflict (e : Entry B a b d p q) (h : Entry B a b d w t)
    (rank : rankTwo B a b d p = rankTwo B a b d w) (ne : ¬ EqualLeaves B a b d p w) :
    Section B a b d q t ∧ ∀ x y, Entry B a b d x y → ¬ Section B a b d q y →
      rankTwo B a b d p ≠ rankTwo B a b d x := by
  have same : Section B a b d q t := by
    apply Classical.byContradiction
    intro d'
    exact ((show Duo B c a b d p q w t from ⟨m.g,m.f.fork,e,h,d'⟩).different ne).2.2 rank
  refine ⟨same,?_⟩
  intro x y xy qy rx
  have ty : ¬ Section B a b d t y := fun u => qy (restricted_trans same u)
  have k : Duo B c a b d p q x y := ⟨m.g,m.f.fork,e,xy,qy⟩
  have l : Duo B c a b d w t x y := ⟨m.g,m.f.fork,h,xy,ty⟩
  have eq : EqualLeaves B a b d p x :=
    Classical.byContradiction (fun o => (k.different o).2.2 rx)
  have eq' : EqualLeaves B a b d w x :=
    Classical.byContradiction (fun o => (l.different o).2.2 (rank.symm.trans rx))
  exact ne (transLeaves eq (revLeaves eq'))

#print axioms conflict
end System
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000



private theorem boolMatch {a b d : Bool} (x : a ≠ b) (y : a ≠ d) : b = d := by
  cases a <;> cases b <;> cases d <;> simp_all

namespace System
variable (m : System B c a b d r s)
include m

theorem positive (pos : Positive B c a b d) (fail : ¬ Ranked B a b d) :
    OneException B c a b d ∨ TwoRanks B a b d := by
  have witness : ∃ p q w t, Entry B a b d p q ∧ Entry B a b d w t ∧
      rankTwo B a b d p = rankTwo B a b d w ∧ ¬ EqualLeaves B a b d p w := by
    apply Classical.byContradiction
    intro k
    exact fail (fun p q w t e h o => Classical.byContradiction (fun b' => k ⟨p,q,w,t,e,h,o,b'⟩))
  obtain ⟨p,q,w,t,e,h,o,b'⟩ := witness
  have cut := (m.conflict e h o b').2
  obtain ⟨x,y,g,dif⟩ := m.external q
  by_cases v' : ∃ v u, Entry B a b d v u ∧ ¬ Section B a b d q u ∧ ¬ EqualLeaves B a b d x v
  · obtain ⟨v,u,k,du,ne⟩ := v'
    have cut' := (m.conflict g k (boolMatch (cut _ _ g dif) (cut _ _ k du)) ne).2
    right
    refine ⟨q,y,e.1,g.1,dif,?_,?_⟩
    · intro i ui
      by_cases qi : Section B a b d q i
      · exact .inl qi
      right
      apply Classical.byContradiction
      intro yi
      obtain ⟨j,l,il,mj,jl⟩ := m.g.port m.f.fork ui
      have entry : Entry B a b d j l := ⟨il.right_mem,mj,jl⟩
      have ql : ¬ Section B a b d q l :=
        fun z => qi (restricted_trans z (restricted_rev m.g.sym il))
      have yl : ¬ Section B a b d y l :=
        fun z => yi (restricted_trans z (restricted_rev m.g.sym il))
      exact cut' _ _ entry yl (boolMatch (cut _ _ g dif) (cut _ _ entry ql))
    · intro i j l n ij ln qj yn
      have yj : ¬ Section B a b d y j :=
        fun z => dif (restricted_trans qj (restricted_rev m.g.sym z))
      have qn : ¬ Section B a b d q n :=
        fun z => dif (restricted_trans z (restricted_rev m.g.sym yn))
      have xl := boolMatch (cut _ _ g dif) (cut _ _ ln qn)
      exact fun h => cut' _ _ ij yj (xl.trans h.symm)
  · exact .inl ⟨q,x,y,e.1,g,dif,fun v u k du =>
      ⟨pos _ _ k,Classical.byContradiction (fun ne => v' ⟨v,u,k,du,ne⟩)⟩⟩

theorem classify : MaskCases B c a b d := by
  by_cases h : ∃ p q, Entry B a b d p q ∧ B p c = false
  · obtain ⟨p,q,e,k⟩ := h
    rcases m.negative e k with u|u
    · exact .inl u
    · exact .inr (.inl u)
  have pos : Positive B c a b d := by
    intro p q e
    cases k : B p c
    · exact (h ⟨p,q,e,k⟩).elim
    · rfl
  by_cases eq : Ranked B a b d
  · exact .inr (.inr ⟨pos,.inl eq⟩)
  rcases m.positive pos eq with u|u
  · exact .inr (.inl u)
  · exact .inr (.inr ⟨pos,.inr u⟩)

#print axioms classify
end System
end Wow199.Isle
