import ClawIsles
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000


structure Pivot (B : V → V → Bool) (c a b d p q r t : V) : Prop where
  g : Ground B
  f : Fork B c a b d
  e : Tail B a b d p q r
  m : Aligned B c a b d p
  other : Quiet B a b d t
  diff : ¬ Section B a b d q t

namespace Pivot
variable (l : Pivot B c a b d p q r t)
include l

theorem fresh : Fork B p a b q :=
  ⟨l.m.1,l.m.2.1,l.e.1.2.2,l.f.ab,l.e.1.1.1,l.e.1.1.2.1⟩

theorem enters : Quiet B a b q d := ⟨l.f.ad,l.f.bd,l.g.rev l.e.1.1.2.2⟩

theorem survives : Quiet B a b q t :=
  ⟨l.other.1,l.other.2.1,fun h => by subst t; exact l.diff (.refl _ l.e.1.1),
    l.g.apart l.e.1.1 l.other l.diff⟩

theorem onlyD (u : Quiet B a b d x) (h : B y x = true) (yd : B y d = true)
    (ya : B y a = false) (yb : B y b = false) : B y q = true := by
  have e : Entry B a b d y x := ⟨u,.inr (.inr yd),h⟩
  by_cases link : Section B a b d q x
  · have force (z : V) (w : Section B a b d x z) : B y z = true := by
      induction w with
      | refl => exact h
      | @step i j hi hj ij ih =>
        cases yj : B y j
        · have tt : Tail B a b d y i j :=
            ⟨⟨hi.right_mem,e.2.1,ih⟩,hj,ij,yj⟩
          exact False.elim (Bool.eq_false_iff.mp yb
            (l.g.atTail (l.g.spin (l.g.spin l.f)) (tailTurn (tailTurn tt)) yd ya).2)
        · rfl
    exact force q (restricted_rev l.g.sym link)
  · exact False.elim (Bool.eq_false_iff.mp ya
      (l.g.alignedCross l.f l.e e link l.m).2.1)

theorem closed (u : Quiet B a b d x) (h : Quiet B a b q y) (xy : B x y = true) :
    Quiet B a b d y := by
  have n : d ≠ y := fun e => by subst y; exact Bool.eq_false_iff.mp u.2.2.2 (l.g.flip xy)
  refine ⟨h.1,h.2.1,n,Bool.eq_false_iff.mpr ?_⟩
  intro dy
  exact Bool.eq_false_iff.mp h.2.2.2 (l.g.flip
    (l.onlyD u (l.g.flip xy) (l.g.flip dy) (l.g.flip h.1.2) (l.g.flip h.2.1.2)))

theorem track (u : Quiet B a b d x) (h : Section B a b q x y) :
    Section B a b d x y := by
  induction h with
  | refl => exact .refl _ u
  | step _ hy xy ih => exact .step ih (l.closed ih.right_mem hy xy) xy

theorem retain : ¬ Section B a b q t d :=
  fun h => (l.track l.other h).right_mem.2.2.1 rfl

theorem farPort : ∃ w z, Section B a b q t z ∧ Entry B a b q w z ∧ Aligned B p a b q w := by
  obtain ⟨w,z,link,h,e⟩ := l.g.port l.f l.other
  have diff : ¬ Section B a b d q z := fun u => l.diff (restricted_trans u (restricted_rev l.g.sym link))
  have lift (y : V) (ty : Section B a b d t y) : Section B a b q t y := by
    induction ty with
    | refl => exact .refl _ l.survives
    | @step i j ti hj ij ih =>
      have dis : ¬ Section B a b d q j :=
        fun u => l.diff (restricted_trans u (restricted_rev l.g.sym (.step ti hj ij)))
      have ne : q ≠ j := fun eq => by subst j; exact dis (.refl _ l.e.1.1)
      exact .step ih ⟨hj.1,hj.2.1,ne,l.g.apart l.e.1.1 hj dis⟩ ij
  have entry : Entry B a b d w z := ⟨link.right_mem,h,e⟩
  obtain ⟨pw,wa,wb,_⟩ := l.g.alignedCross l.f l.e entry diff l.m
  have wq := l.g.privateEdge l.f entry l.e.1.1 (l.g.sep diff)
  have k := lift z link
  exact ⟨w,z,k,⟨k.right_mem,.inl wa,e⟩,wa,wb,l.g.flip pw,wq⟩

#print axioms farPort
end Pivot
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000


namespace Pivot
variable (l : Pivot B c a b d p q r t)
include l

theorem shrink (h : Tail B a b q v x y) : Quiet B a b d x := by
  apply Classical.byContradiction
  intro hx
  have hy : ¬ Quiet B a b d y := fun u => hx (l.closed u h.1.1 (l.g.flip h.2.2.1))
  obtain ⟨w,z,tz,wz,wa,wb,wp,wq⟩ := l.farPort
  have dis : ¬ Section B a b q x z :=
    fun e => hx (l.track l.other (restricted_trans tz (restricted_rev l.g.sym e))).right_mem
  have align : Aligned B p a b q v := by
    rcases (l.g.coherent l.fresh h wz dis).2 with h|h|h
    · exact h.1
    · exact False.elim (Bool.eq_false_iff.mp wq h.2.2.1)
    · exact False.elim (Bool.eq_false_iff.mp wq h.2.1)
  obtain ⟨va,vb,vp,vq⟩ := align
  have rx : B r x = false :=
    Bool.eq_false_iff.mpr (fun e => hx (l.closed l.e.2.1 h.1.1 e))
  have ry : B r y = false :=
    Bool.eq_false_iff.mpr (fun e => hy (l.closed l.e.2.1 h.2.1 e))
  have ne : r ≠ x := fun e => hx (e ▸ l.e.2.1)
  have vr : B v r = false := Bool.eq_false_iff.mpr (fun u => Bool.eq_false_iff.mp rx
    (l.g.joinFour l.f.ab l.e.2.1.1 h.1.1.1 l.e.2.1.2.1 h.1.1.2.1 va vb u h.1.2.2 ne))
  exact Wow199.Claw.chordless l.g.sym l.g.loop l.g.free (l.g.flip l.e.2.2.1)
    (l.g.flip l.e.2.2.2) (l.g.flip vr) rx ry (l.g.flip l.e.1.2.2) (l.g.flip vq)
    h.1.1.2.2.2 h.2.1.2.2.2 (l.g.flip vp) (l.g.silent l.fresh h.1.1)
    (l.g.silent l.fresh h.2.1) h.1.2.2 h.2.2.2 h.2.2.1

theorem smaller (h : Tail B a b q v x y) (xz : Section B a b q x z) :
    Section B a b d q z ∧ q ≠ z := by
  have u := l.shrink h
  have hits : Hits B a b d v := by
    rcases l.g.tailForm l.fresh h with e|e|e
    · exact .inl e.1
    · exact .inr (.inl e.1)
    · exact .inl e.2.1
  have old : Tail B a b d v x y :=
    ⟨⟨u,hits,h.1.2.2⟩,l.closed u h.2.1 h.2.2.1,h.2.2⟩
  exact ⟨restricted_trans (l.g.uniqueTail l.f l.e old) (l.track u xz),xz.right_mem.2.2.1⟩

#print axioms smaller
end Pivot
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000



def Carry (B : V → V → Bool) (a b d : V) (C : List V) : Prop :=
  ∀ p q r, Tail B a b d p q r → ∀ z, Section B a b d q z → z ∈ C

def Clean (B : V → V → Bool) :=
  ∃ c a b d r s, Frame B c a b d r s ∧ ∀ v, Quiet B a b d v → Regular B a b d v

variable {C : List V}

theorem rotateC (h : Carry B a b d C) : Carry B b d a C :=
  fun _ _ _ e _ u => h _ _ _ (tailTurn (tailTurn e)) _ (rotateR (rotateR u))

namespace Ground
variable (g : Ground B)
include g

theorem pivotExists (f : Fork B c a b d) (ur : Quiet B a b d r) (us : Quiet B a b d s)
    (diff : ¬ Section B a b d r s) (cover : Carry B a b d C)
    (non : ¬ Clean B) :
    ∃ c a b d p q r t, Pivot B c a b d p q r t ∧ Carry B a b d C := by
  have tt : ∃ p q y, Tail B a b d p q y := by
    apply Classical.byContradiction
    intro h
    exact non ⟨c,a,b,d,r,s,g.framing f ur us diff,
      fun _ u => g.regular f u (fun i j k _ e => h ⟨i,j,k,e⟩)⟩
  obtain ⟨p,q,y,e⟩ := tt
  have alt : ∃ t, Quiet B a b d t ∧ ¬ Section B a b d q t := by
    by_cases h : Section B a b d q r
    · exact ⟨s,us,fun z => diff (restricted_trans (restricted_rev g.sym h) z)⟩
    · exact ⟨r,ur,h⟩
  obtain ⟨t,u,dis⟩ := alt
  rcases g.tailForm f e with m|m|m
  · exact ⟨c,a,b,d,p,q,y,t,⟨g,f,e,m,u,dis⟩,cover⟩
  · exact ⟨c,b,d,a,p,q,y,t,⟨g,g.spin f,tailTurn e,m,rotateQ u,rotateN dis⟩,rotateC cover⟩
  · exact ⟨c,d,a,b,p,q,y,t,⟨g,g.spin (g.spin f),tailTurn (tailTurn e),m,
      rotateQ (rotateQ u),rotateN (rotateN dis)⟩,rotateC (rotateC cover)⟩

theorem descent (n : Nat) (f : Fork B c a b d) (ur : Quiet B a b d r) (us : Quiet B a b d s)
    (diff : ¬ Section B a b d r s) (cover : Carry B a b d C) (size : C.length ≤ n) :
    Clean B := by
  classical
  apply Classical.byContradiction
  intro non
  induction n generalizing c a b d r s C with
  | zero =>
    obtain ⟨_,_,_,_,_,q,_,_,l,h⟩ := g.pivotExists f ur us diff cover non
    have mem := h _ _ _ l.e _ (.refl _ l.e.1.1)
    have le := List.length_pos_of_mem mem
    omega
  | succ n ih =>
    obtain ⟨c',a',b',d',p,q,r',t,l,h⟩ := g.pivotExists f ur us diff cover non
    have mem := h _ _ _ l.e _ (.refl _ l.e.1.1)
    apply ih l.fresh l.survives l.enters l.retain (C := C.erase q)
    · intro v x y k z xz
      obtain ⟨old,nz⟩ := l.smaller k xz
      exact (List.mem_erase_of_ne nz.symm).mpr (h _ _ _ l.e _ old)
    · rw [List.length_erase_of_mem mem]
      omega

theorem clean (enum : List V) (all : ∀ x, x ∈ enum) (sep : Separated B) : Clean B := by
  obtain ⟨c,a,b,d,r,s,f,u,v,h⟩ := sep
  exact g.descent enum.length f u v h (C := enum) (fun _ _ _ _ z _ => all z) (Nat.le_refl _)

#print axioms clean
end Ground
end Wow199.Isle
