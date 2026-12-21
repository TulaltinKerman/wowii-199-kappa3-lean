import RivalPath
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


structure SplitPair (B : V → V → Bool) (c a b d : V) : Prop extends Docks B c a b d where
  base : ∃ p q, Entry B a b d p q ∧ B p c = false ∧ B p a = true ∧ B p b = true
  above : ∃ p q, Entry B a b d p q ∧ B p c = true

def HasMinus (B : V → V → Bool) (c a b d q : V) :=
  ∃ p, Entry B a b d p q ∧ B p c = false

def Side (B : V → V → Bool) (c a b d : V) (s : Bool) (q : V) :=
  Quiet B a b d q ∧ (if s then ¬ HasMinus B c a b d q else HasMinus B c a b d q)

def Col (B : V → V → Bool) (c a b d : V) (s : Bool) (p q : V) :=
  Side B c a b d s q ∧ Entry B a b d p q ∧ B p c = s

def Token (B : V → V → Bool) (c a b d : V) (s : Bool) (p : V) :=
  ∃ q, Col B c a b d s p q

def Land (B : V → V → Bool) (c a b d : V) (s : Bool) (p : V) :=
  Side B c a b d s p ∨ Token B c a b d s p

variable {o : Bool}

theorem Token.gate (h : Token B c a b d o p) : Gate B a b d p := by
  obtain ⟨q,_,e,_⟩ := h
  exact ⟨q,e⟩

theorem Side.exclusive (h : Side B c a b d false q) (k : Side B c a b d true q) : False :=
  k.2 h.2

namespace SplitPair
variable (m : SplitPair B c a b d)
include m

theorem fixed (i : Entry B a b d p q) (j : Entry B a b d w t) (n : q ≠ t)
    (pc : B p c = false) : EqualLeaves B a b d p w := by
  by_contra ne
  exact Bool.eq_false_iff.mp pc ((m.pair i j n).different ne).1

theorem below : ∃ p q, Entry B a b d p q ∧ B p c = false := by
  obtain ⟨p,q,e,k,_⟩ := m.base
  exact ⟨p,q,e,k⟩

theorem negMask (e : Entry B a b d p q) (pc : B p c = false) :
    B p a = true ∧ B p b = true ∧ B p d = false := by
  obtain ⟨r,t,j,rc,ra,rb⟩ := m.base
  have same : EqualLeaves B a b d p r := by
    by_cases n : q = t
    · subst t
      obtain ⟨u,h,l⟩ := m.other e.1
      obtain ⟨v,k⟩ := m.outgoing h
      exact transLeaves (m.fixed e k l pc) (revLeaves (m.fixed j k l rc))
    exact m.fixed e j n pc
  exact ⟨(same a (by simp)).trans ra,(same b (by simp)).trans rb,
    (same d (by simp)).trans (m.g.misses m.f j.1 j.2.2 ra rb)⟩

theorem outsideMask (e : Entry B a b d p q) (pc : B p c = false)
    (j : Entry B a b d r t) (n : q ≠ t) :
    B r a = true ∧ B r b = true ∧ B r d = false := by
  have h := revLeaves (m.fixed e j n pc)
  obtain ⟨pa,pb,pd⟩ := m.negMask e pc
  exact ⟨(h a (by simp)).trans pa,(h b (by simp)).trans pb,(h d (by simp)).trans pd⟩

/-- Even a positive port in the exceptional group cannot use the opposite leaf. -/
theorem noThird (k : Entry B a b d w s) : B w d = false := by
  obtain ⟨p,q,e,pc,pa,pb⟩ := m.base
  by_cases n : q = s
  case neg => exact (m.outsideMask e pc k n).2.2
  subst s
  obtain ⟨t,h,diff⟩ := m.other e.1
  obtain ⟨r,j⟩ := m.outgoing h
  have g := m.g
  have l := m.pair e j diff
  have f := m.pair k j diff
  obtain ⟨ra,rb,rd⟩ := m.outsideMask e pc j diff
  have pd := g.misses m.f e.1 e.2.2 pa pb
  apply Bool.eq_false_iff.mpr
  intro wd
  have wa : B w a = false := by
    have ne : ¬ EqualLeaves B a b d w r :=
      fun z => Bool.eq_false_iff.mp rd ((z d (by simp)).symm.trans wd)
    apply Bool.eq_false_iff.mpr
    intro u
    apply (f.different ne).2.2
    simp [rankTwo,wd,u,ra,rb]
  have wr : B w r = false := by
    rcases f.law with ⟨_,_,z|z,_⟩|z
    · exact (Bool.eq_false_iff.mp rd (z d (by simp) wd)).elim
    · exact (Bool.eq_false_iff.mp wa (z a (by simp) ra)).elim
    · exact z.1
  have pr : B p r = false := by
    rcases l.law with u|u
    · have rc : B r c = false := u.2.1.symm.trans pc
      have z := m.fixed j k diff.symm rc
      exact (Bool.eq_false_iff.mp rd ((z d (by simp)).trans wd)).elim
    · exact u.1
  cases wp : B w p
  · -- d-w-q-p-a-r
    exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip wd) e.1.2.2.2 (g.flip pd)
      (g.flip m.f.ad.2) (g.flip rd) k.2.2 wp wa wr (g.flip e.2.2) (g.flip e.1.1.2)
      (g.flip l.swap.ft) pa pr (g.flip ra)
  · -- d-w-p-a-r-t
    exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip wd) (g.flip pd) (g.flip m.f.ad.2)
      (g.flip rd) j.1.2.2.2 wp wa wr f.ft pa pr l.ft (g.flip ra) j.1.1.2 j.2.2

theorem mask (k : Col B c a b d o p q) :
    B p a = true ∧ B p b = true ∧ B p d = false := by
  cases o
  · exact m.negMask k.2.1 k.2.2
  obtain ⟨r,t,j,rc⟩ := m.below
  exact m.outsideMask j rc k.2.1 (fun e => (show Side B c a b d false t from ⟨j.1,⟨r,j,rc⟩⟩).exclusive
    (e.symm ▸ k.1))

theorem equalColor (i : Entry B a b d p q) (j : Entry B a b d w t) (n : q ≠ t)
    (same : B p c = B w c) : B p w = true := by
  rcases (m.pair i j n).law with h|⟨_,l|l⟩
  · exact h.1
  · exact (l.1 same).elim
  · exact (l.2.2 d (by simp) ((m.noThird i).trans (m.noThird j).symm)).elim

theorem opposite (i : Entry B a b d p q) (j : Entry B a b d w t) (n : q ≠ t)
    (pc : B p c = false) (wc : B w c = true) : B p w = false := by
  rcases (m.pair i j n).law with h|h
  · exact (Bool.eq_false_iff.mp pc (h.2.1.trans wc)).elim
  · exact h.1

/-- A group of both colors forces every other group to be wholly positive. -/
theorem singleMixed (e : Entry B a b d w t) (wc : B w c = true)
    (h : HasMinus B c a b d q) (n : q ≠ t) : ¬ HasMinus B c a b d t := by
  obtain ⟨p,i,pc⟩ := h
  rintro ⟨u,j,uc⟩
  have g := m.g
  have f := m.f
  have l := m.pair i j n
  have k := m.pair i e n
  have pw := m.opposite i e n pc wc
  have pu := m.equalColor i j n (pc.trans uc.symm)
  have pd := m.noThird i
  have ud := m.noThird j
  have wd := m.noThird e
  cases uw : B u w
  · -- p-u-t-w-c-d
    exact Wow199.Claw.chordless g.sym g.loop g.free pu l.ft pw pc pd j.2.2 uw uc ud
      (g.flip e.2.2) (g.flip (g.silent f j.1)) (g.flip j.1.2.2.2) wc wd f.cd
  · -- q-p-u-w-c-d
    exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip i.2.2) (g.flip l.swap.ft)
      (g.flip k.swap.ft) (g.flip (g.silent f i.1)) (g.flip i.1.2.2.2) pu pw pc pd uw uc ud wc wd f.cd

theorem bothSides (s : Bool) : ∃ q, Side B c a b d s q := by
  obtain ⟨p,q,e,pc⟩ := m.below
  have ph : HasMinus B c a b d q := ⟨p,e,pc⟩
  cases s
  · exact ⟨q,e.1,ph⟩
  obtain ⟨w,t,k,wc⟩ := m.above
  by_cases n : q = t
  · subst t
    obtain ⟨j,h,diff⟩ := m.other e.1
    exact ⟨j,h,fun l => m.singleMixed k wc l diff.symm ph⟩
  · exact ⟨t,k.1,m.singleMixed k wc ph n⟩

omit m in theorem allPositive (h : Side B c a b d true q) (i : Entry B a b d p q) : B p c = true := by
  cases pc : B p c
  · exact (show False from (show ¬ HasMinus B c a b d q from h.2) ⟨p,i,pc⟩).elim
  · rfl

theorem findToken (h : Side B c a b d o q) : ∃ p, Col B c a b d o p q := by
  cases o
  · obtain ⟨p,e,n⟩ := (show HasMinus B c a b d q from h.2)
    exact ⟨p,h,e,n⟩
  obtain ⟨p,e⟩ := m.outgoing h.1
  exact ⟨p,h,e,allPositive h e⟩

theorem token (s : Bool) : ∃ p, Token B c a b d s p := by
  obtain ⟨q,h⟩ := m.bothSides s
  obtain ⟨p,t⟩ := m.findToken h
  exact ⟨p,q,t⟩

theorem small (e : Col B c a b d o x q) (k : Col B c a b d o y q)
    (h : Col B c a b d o z q) (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  cases o
  · have off {v} (i : Col B c a b d false v q) : Apart B v c :=
      ⟨fun n => by have r := i.2.1.2.2; rw [n,m.g.silent m.f i.1.1] at r; contradiction,i.2.2⟩
    have hit {v} (i : Col B c a b d false v q) := m.g.flip (m.mask i).1
    exact m.g.noStar ⟨xy,xz,off e,yz,off k,off h⟩ (hit e) (hit k) (hit h) (m.g.flip m.f.ca)
  · have off {v} (i : Col B c a b d true v q) : Apart B v d :=
      ⟨fun n => by have r := i.2.1.2.2; rw [n,i.1.1.2.2.2] at r; contradiction,
        (m.mask i).2.2⟩
    exact m.g.noStar ⟨xy,xz,off e,yz,off k,off h⟩
      (m.g.flip e.2.2) (m.g.flip k.2.2) (m.g.flip h.2.2) m.f.cd

theorem disjoint (e : Land B c a b d false v) (f : Land B c a b d true v) : False := by
  rcases e with e|⟨q,_,i,l⟩ <;> rcases f with f|⟨t,_,j,k⟩
  · exact e.exclusive f
  · exact m.g.bright j e.1
  · exact m.g.bright i f.1
  · exact Bool.eq_false_iff.mp l k

#print axioms singleMixed
#print axioms bothSides
end SplitPair
end Wow199.Isle
