import ConflictLinks
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Opp
variable (m : Opp B a b d c p q r t)
include m

theorem noSoloT (e : Entry B a b d x t) (h : Solo B a b d x) : False := by
  have off {i} (k : i ∈ [c,a,b,d]) : x ≠ i :=
    fun g => (m.starOut k).2 ⟨t,g ▸ e⟩
  have xp : x ≠ p := fun g => m.diff (m.distinct m.i (g ▸ e))
  have xr : x ≠ r := fun g => Bool.eq_false_iff.mp m.ra (g ▸ h.1)
  obtain ⟨i,l⟩ := m.extraRow (x:=x) ⟨off (by simp),off (by simp),off (by simp),
    off (by simp),xp,fun g => m.g.bright e (g.symm ▸ m.i.1),xr,
    fun g => m.g.bright e (g.symm ▸ m.j.1)⟩ e.2.1
  have cut : ∀ k : Kind, k.sa = true → k.sb = false → k.sd = false → k.st = true → False := by
    intro k; cases k <;> decide
  exact cut i (l.ea.symm.trans h.1) (l.eb.symm.trans h.2.1) (l.ed.symm.trans h.2.2)
    (l.et.symm.trans e.2.2)

/-- This test is independent of which complementary r was used. -/
theorem reanchor (n : ¬ Gate B a b d x) (xa : B x a = false) (xc : B x c = true)
    (h : B x b = true ∨ B x d = true) : B x r = true := by
  by_cases i : x = b
  · exact i.symm ▸ m.g.flip m.rb
  by_cases j : x = d
  · exact j.symm ▸ m.g.flip m.rd
  have l : Hits B a b d x := .inr h
  have xq : B x q = false := Bool.eq_false_iff.mpr (fun e => n ⟨q,m.i.1,l,e⟩)
  have xt : B x t = false := Bool.eq_false_iff.mpr (fun e => n ⟨t,m.j.1,l,e⟩)
  obtain ⟨s,f⟩ := m.extraRow (x:=x)
    ⟨fun k => h.elim (fun v => Bool.eq_false_iff.mp m.f.ab.2 (k ▸ v))
      (fun v => Bool.eq_false_iff.mp m.f.ad.2 (k ▸ v)),
     i,j,fun k => Bool.eq_false_iff.mp (m.g.loop c) (k ▸ xc),
     fun k => Bool.eq_false_iff.mp xa (k.symm ▸ m.h.1),
     fun k => Bool.eq_false_iff.mp (m.g.flip (m.g.silent m.f m.i.1)) (k ▸ xc),
     fun k => Bool.eq_false_iff.mp xt (k.symm ▸ m.j.2.2),
     fun k => Bool.eq_false_iff.mp (m.g.flip (m.g.silent m.f m.j.1)) (k ▸ xc)⟩ l
  have get : ∀ k : Kind, k.sa = false → k.sc = true → k.sq = false → k.st = false → k.sr = true := by
    intro k; cases k <;> decide
  exact f.er.trans (get s (f.ea.symm.trans xa) (f.ec.symm.trans xc)
    (f.eq.symm.trans xq) (f.et.symm.trans xt))
end Opp

def SideB (s : Zone) := s = .Bl ∨ s = .Br ∨ s = .Bm
def Switch (s : Zone) := s = .Fl ∨ s = .Fr

namespace Board
variable (m : Board B a b d c p q r t)
include m

theorem bdEntry (h : Mark B a b d c p q r t x .D) :
    ∃ i, Entry B a b d x i ∧ q ≠ i := by
  obtain ⟨i,e⟩ := (m.port h).mpr rfl
  exact ⟨i,e,fun n => Bool.eq_false_iff.mp (m.Dq h) (n.symm ▸ e.2.2)⟩

theorem Mentry (h : Mark B a b d c p q r t x .M) : Entry B a b d x q :=
  ⟨m.i.1,.inr (.inl (m.Mb h)),m.Mq h⟩

theorem Mlocal (h : Mark B a b d c p q r t x .M) (u : Mark B a b d c p q r t y .S)
    (e : Entry B a b d y v) : v = q := by
  by_contra diff
  have o : Opp B a b d c y v x q :=
    ⟨m.toDocks,m.pos,e,m.Mentry h,diff,⟨m.Sa u,m.Sb u,m.Sd u⟩,m.Ma h,m.Mb h,m.Md h⟩
  exact o.noSoloT m.i m.h

theorem Bcontact {s : Zone} (h : Mark B a b d c p q r t x s) (k : SideB s)
    (l : Mark B a b d c p q r t y .D) : B x y = true := by
  obtain ⟨i,e,n⟩ := m.bdEntry l
  have o : Opp B a b d c p q y i :=
    ⟨m.toDocks,m.pos,m.i,e,n,m.h,m.Da l,m.Db l,m.Dd l⟩
  rcases k with rfl|rfl|rfl
  · cases h with
    | z1 => exact m.g.flip (m.Db l)
    | z9 u v => exact o.reanchor v u.ea u.ec (.inl u.eb)
  · cases h with
    | z2 => exact m.g.flip (m.Dd l)
    | z10 u v => exact o.reanchor v u.ea u.ec (.inr u.ed)
  · cases h with
    | z12 u v => exact o.reanchor v u.ea u.ec (.inl u.eb)

theorem concentrated {s : Zone} (h : Mark B a b d c p q r t x s) (hx : Switch s)
    (e : Entry B a b d y i) (k : rankTwo B a b d y = true) : i = t := by
  rcases m.either with f|f
  · obtain ⟨v,l⟩ := (m.port h).mpr (by rcases hx with rfl|rfl <;> rfl)
    rcases hx with rfl|rfl
    · exact (Bool.eq_false_iff.mp (f x v l (by simp [rankTwo,m.Fla h,m.Flb h])).1 (m.Fla h)).elim
    · exact (Bool.eq_false_iff.mp (f x v l (by simp [rankTwo,m.Fra h,m.Frd h])).1 (m.Fra h)).elim
  · exact f _ _ e k

#print axioms Mlocal
#print axioms Bcontact
end Board
end Wow199.Last
