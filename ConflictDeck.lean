import ConflictPivot
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

structure Deck (B : V → V → Bool) (a b d c p q r t : V) extends Board B a b d c p q r t where
  Z : V → Zone
  tag : ∀ x, Mark B a b d c p q r t x (Z x)

namespace Deck
variable (m : Deck B a b d c p q r t)

def lhs (u : V) := ∃ x, Entry B a b d x u ∧ m.Z x = .S
def rhs (u : V) := m.Z u = .R ∧ ¬ m.lhs u
def tog := ∃ x, Switch (m.Z x)
def mixed := ∃ x, m.Z x = .M

theorem byTag {s : Zone} (h : m.Z x = s) : Mark B a b d c p q r t x s := h ▸ m.tag x
theorem qq (u) : Quiet B a b d u ↔ m.Z u = .R := m.quiet (m.tag u)
theorem pp (u) : Gate B a b d u ↔ m.Z u = .S ∨ m.Z u = .M ∨ m.Z u = .D ∨ Switch (m.Z u) := by
  rw [m.port (m.tag u)]
  unfold Switch
  cases m.Z u <;> decide

theorem marks : m.Z a = .A ∧ m.Z b = .Bl ∧ m.Z d = .Br ∧ m.Z c = .U ∧
    m.Z p = .S ∧ m.Z r = .D ∧ m.Z q = .R ∧ m.Z t = .R :=
  ⟨m.ata (m.tag a) rfl,m.atb (m.tag b) rfl,m.atd (m.tag d) rfl,m.atc (m.tag c) rfl,
    m.atp (m.tag p) rfl,m.atr (m.tag r) rfl,(m.qq _).mp m.i.1,(m.qq _).mp m.j.1⟩

theorem here : m.lhs q := ⟨p,m.i,m.atp (m.tag p) rfl⟩

theorem notLeft (e : Entry B a b d x u) (h : m.Z x = .D) : m.rhs u := by
  have k := m.byTag h
  have n : q ≠ u := fun g => Bool.eq_false_iff.mp (m.Dq k) (g.symm ▸ e.2.2)
  have o : Opp B a b d c p q x u := ⟨m.toDocks,m.pos,m.i,e,n,m.h,m.Da k,m.Db k,m.Dd k⟩
  refine ⟨(m.qq _).mp e.1,?_⟩
  rintro ⟨v,j,z⟩
  have l := m.byTag z
  exact o.noSoloT j ⟨m.Sa l,m.Sb l,m.Sd l⟩

theorem there : m.rhs t := m.notLeft m.j (m.atr (m.tag r) rfl)

theorem onSwitch (h : Switch (m.Z x)) : Entry B a b d x t := by
  rcases h with l|l
  · exact ⟨m.j.1,.inl (m.Fla (m.byTag l)),m.Flt (m.byTag l)⟩
  · exact ⟨m.j.1,.inl (m.Fra (m.byTag l)),m.Frt (m.byTag l)⟩

theorem leftQ (mix : m.mixed) (h : m.lhs u) : u = q := by
  obtain ⟨v,g⟩ := mix
  obtain ⟨x,e,k⟩ := h
  exact m.Mlocal (m.byTag g) (m.byTag k) e

theorem rightD (f : m.rhs u) : ∃ x, Entry B a b d x u ∧ m.Z x = .D := by
  by_cases n : u = t
  · subst u; exact ⟨r,m.j,m.atr (m.tag r) rfl⟩
  obtain ⟨x,e⟩ := m.outgoing ((m.qq _).mpr f.1)
  rcases (m.pp _).mp ⟨u,e⟩ with k|k|k|k
  · exact (f.2 ⟨x,e,k⟩).elim
  · have z := m.distinct e (m.Mentry (m.byTag k))
    exact (f.2 (z.symm ▸ m.here)).elim
  · exact ⟨x,e,k⟩
  · exact (n (m.distinct e (m.onSwitch k))).elim

theorem rightT (on : m.tog) (h : m.rhs u) : u = t := by
  obtain ⟨v,l⟩ := on
  obtain ⟨x,e,k⟩ := m.rightD h
  exact m.concentrated (m.tag v) l e (by simp [rankTwo,m.Db (m.byTag k),m.Dd (m.byTag k)])

theorem leftIff (no : ¬ m.mixed) (e : Entry B a b d x u) : m.lhs u ↔ m.Z x = .S := by
  refine ⟨fun h => ?_,fun k => ⟨x,e,k⟩⟩
  rcases (m.pp _).mp ⟨u,e⟩ with k|k|k|k
  · exact k
  · exact (no ⟨x,k⟩).elim
  · exact ((m.notLeft e k).2 h).elim
  · exact (m.there.2 (m.distinct e (m.onSwitch k) ▸ h)).elim

theorem rightOnly (h : m.rhs u) (e : Entry B a b d x u) : m.Z x = .D ∨ Switch (m.Z x) := by
  rcases (m.pp _).mp ⟨u,e⟩ with k|k|k|k
  · exact (h.2 ⟨x,e,k⟩).elim
  · have z := m.distinct e (m.Mentry (m.byTag k))
    exact (h.2 (z.symm ▸ m.here)).elim
  · exact .inl k
  · exact .inr k

theorem rightSize (h : m.rhs u) (off : u ≠ t ∨ ¬ m.tog) (e : Entry B a b d x u) : m.Z x = .D := by
  rcases m.rightOnly h e with k|k
  · exact k
  · exact (off.elim (fun n => n (m.distinct e (m.onSwitch k))) (fun n => n ⟨x,k⟩)).elim

theorem noA0 (h : m.mixed) (k : m.Z x = .A0) : False := by
  obtain ⟨y,l⟩ := h
  exact m.noA0M (m.byTag k) (m.byTag l) (by grind)

theorem onlyB (h : m.tog) (x : V) : m.Z x ≠ .B0 ∧ m.Z x ≠ .M ∧ m.Z x ≠ .Bm := by
  obtain ⟨y,l|l⟩ := h
  · have u := m.byTag l
    exact ⟨fun k => m.noFlB0 u (m.byTag k) (by grind),fun k => m.noFlM u (m.byTag k) (by grind),
      fun k => m.noFlBm u (m.byTag k) (by grind)⟩
  · have u := m.byTag l
    exact ⟨fun k => m.noFrB0 u (m.byTag k) (by grind),fun k => m.noFrM u (m.byTag k) (by grind),
      fun k => m.noFrBm u (m.byTag k) (by grind)⟩

#print axioms rightT
#print axioms rightOnly
end Deck
end Wow199.Last
