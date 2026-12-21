import ConflictBase
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive Zone
  | R | A | A0 | S | D | M | U | Fl | Fr | Bl | Br | Bm | B0
  deriving DecidableEq, Repr

def Zone.port : Zone → Bool
  | .S | .M | .D | .Fl | .Fr => true
  | _ => false

inductive Mark (B : V → V → Bool) (a b d c p q r t : V) : V → Zone → Prop where
  | remote {x : V} : Quiet B a b d x → Mark B a b d c p q r t x .R
  | z0 : Mark B a b d c p q r t a .A
  | z1 : Mark B a b d c p q r t b .Bl
  | z2 : Mark B a b d c p q r t d .Br
  | z3 : Mark B a b d c p q r t c .U
  | z4 : Mark B a b d c p q r t p .S
  | z5 : Mark B a b d c p q r t r .D
  | z6 {x : V} : Row B a b d c p q r t x .k0 → ¬ Gate B a b d x → Mark B a b d c p q r t x .A0
  | z7 {x : V} : Row B a b d c p q r t x .k1 → ¬ Gate B a b d x → Mark B a b d c p q r t x .B0
  | z8 {x : V} : Row B a b d c p q r t x .k2 → ¬ Gate B a b d x → Mark B a b d c p q r t x .A
  | z9 {x : V} : Row B a b d c p q r t x .k3 → ¬ Gate B a b d x → Mark B a b d c p q r t x .Bl
  | z10 {x : V} : Row B a b d c p q r t x .k4 → ¬ Gate B a b d x → Mark B a b d c p q r t x .Br
  | z11 {x : V} : Row B a b d c p q r t x .k5 → Gate B a b d x → Mark B a b d c p q r t x .S
  | z12 {x : V} : Row B a b d c p q r t x .k6 → ¬ Gate B a b d x → Mark B a b d c p q r t x .Bm
  | z13 {x : V} : Row B a b d c p q r t x .k7 → Gate B a b d x → Mark B a b d c p q r t x .D
  | z14 {x : V} : Row B a b d c p q r t x .k8 → ¬ Gate B a b d x → Mark B a b d c p q r t x .U
  | z15 {x : V} : Row B a b d c p q r t x .k9 → Gate B a b d x → Mark B a b d c p q r t x .D
  | z16 {x : V} : Row B a b d c p q r t x .k10 → ¬ Gate B a b d x → Mark B a b d c p q r t x .U
  | z17 {x : V} : Row B a b d c p q r t x .k11 → Gate B a b d x → Mark B a b d c p q r t x .Fl
  | z18 {x : V} : Row B a b d c p q r t x .k12 → Gate B a b d x → Mark B a b d c p q r t x .Fr
  | z19 {x : V} : Row B a b d c p q r t x .k13 → Gate B a b d x → Mark B a b d c p q r t x .M
  | z20 {x : V} : Row B a b d c p q r t x .k2 → Gate B a b d x → Mark B a b d c p q r t x .S
  | z21 {x : V} : Row B a b d c p q r t x .k6 → Gate B a b d x → Mark B a b d c p q r t x .D

structure Board (B : V → V → Bool) (a b d c p q r t : V) : Prop extends Opp B a b d c p q r t where
  one : ∀ u v, Entry B a b d u v → rankTwo B a b d u = false → Solo B a b d u
  either : Opposed B a b d ∨ (∀ u v, Entry B a b d u v → rankTwo B a b d u = true → v = t)

namespace Board
variable (m : Board B a b d c p q r t)
include m

theorem mark (x : V) : ∃ s, Mark B a b d c p q r t x s := by
  by_cases rem : Quiet B a b d x
  · exact ⟨_,.remote rem⟩
  by_cases na : x = a
  · subst x; exact ⟨_,.z0⟩
  by_cases nb : x = b
  · subst x; exact ⟨_,.z1⟩
  by_cases nd : x = d
  · subst x; exact ⟨_,.z2⟩
  by_cases nc : x = c
  · subst x; exact ⟨_,.z3⟩
  by_cases np : x = p
  · subst x; exact ⟨_,.z4⟩
  by_cases nr : x = r
  · subst x; exact ⟨_,.z5⟩
  have nq : x ≠ q := fun n => rem (n.symm ▸ m.i.1)
  have nt : x ≠ t := fun n => rem (n.symm ▸ m.j.1)
  have u := m.g.getHit rem (Ne.symm na) (Ne.symm nb) (Ne.symm nd)
  obtain ⟨s,h⟩ := m.extraRow (x:=x) ⟨na,nb,nd,nc,np,nq,nr,nt⟩ u
  have hasQ (k : B x q = true) : Gate B a b d x := ⟨q,m.i.1,u,k⟩
  have hasT (k : B x t = true) : Gate B a b d x := ⟨t,m.j.1,u,k⟩
  have off (k : B x c = false) : ¬ Gate B a b d x := by
    rintro ⟨i,e⟩; exact Bool.eq_false_iff.mp k (m.pos _ _ e)
  have lone (xa : B x a = false) (xb : B x b = false ∨ B x d = false) :
      ¬ Gate B a b d x := by
    rintro ⟨i,e⟩
    have k : rankTwo B a b d x = false := by rcases xb with g|g <;> simp [rankTwo,xa,g]
    exact Bool.eq_false_iff.mp xa (m.one _ _ e k).1
  have triple (xa : B x a = true) (xb : B x b = true) (xd : B x d = true) :
      ¬ Gate B a b d x := by
    rintro ⟨i,e⟩
    exact Bool.eq_false_iff.mp (m.g.misses m.f e.1 e.2.2 xa xb) xd
  cases s
  · exact ⟨_,.z6 h (off h.ec)⟩
  · exact ⟨_,.z7 h (off h.ec)⟩
  · by_cases g : Gate B a b d x
    · exact ⟨_,.z20 h g⟩
    · exact ⟨_,.z8 h g⟩
  · exact ⟨_,.z9 h (lone h.ea (.inr h.ed))⟩
  · exact ⟨_,.z10 h (lone h.ea (.inl h.eb))⟩
  · exact ⟨_,.z11 h (hasQ h.eq)⟩
  · by_cases g : Gate B a b d x
    · exact ⟨_,.z21 h g⟩
    · exact ⟨_,.z12 h g⟩
  · exact ⟨_,.z13 h (hasT h.et)⟩
  · exact ⟨_,.z14 h (off h.ec)⟩
  · exact ⟨_,.z15 h (hasT h.et)⟩
  · exact ⟨_,.z16 h (triple h.ea h.eb h.ed)⟩
  · exact ⟨_,.z17 h (hasT h.et)⟩
  · exact ⟨_,.z18 h (hasT h.et)⟩
  · exact ⟨_,.z19 h (hasQ h.eq)⟩

variable {s : Zone}
theorem quiet (h : Mark B a b d c p q r t x s) : Quiet B a b d x ↔ s = .R := by
  cases h with
  | remote k => exact iff_of_true k rfl
  | z0 => exact iff_of_false (m.starOut (x:=a) (by simp)).1 (by decide)
  | z1 => exact iff_of_false (m.starOut (x:=b) (by simp)).1 (by decide)
  | z2 => exact iff_of_false (m.starOut (x:=d) (by simp)).1 (by decide)
  | z3 => exact iff_of_false (m.starOut (x:=c) (by simp)).1 (by decide)
  | z4 => exact iff_of_false (m.g.bright m.i) (by decide)
  | z5 => exact iff_of_false (m.g.bright m.j) (by decide)
  | z6 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z7 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z8 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z9 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z10 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.2.2) (show B _ _ = true from k.ed)) (by decide)
  | z11 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z12 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z13 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z14 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z15 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z16 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z17 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z18 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z19 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)
  | z20 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.1.2) (show B _ _ = true from k.ea)) (by decide)
  | z21 k _ => exact iff_of_false (fun l => Bool.eq_false_iff.mp (m.g.flip l.2.1.2) (show B _ _ = true from k.eb)) (by decide)

theorem port (h : Mark B a b d c p q r t x s) : Gate B a b d x ↔ s.port = true := by
  cases h with
  | remote k =>
    apply iff_of_false _ (by decide)
    rintro ⟨_,e⟩; exact m.g.bright e k
  | z0 => exact iff_of_false (m.starOut (x:=a) (by simp)).2 (by decide)
  | z1 => exact iff_of_false (m.starOut (x:=b) (by simp)).2 (by decide)
  | z2 => exact iff_of_false (m.starOut (x:=d) (by simp)).2 (by decide)
  | z3 => exact iff_of_false (m.starOut (x:=c) (by simp)).2 (by decide)
  | z4 => exact iff_of_true ⟨q,m.i⟩ rfl
  | z5 => exact iff_of_true ⟨t,m.j⟩ rfl
  | z6 _ g => exact iff_of_false g (by decide)
  | z7 _ g => exact iff_of_false g (by decide)
  | z8 _ g => exact iff_of_false g (by decide)
  | z9 _ g => exact iff_of_false g (by decide)
  | z10 _ g => exact iff_of_false g (by decide)
  | z11 _ g => exact iff_of_true g rfl
  | z12 _ g => exact iff_of_false g (by decide)
  | z13 _ g => exact iff_of_true g rfl
  | z14 _ g => exact iff_of_false g (by decide)
  | z15 _ g => exact iff_of_true g rfl
  | z16 _ g => exact iff_of_false g (by decide)
  | z17 _ g => exact iff_of_true g rfl
  | z18 _ g => exact iff_of_true g rfl
  | z19 _ g => exact iff_of_true g rfl
  | z20 _ g => exact iff_of_true g rfl
  | z21 _ g => exact iff_of_true g rfl

#print axioms mark
end Board
end Wow199.Last
