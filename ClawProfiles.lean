import SoloChoice
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000


/-- All doubletons are complementary to the unique singleton mask. -/
def Opposed (B : V → V → Bool) (a b d : V) :=
  ∀ r t, Entry B a b d r t → rankTwo B a b d r = true →
    B r a = false ∧ B r b = true ∧ B r d = true

/-- At least two distinct doubletons, all in the one specified group. -/
def Concentrated (B : V → V → Bool) (a b d t : V) :=
  (∀ r s, Entry B a b d r s → rankTwo B a b d r = true → s = t) ∧
  ∃ r w, Entry B a b d r t ∧ Entry B a b d w t ∧ rankTwo B a b d r = true ∧
    rankTwo B a b d w = true ∧ ¬ EqualLeaves B a b d r w

def Profile (B : V → V → Bool) (a b d : V) :=
  (∀ p q, Entry B a b d p q → rankTwo B a b d p = false → Solo B a b d p) ∧
  ∃ p q r t, Entry B a b d p q ∧ Solo B a b d p ∧ Entry B a b d r t ∧
    rankTwo B a b d r = true ∧ q ≠ t ∧
    (Opposed B a b d ∨ Concentrated B a b d t)

def ResidualMasks (B : V → V → Bool) (c a b d : V) :=
  Positive B c a b d ∧ SpanningMasks B a b d ∧ ¬ OneMask B a b d ∧
    (Profile B a b d ∨ Profile B b d a ∨ Profile B d a b)

theorem turnAll (h : SpanningMasks B a b d) : SpanningMasks B b d a := by
  intro x l
  obtain ⟨p,e,px⟩ := h x (by simp at l ⊢;tauto)
  exact ⟨p,turnG e,px⟩

theorem turnRank (h : rankTwo B a b d r = true) : rankTwo B b d a r = true := by
  unfold rankTwo at *
  cases ra : B r a <;> cases rb : B r b <;> cases rd : B r d <;> simp_all

namespace Docks
variable (m : Docks B c a b d)
include m

theorem normalized (all : SpanningMasks B a b d) (i : Entry B a b d p q) (h : Solo B a b d p)
    (j : Entry B a b d r t) (high : rankTwo B a b d r = true) (n : q ≠ t) :
    Profile B a b d := by
  have singles (u v) (e : Entry B a b d u v) (l : rankTwo B a b d u = false) : Solo B a b d u := by
    rcases rankLow e l with s|s|s
    · exact s
    · exact (m.soloUnique all i e h s).elim
    · exact (m.spin.spin.soloUnique (turnAll (turnAll all)) (turn (turn e)) (turn (turn i)) s h).elim
  refine ⟨singles,p,q,r,t,i,h,j,high,n,?_⟩
  have compare {x y v w} (e : Entry B a b d x y) (ex : rankTwo B a b d x = true)
      (f : Entry B a b d v w) (fv : rankTwo B a b d v = true)
      (l : ¬ EqualLeaves B a b d x v) : y = w :=
    Classical.byContradiction (fun z => ((m.pair e f z).different l).2.2 (ex.trans fv.symm))
  by_cases diff : ∃ x y, Entry B a b d x y ∧ rankTwo B a b d x = true ∧ ¬ EqualLeaves B a b d r x
  · obtain ⟨x,y,e,ex,l⟩ := diff
    obtain rfl := compare j high e ex l
    refine .inr ⟨?_,r,x,j,e,high,ex,l⟩
    intro v w f fv
    by_cases same : EqualLeaves B a b d v r
    · exact compare f fv e ex (fun k => l (transLeaves (revLeaves same) k))
    exact compare f fv j high same
  left
  have eq {x y} (e : Entry B a b d x y) (ex : rankTwo B a b d x = true) : EqualLeaves B a b d r x :=
    Classical.byContradiction (fun l => diff ⟨x,y,e,ex,l⟩)
  obtain ⟨x,⟨y,e⟩,xb⟩ := all b (by simp)
  obtain ⟨v,⟨w,f⟩,vd⟩ := all d (by simp)
  have rb : B r b = true := by
    cases k : rankTwo B a b d x
    · exact (Bool.eq_false_iff.mp (singles _ _ e k).2.1 xb).elim
    · exact (eq e k b (by simp)).trans xb
  have rd : B r d = true := by
    cases k : rankTwo B a b d v
    · exact (Bool.eq_false_iff.mp (singles _ _ f k).2.2 vd).elim
    · exact (eq f k d (by simp)).trans vd
  have ra := m.g.misses (m.g.spin m.f) (rotateQ j.1) j.2.2 rb rd
  intro z u k l
  have same := revLeaves (eq k l)
  exact ⟨(same a (by simp)).trans ra,(same b (by simp)).trans rb,(same d (by simp)).trans rd⟩

theorem profiles (all : SpanningMasks B a b d) (one : ¬ OneMask B a b d) :
    Profile B a b d ∨ Profile B b d a ∨ Profile B d a b := by
  have diff : ∃ p q w t, Entry B a b d p q ∧ Entry B a b d w t ∧
      q ≠ t ∧ rankTwo B a b d p ≠ rankTwo B a b d w := by
    by_contra n
    exact one (m.sameRank (fun p q w t e h k =>
      Classical.byContradiction (fun l => n ⟨p,q,w,t,e,h,k,l⟩)))
  obtain ⟨p,q,r,t,i,j,n,l⟩ := diff
  have norm {x y v w} (e : Entry B a b d x y) (f : Entry B a b d v w)
      (k : rankTwo B a b d x = false) (z : rankTwo B a b d v = true) (u : y ≠ w) :
      Profile B a b d ∨ Profile B b d a ∨ Profile B d a b := by
    rcases rankLow e k with s|s|s
    · exact .inl (m.normalized all e s f z u)
    · exact .inr (.inl (m.spin.normalized (turnAll all) (turn e) s (turn f) (turnRank z) u))
    · exact .inr (.inr (m.spin.spin.normalized (turnAll (turnAll all)) (turn (turn e))
        s (turn (turn f)) (turnRank (turnRank z)) u))
  cases kp : rankTwo B a b d p <;> cases kr : rankTwo B a b d r
  · exact (l (kp.trans kr.symm)).elim
  · exact norm i j kp kr n
  · exact norm j i kr kp (Ne.symm n)
  · exact (l (kp.trans kr.symm)).elim

#print axioms profiles
end Docks
end Wow199.Isle
