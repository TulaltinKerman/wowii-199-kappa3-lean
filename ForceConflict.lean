import SweepPath
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def ConflictAt (B : V → V → Bool) (a b d : V) :=
  ∃ p q r t, Entry B a b d p q ∧ Entry B a b d r t ∧
    ¬ Section B a b d q t ∧ Solo B a b d p ∧
    B r a = false ∧ B r b = true ∧ B r d = true ∧ B p r = false

def ConflictPair (B : V → V → Bool) (a b d : V) :=
  ConflictAt B a b d ∨ ConflictAt B b d a ∨ ConflictAt B d a b

def Obstruction (B : V → V → Bool) (c a b d : V) :=
  Positive B c a b d ∧ SpanningMasks B a b d ∧ ¬ OneMask B a b d ∧
    ((Profile B a b d ∧ ConflictAt B a b d) ∨
      (Profile B b d a ∧ ConflictAt B b d a) ∨ (Profile B d a b ∧ ConflictAt B d a b))

theorem Obstruction.conflict (h : Obstruction B c a b d) : ConflictPair B a b d :=
  h.2.2.2.imp And.right (fun e => e.imp And.right And.right)

namespace Docks
variable [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
include m

theorem forcedPair (pos : Positive (adjBool G) c a b d)
    (all : SpanningMasks (adjBool G) a b d) (pro : Profile (adjBool G) a b d)
    (bad : ¬ Traceable G) : ConflictAt (adjBool G) a b d := by
  let B := adjBool G
  obtain ⟨low,p,q,r,t,i,h,j,high,n,types⟩ := pro
  have opp {w} (e : Entry B a b d w t) (wa : B w a = false)
      (wb : B w b = true) (wd : B w d = true) : ConflictAt B a b d := by
    refine ⟨p,q,w,t,i,e,fun l => n (m.same l),h,wa,wb,wd,?_⟩
    rcases (m.pair i e n).law with ⟨_,_,ord|ord,_⟩|f
    · exact (Bool.eq_false_iff.mp wa (ord a (by simp) h.1)).elim
    · exact (Bool.eq_false_iff.mp h.2.1 (ord b (by simp) wb)).elim
    · exact f.1
  rcases types with l|l
  · obtain ⟨ra,rb,rd⟩ := l _ _ j high
    exact opp j ra rb rd
  by_cases blocked : ∃ w, Entry B a b d w t ∧ B w a = false ∧ B w b = true ∧ B w d = true
  · obtain ⟨w,e,k,u,v⟩ := blocked
    exact opp e k u v
  have common (w) (gw : Gate B a b d w) : B w a = true := by
    obtain ⟨s,e⟩ := gw
    cases k : rankTwo B a b d w
    · exact (low _ _ e k).1
    obtain rfl := l.1 _ _ e k
    cases wa : B w a
    · simp [rankTwo,wa] at k
      exact (blocked ⟨w,e,wa,k⟩).elim
    · rfl
  have loc (w s) (e : Entry B a b d w s) (hit : B w b = true ∨ B w d = true) : s = t := by
    apply l.1 _ _ e
    cases k : rankTwo B a b d w
    · have u := low _ _ e k
      exact (hit.elim (Bool.eq_false_iff.mp u.2.1) (Bool.eq_false_iff.mp u.2.2)).elim
    · rfl
  obtain ⟨w,⟨s,e⟩,wb⟩ := all b (by simp)
  obtain ⟨v,⟨u,f⟩,vd⟩ := all d (by simp)
  have sweep : Sweep B c a b d p q t :=
    ⟨m,pos,common,i,h,n,loc,⟨w,loc w s e (.inl wb) ▸ e,wb⟩,⟨v,loc v u f (.inr vd) ▸ f,vd⟩⟩
  exact (bad sweep.path).elim

theorem obstructed (bad : ¬ Traceable G) : Obstruction (adjBool G) c a b d := by
  have pos : Positive (adjBool G) c a b d :=
    Classical.byContradiction (fun h => bad (m.withNegative h))
  have one : ¬ OneMask (adjBool G) a b d := fun h => bad (m.positiveUniform pos h)
  have all : SpanningMasks (adjBool G) a b d := by
    intro i l
    by_contra n
    exact bad (m.compatiblePath ⟨pos,i,l,fun _ e => Bool.eq_false_iff.mpr (fun k => n ⟨_,e,k⟩)⟩)
  refine ⟨pos,all,one,?_⟩
  rcases m.profiles all one with h|h|h
  · exact .inl ⟨h,m.forcedPair pos all h bad⟩
  · exact .inr (.inl ⟨h,m.spin.forcedPair (fun _ _ e => pos _ _ (turn (turn e))) (turnAll all) h bad⟩)
  · exact .inr (.inr ⟨h,m.spin.spin.forcedPair (fun _ _ e => pos _ _ (turn e))
      (turnAll (turnAll all)) h bad⟩)

#print axioms obstructed
end Docks
end Wow199.Isle
