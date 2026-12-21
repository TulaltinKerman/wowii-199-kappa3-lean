import StripePath
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


namespace Docks

theorem reverseAB (m : Docks B c a b d) : Docks B c b a d := by
  have f := m.f
  refine ⟨m.g,⟨f.cb,f.ca,f.cd,m.g.rev f.ab,f.bd,f.ad⟩,?_,?_⟩
  · obtain ⟨i,j,u,v,n⟩ := m.two
    exact ⟨i,j,⟨u.2.1,u.1,u.2.2⟩,⟨v.2.1,v.1,v.2.2⟩,n⟩
  · intro i j u v
    exact m.isolated _ _ ⟨u.2.1,u.1,u.2.2⟩ ⟨v.2.1,v.1,v.2.2⟩

theorem sameRank (m : Docks B c a b d)
    (h : ∀ p q w t, Entry B a b d p q → Entry B a b d w t → q ≠ t →
       rankTwo B a b d p = rankTwo B a b d w) : OneMask B a b d := by
  have eq {p q w t} (i : Entry B a b d p q) (j : Entry B a b d w t) (n : q ≠ t) :
      EqualLeaves B a b d p w :=
    Classical.byContradiction (fun f => ((m.pair i j n).different f).2.2 (h _ _ _ _ i j n))
  intro p q w t i j
  by_cases n : q = t
  · subst t
    obtain ⟨u,k,e⟩ := m.other i.1
    obtain ⟨v,l⟩ := m.outgoing k
    exact transLeaves (eq i l e) (eq l j (Ne.symm e))
  exact eq i j n

variable [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
include m

theorem omitLast (pos : Positive (adjBool G) c a b d)
    (off : ∀ p, Gate (adjBool G) a b d p → adjBool G p d = false) : Traceable G := by
  let B := adjBool G
  by_cases one : OneMask B a b d
  · exact m.positiveUniform pos one
  have diff : ∃ p q w t, Entry B a b d p q ∧ Entry B a b d w t ∧
      q ≠ t ∧ rankTwo B a b d p ≠ rankTwo B a b d w := by
    by_contra n
    exact one (m.sameRank (fun p q w t e h k =>
      Classical.byContradiction (fun l => n ⟨p,q,w,t,e,h,k,l⟩)))
  obtain ⟨p,q,r,t,i,j,_,n⟩ := diff
  have way {x y u v} (e : Entry B a b d x y) (f : Entry B a b d u v)
      (k : rankTwo B a b d x = false) (l : rankTwo B a b d u = true) : Traceable G := by
    have xd : B x d = false := off _ ⟨y,e⟩
    have ud : B u d = false := off _ ⟨v,f⟩
    have hit : Hits B a b d x := e.2.1
    simp only [Hits,xd,Bool.false_eq_true,or_false] at hit
    simp [rankTwo,xd,ud] at k l
    cases xa : B x a
    · have xb : B x b = true := hit.resolve_left (Bool.eq_false_iff.mp xa)
      have pos' : Positive B c b a d := fun _ _ g => pos _ _ (changeEntry g)
      have off' : ∀ i, Gate B b a d i → B i d = false := by
        rintro i ⟨s,h⟩; exact off _ ⟨s,changeEntry h⟩
      exact (show Stripe B c b a d x y from ⟨m.reverseAB,pos',off',changeEntry e,xb,xa,
        u,v,changeEntry f,l.2,l.1⟩).path
    · exact (show Stripe B c a b d x y from ⟨m,pos,off,e,xa,k xa,u,v,f,l⟩).path
  cases kp : rankTwo B a b d p <;> cases kr : rankTwo B a b d r
  · exact (n (kp.trans kr.symm)).elim
  · exact way i j kp kr
  · exact way j i kr kp
  · exact (n (kp.trans kr.symm)).elim

theorem compatiblePath (h : Compatible (adjBool G) c a b d) : Traceable G := by
  obtain ⟨pos,u,leaf,off⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at leaf
  rcases leaf with rfl|rfl|rfl
  · exact m.spin.omitLast (fun _ _ i => pos _ _ (turn (turn i))) (fun _ k => off _ (turnG (turnG k)))
  · exact m.spin.spin.omitLast (fun _ _ i => pos _ _ (turn i)) (fun _ k => off _ (turnG k))
  · exact m.omitLast pos off

#print axioms compatiblePath
end Docks
end Wow199.Isle
