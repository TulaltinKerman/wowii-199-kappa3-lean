import StripeWidth
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


theorem Stripe.path [Fintype V] [DecidableEq V] (m : Stripe (adjBool G) c a b d p q) :
    Traceable G := by
  classical
  let B := adjBool G
  obtain ⟨cross,small⟩ := m.compatible m.comp
  obtain ⟨H,P,U,rob,j,rest,elite⟩ := m.layout cross small
  let T := U.erase a
  have sub : T ⊆ U := Finset.erase_subset _ _
  have rack : Islands.Corridor G H P T :=
    ⟨j.j,j.cap,(fun _ i _ k _ l => j.small _ (sub i) _ (sub k) _ (sub l)),
      (fun _ i _ k => j.link _ i _ (sub k)),fun _ i k => j.sep _ i (sub k)⟩
  let D := Finset.univ.filter (EndD B a b d)
  have ds (i) : i ∈ D ↔ EndD B a b d i := by simp [D]
  have out (i) (h : i ∈ D) : i ∉ H ∪ U := (rest i).mpr ((ds _).mp h).1
  have ca := ((adjBool_eq_true G _ _).mp m.f.ca).ne
  have bound : Islands.Joinable G (H ∪ T ∪ D) (P ∪ T) := by
    refine rack.crown rob (fun i hi t => out _ t (Finset.mem_union_left _ hi))
      (fun i hi t => out _ t (Finset.mem_union_right _ (sub hi))) ?_ ?_
      (Finset.mem_erase.mpr ⟨ca,(elite _).mpr m.fullC⟩) ?_
    · exact fun i hi l hl n => (adjBool_eq_true G _ _).mp (m.endClique ((ds _).mp hi) ((ds _).mp hl) n)
    · rintro i ni ⟨l,hl,e⟩
      have u := (ds _).mp hl
      have k := (adjBool_eq_true G _ _).mpr e.symm
      have ia : i ≠ a := fun f => Bool.eq_false_iff.mp (m.endType u).1.2 (f ▸ k)
      exact Finset.mem_erase.mpr ⟨ia,(elite _).mpr
        (m.endExternal u (fun h => ni ((ds _).mpr h)) k)⟩
    · exact fun i hi => (adjBool_eq_true G _ _).mp (m.endType ((ds _).mp hi)).2.2
  let A := H ∪ T ∪ D
  have ha := m.starOut (x:=a) (by simp)
  have ao : a ∉ A := by
    have nh : a ∉ H := by
      by_cases f : ∃ p, Gate B a b d p ∧ B p a = false
      · exact fun e => (rest _).mpr ⟨ha.1,ha.2,f⟩ (Finset.mem_union_left _ e)
      have fx : Full B a b d a := by
        refine ⟨ha.1,ha.2,?_⟩
        intro p hp
        cases w : B p a
        · exact (f ⟨p,hp,w⟩).elim
        · rfl
      exact fun e => j.sep _ e ((elite a).mpr fx)
    have nd : a ∉ D := fun h => (m.endType ((ds _).mp h)).1.1 rfl
    simp [A,nh,nd,T]
  have bo : b ∉ A := by
    obtain ⟨nh,nu⟩ := not_or.mp (mt Finset.mem_union.mpr ((rest _).mpr m.restB))
    have nd : b ∉ D := fun h => (m.endType ((ds _).mp h)).2.1.1 rfl
    simp [A,nh,nd,T,nu]
  have ix (i) (h : i ∉ A) : Strip B c a b d i := by
    by_cases n : i = a
    · subst i; exact ⟨ha.1,ha.2,ca.symm,m.f.ad⟩
    simp only [A,T,Finset.mem_union,Finset.mem_erase,not_or,ne_eq,n,not_false_eq_true,true_and] at h
    have r := (rest _).mp (mt Finset.mem_union.mp (not_or.mpr h.1))
    have z : ¬ EndD B a b d i := fun l => h.2 ((ds _).mpr l)
    exact ⟨r.1,r.2.1,fun l => h.1.2 (l.symm ▸ (elite _).mpr m.fullC),
      fun l => z ⟨r,.inl l⟩,Bool.eq_false_iff.mpr (fun e => z ⟨r,.inr e⟩)⟩
  obtain ⟨X,Y,arms⟩ := Islands.twoParts (G:=G) ao bo (by
    intro i h
    simpa only [B,adjBool_eq_true] using Stripe.eitherLeaf (ix _ h) m.g)
  apply Islands.glue rob bound arms
  intro i l t u hi hl ht hu h
  exact m.width (ix _ hi) (ix _ hl) (ix _ ht) (ix _ hu) (fourApart h)

#print axioms Stripe.path
end Wow199.Isle
