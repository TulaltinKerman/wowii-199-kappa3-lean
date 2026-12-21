import ClawCounts
namespace Wow199.Claw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}
set_option maxHeartbeats 1600000

theorem obstruct (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {a b d p q r : V} (ab : B a b = false) (ad : B a d = false) (bd : B b d = false)
    (pq : B p q = false) (pr : B p r = false) (qr : B q r = false)
    (ap : B a p = true) (bp : B b p = false) (dp : B d p = false)
    (aq : B a q = true) (bq : B b q = true) (dq : B d q = false)
    (ar : B a r = false) (br : B b r = true) (dr : B d r = true) : False :=
  chordless sym loop free (a:=p) (b:=a) (c:=q) (d:=b) (e:=r) (f:=d)
    ((sym _ _).trans ap) pq ((sym _ _).trans bp) pr ((sym _ _).trans dp)
    aq ab ar ad ((sym _ _).trans bq) qr ((sym _ _).trans dq) br bd ((sym _ _).trans dr)

theorem obstruction (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) {a b d p : V} {W D : List V}
    (ind : Independent (Bedge B) W)
    (ab : B a b = false) (ad : B a d = false) (bd : B b d = false)
    (hp : p ∈ W) (ap : B a p = true) (bp : B b p = false) (dp : B d p = false)
    (sub : D ⊆ W) (n : D.length = 3)
    (ua : (D.filter (B a)).length = 2) (ud : (D.filter (B d)).length = 2)
    (h : ∀ z ∈ D, 2 ≤ hits B a b d z) : False := by
  have miss (x) (hx : (D.filter (B x)).length = 2) : ∃ v ∈ D, B x v = false := by
    by_contra bad
    have all (v) (hv : v ∈ D) : B x v = true := by
      cases e : B x v
      · exact (bad ⟨v,hv,e⟩).elim
      · rfl
    rw [List.filter_eq_self.mpr all,n] at hx
    contradiction
  obtain ⟨q,hq,dq⟩ := miss d ud
  obtain ⟨r,hr,ar⟩ := miss a ua
  have l := h q hq
  have t := h r hr
  have Q : B a q = true ∧ B b q = true := by
    cases e : B a q <;> cases f : B b q <;> simp [hits,e,f,dq] at l ⊢
  have R : B b r = true ∧ B d r = true := by
    cases e : B b r <;> cases f : B d r <;> simp [hits,e,f,ar] at t ⊢
  exact obstruct sym loop free ab ad bd
    (Bool.eq_false_iff.mpr (ind p hp q (sub hq))) (Bool.eq_false_iff.mpr (ind p hp r (sub hr)))
    (Bool.eq_false_iff.mpr (ind q (sub hq) r (sub hr))) ap bp dp Q.1 Q.2 dq ar R.1 R.2

theorem light (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false)
    (free : SixTreeFree B) (no : ∀ c l, ¬ IsStar (Bedge B) c l 4)
    {W : List V} (len : W.length = 5) (nd : W.Nodup) (ind : Independent (Bedge B) W)
    {c a b d : V} (star : IsStar (Bedge B) c [a,b,d] 3) :
    ∃ z ∈ W, B c z = false ∧ hits B a b d z ≤ 1 := by
  classical
  let P := W.filter (B c)
  let D := W.filter (fun a => !B c a)
  have per : (P++D).Perm W := List.filter_append_perm _ _
  have sub : P++D ⊆ W := fun a h => per.mem_iff.mp h
  have den : (P++D).Nodup := per.nodup_iff.mpr nd
  have size : P.length + D.length = 5 := by simpa using per.length_eq.trans len
  have deg (v : V) : (W.filter (B v)).length ≤ 3 := by
    simpa using independent_five_neighbor_bound (fun a b => B a b = true)
      (noFive_of_sixTreeFree free sym loop) (fun c l h => (no c l h).elim) W len nd ind v
  have pc : P.length ≤ 3 := deg c
  have far (v : V) (h : v ∈ D) : B c v = false := by simpa using (List.mem_filter.mp h).2
  have near (v : V) (h : v ∈ P) : B c v = true := (List.mem_filter.mp h).2
  have bounds (v : V) (cv : B c v = true) :
      (P.filter (B v)).length + (D.filter (B v)).length ≤ 3 ∧
      (D.filter (B v)).length + P.length ≤ 3 + (P.filter (B v)).length := by
    have sy : (P++D).filter (B v) ⊆ W.filter (B v) := by
      intro u h
      obtain ⟨i,j⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨sub i,j⟩
    have py := Nat.le_trans ((List.filter_sublist.nodup den).length_le_of_subset sy) (deg v)
    rw [List.filter_append,List.length_append] at py
    refine ⟨py,?_⟩
    by_cases pos : 0 < (D.filter (B v)).length
    · by_cases p : 0 < P.length
      · obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp p
        obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
        exact opposite_pendant_count free sym loop c v cv P D den
          (fun u hu w hw => Bool.eq_false_iff.mpr (ind u (sub hu) w (sub hw)))
          (fun h => ind c (sub h) u (List.mem_filter.mp hu).1 (near u hu))
          near far ⟨x,List.mem_filter.mp hx⟩
      · omega
    · omega
  by_contra bad
  have much (v) (h : v ∈ D) : 2 ≤ hits B a b d v := by
    by_contra not
    exact bad ⟨v,(List.mem_filter.mp h).1,far v h,by omega⟩
  obtain ⟨m,n,u,v,w,sum⟩ := tight size pc (count a b d D 2 much)
    (bounds a (star.2.2.2 a (by simp))) (bounds b (star.2.2.2 b (by simp)))
    (bounds d (star.2.2.2 d (by simp)))
  have pos (z) (hz : z ∈ P) : 1 ≤ hits B a b d z := by
    by_contra small
    have neg : B a z = false ∧ B b z = false ∧ B d z = false := by
      cases e : B a z <;> cases f : B b z <;> cases g : B d z <;> simp [hits,e,f,g] at small ⊢
    have noEdge (x) (hx : x ∈ [a,b,d]) : B x z = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact neg.1
      · exact neg.2.1
      · exact neg.2.2
    -- A member equal to a leaf is possible. The negative vertices
    -- see that leaf twice, so independence rules this out.
    have none : z ∉ [a,b,d] := by
      intro e
      have eq : (D.filter (B z)).length = 2 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at e
        rcases e with rfl|rfl|rfl <;> assumption
      obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (D.filter (B z)).length by omega)
      obtain ⟨hr,t⟩ := List.mem_filter.mp hr
      exact ind z (List.mem_filter.mp hz).1 r (List.mem_filter.mp hr).1 t
    apply no c [z,a,b,d]
    refine ⟨rfl,List.nodup_cons.mpr ⟨none,star.2.1⟩,?_,?_⟩
    · intro r hr s hs
      rcases List.mem_cons.mp hr with rfl|hr' <;> rcases List.mem_cons.mp hs with rfl|hs'
      · exact Bool.eq_false_iff.mp (loop _)
      · exact Bool.eq_false_iff.mp ((sym _ _).trans (noEdge _ hs'))
      · exact Bool.eq_false_iff.mp (noEdge _ hr')
      · exact star.2.2.1 _ hr' _ hs'
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact near _ hz
      · exact star.2.2.2 _ hr
  obtain ⟨p,hp,ep⟩ := privateChoice a b d m pos sum
  have pw := (List.mem_filter.mp hp).1
  have subD : D ⊆ W := fun x hx => (List.mem_filter.mp hx).1
  have anti : ∀ x ∈ [a,b,d], ∀ y ∈ [a,b,d], B x y = false :=
    fun x hx y hy => Bool.eq_false_iff.mpr (star.2.2.1 x hx y hy)
  have ab := anti a (by simp) b (by simp)
  have ad := anti a (by simp) d (by simp)
  have bd := anti b (by simp) d (by simp)
  have ca : (B a p = true ∧ B b p = false ∧ B d p = false) ∨
      (B b p = true ∧ B a p = false ∧ B d p = false) ∨
      (B d p = true ∧ B b p = false ∧ B a p = false) := by
    cases e : B a p <;> cases f : B b p <;> cases g : B d p <;> simp [hits,e,f,g] at ep ⊢
  rcases ca with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · exact obstruction sym loop free ind ab ad bd pw e f g subD n u w much
  · refine obstruction sym loop free ind ((sym b a).trans ab) bd ad pw e f g subD n v w ?_
    intro z hz
    have h := much z hz
    unfold hits at *
    omega
  · refine obstruction sym loop free ind ((sym d b).trans bd) ((sym d a).trans ad)
      ((sym b a).trans ab) pw e f g subD n w u ?_
    intro z hz
    have h := much z hz
    unfold hits at *
    omega

#print axioms light
end Wow199.Claw
