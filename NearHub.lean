import DeepCore
import BatchJoin
import BrightPath
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


theorem Docks.nearHub [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (cross : Across (adjBool G) a b d) (small : SmallGroup (adjBool G) a b d)
    (many : Many (adjBool G) a b d) (anchor : Full (adjBool G) a b d s) :
    JoinedOutside G (Deep (adjBool G) a b d) s := by
  classical
  let B := adjBool G
  let I := {q : V // Quiet B a b d q}
  let Q : I → V := fun u => u.val
  let L : I → Finset V := fun i => Finset.univ.filter (fun p => Entry B a b d p (Q i))
  let U := Finset.univ.filter (fun v => Near B a b d v ∧ v ≠ s)
  have size : Nontrivial I := by
    obtain ⟨r,s,hr,hs,n⟩ := m.two
    exact ⟨⟨r,hr⟩,⟨s,hs⟩,fun e => n (congrArg Q e)⟩
  letI : Nontrivial I := size
  have ent (i : I) (x : V) : x ∈ L i ↔ Entry B a b d x (Q i) := by simp [L]
  have elite (x : V) : x ∈ U ↔ Near B a b d x ∧ x ≠ s := by simp [U]
  have group : Islands.Groups G L Q := by
    constructor
    · intro i
      obtain ⟨p,q,t,hp,hq,ht,pq,pt,qt⟩ := m.g.three m.f i.property
      have inside {z} (e : Port B a b d (Q i) z) : z ∈ L i := by
        obtain ⟨v,k,h⟩ := e
        exact (ent i z).mpr ((m.same k).symm ▸ h)
      have tri : ({p,q,t} : Finset V) ⊆ L i := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact inside hp
        · exact inside hq
        · exact inside ht
      have n : ({p,q,t} : Finset V).card = 3 := by simp [pq,pt,qt]
      exact n ▸ Finset.card_le_card tri
    · intro i x hx y hy z hz xy xz yz
      apply Classical.byContradiction
      intro k
      simp only [not_or] at k
      exact small ((ent _ _).mp hx) ((ent _ _).mp hy) ((ent _ _).mp hz)
        (offAdj xy k.1) (offAdj xz k.2.1) (offAdj yz k.2.2)
    · intro i hi
      exact m.g.bright ((ent _ _).mp hi) i.property
    · intro i x h
      exact (adjBool_eq_true G _ _).mp ((ent i x).mp h).2.2
    · intro i j n x hi hj
      rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
      · exact n (Subtype.ext (hi.symm.trans hj))
      · exact m.g.bright ((ent j x).mp hj) (hi.symm ▸ i.property)
      · exact m.g.bright ((ent i x).mp hi) (hj.symm ▸ j.property)
      · exact n (Subtype.ext (m.distinct ((ent _ _).mp hi) ((ent _ _).mp hj)))
    · intro i j n x hi y hj
      exact (adjBool_eq_true G _ _).mp
        (cross ((ent _ _).mp hi) ((ent _ _).mp hj) (fun e => n (Subtype.ext e)))
  let H := Islands.Groups.region L Q
  have region (x : V) : x ∈ H ↔ Quiet B a b d x ∨ Gate B a b d x := by
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      rcases Finset.mem_insert.mp v with h|h
      · exact .inl (h.symm ▸ i.property)
      · exact .inr ⟨Q i,(ent i _).mp h⟩
    · rintro (h|⟨q,e⟩)
      · exact Finset.mem_biUnion.mpr ⟨⟨x,h⟩,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨q,e.1⟩,Finset.mem_univ _,
          Finset.mem_insert_of_mem ((ent _ _).mpr e)⟩
  obtain ⟨_,_,_,rob,_⟩ := m.layout cross small
  refine ⟨H ∪ U,Finset.univ.biUnion L ∪ U,rob,?_,?_⟩
  · apply group.largeJoin
    · intro i x h
      apply (region x).mpr
      by_cases e : Quiet B a b d x
      · exact .inl e
      · exact .inr ⟨Q i,m.g.offGate i.property e ((adjBool_eq_true G _ _).mpr h.symm)⟩
    · intro x hx y hy z hz xy xz yz
      apply Classical.byContradiction
      intro k
      simp only [not_or] at k
      exact m.nearBound many ((elite _).mp hx).1 ((elite _).mp hy).1 ((elite _).mp hz).1
        (offAdj xy k.1) (offAdj xz k.2.1) (offAdj yz k.2.2)
    · have flex (x y i : V)
          (xk : ∀ p q, Entry B a b d p q → i ≠ q → B p x = true)
          (yk : ∀ p q, Entry B a b d p q → i ≠ q → B p y = true) :
          Islands.Flexible G L x y := by
        intro j k
        obtain ⟨t,qt,jt,kt,it⟩ := many (Q j) (Q k) i
        refine ⟨⟨t,qt⟩,fun h => jt (congrArg Q h.symm),fun h => kt (congrArg Q h.symm),?_⟩
        intro p hp
        have e := (ent _ _).mp hp
        exact ⟨(adjBool_eq_true G _ _).mp (xk p t e it),(adjBool_eq_true G _ _).mp (yk p t e it)⟩
      constructor
      · intro x hx y hy i
        obtain ⟨k,xk⟩ := ((elite _).mp hx).1.2.2
        obtain ⟨l,yl⟩ := ((elite _).mp hy).1.2.2
        obtain ⟨t,qt,it,kt,lt⟩ := many (Q i) k l
        refine ⟨⟨t,qt⟩,fun h => it (congrArg Q h.symm),?_⟩
        intro p hp
        have e := (ent _ _).mp hp
        exact ⟨(adjBool_eq_true G _ _).mp (xk p t e kt),(adjBool_eq_true G _ _).mp (yl p t e lt)⟩
      · intro x hx
        obtain ⟨k,xk⟩ := ((elite _).mp hx).1.2.2
        exact flex x x k xk xk
      · intro x hx y hy z hz w hw xz xw yz yw
        have free (v) (hv : v ∈ U) (vz : ¬ G.Adj v z) (vw : ¬ G.Adj v w)
            (miss : ∃ p q, Entry B a b d p q ∧ B p v = false) : Islands.Flexible G L z w := by
          obtain ⟨p,q,e,n⟩ := miss
          have off (i) (vi : ¬ G.Adj v i) : B v i = false :=
            Bool.eq_false_iff.mpr (fun h => vi ((adjBool_eq_true G _ _).mp h))
          refine flex z w q ?_ ?_
          · exact fun _ _ k h => m.transfer cross ((elite _).mp hv).1 e n ((elite _).mp hz).1
              (off z vz) k h
          · exact fun _ _ k h => m.transfer cross ((elite _).mp hv).1 e n ((elite _).mp hw).1
              (off w vw) k h
        by_cases ux : ∃ p q, Entry B a b d p q ∧ B p x = false
        · exact .inr (free x hx xz xw ux)
        by_cases uy : ∃ p q, Entry B a b d p q ∧ B p y = false
        · exact .inr (free y hy yz yw uy)
        refine .inl (flex x y a ?_ ?_)
        · intro p q e _
          cases h : B p x
          · exact (ux ⟨p,q,e,h⟩).elim
          · rfl
        · intro p q e _
          cases h : B p y
          · exact (uy ⟨p,q,e,h⟩).elim
          · rfl
    · intro v hv hu
      have w := ((elite _).mp hu).1
      exact ((region _).mp hv).elim w.1 w.2.1
  · intro x
    change x ∉ H ∪ U ↔ Larger (Deep B a b d) s x
    unfold Larger
    rw [Finset.mem_union,region,elite,awayNear]
    by_cases n : x = s
    · subst x
      simp [show ¬ Quiet B a b d s from anchor.1,show ¬ Gate B a b d s from anchor.2.1]
    simp [n,not_or,and_assoc]

theorem Bright.manyPath [Fintype V] [DecidableEq V]
    (m : Bright (adjBool G) c a b d (Deep (adjBool G) a b d))
    (many : Many (adjBool G) a b d) : Traceable G := by
  have fb : Full (adjBool G) a b d b :=
    ⟨fun u => u.2.1.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.2.1.2 h,
      fun _ e => (m.mask _ e).2.1⟩
  have small : SmallGroup (adjBool G) a b d := fun i j k => m.small i j k
  have cross : Across (adjBool G) a b d := fun e k n => m.cross e k n
  exact m.useHubs (m.nearHub cross small many m.anchor) (m.nearHub cross small many fb)

#print axioms Docks.nearHub
#print axioms Bright.manyPath
end Wow199.Isle
