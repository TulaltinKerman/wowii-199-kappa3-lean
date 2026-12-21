import ConflictRun
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

def TripleIn (B : V → V → Bool) (a b d : V) (P : V → Prop) (u : V) :=
  ∃ x y z, (Entry B a b d x u ∧ P x) ∧ (Entry B a b d y u ∧ P y) ∧
    (Entry B a b d z u ∧ P z) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem tripleOfPure (m : Docks B c a b d) (P : V → Prop) (h : Quiet B a b d u)
    (all : ∀ v, Entry B a b d v u → P v) : TripleIn B a b d P u := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := m.g.three m.f h
  have pick {v} (e : Port B a b d u v) : Entry B a b d v u ∧ P v := by
    obtain ⟨l,k,j⟩ := e
    have f : Entry B a b d v u := (m.same k).symm ▸ j
    exact ⟨f,all _ f⟩
  exact ⟨x,y,z,pick hx,pick hy,pick hz,xy,xz,yz⟩

theorem buildRoom (m : Docks (adjBool G) c a b d)
    (C P : V → Prop) (w : V) (cw : C w)
    (quiet : ∀ i, C i → Quiet (adjBool G) a b d i)
    (port : ∀ x, P x → ∃ u, C u ∧ Entry (adjBool G) a b d x u)
    (size : ∀ u, C u → TripleIn (adjBool G) a b d P u)
    (small : Bound2 G P)
    (cross : ∀ x y i j, P x → P y → Entry (adjBool G) a b d x i →
      Entry (adjBool G) a b d y j → i ≠ j → G.Adj x y) :
    ∃ s, P s ∧ Room G (fun x => C x ∨ P x) P s := by
  classical
  let B := adjBool G
  let I := {q : V // C q}
  let Q : I → V := fun u => u.val
  let L : I → Finset V := fun i => Finset.univ.filter (fun p => Entry B a b d p (Q i) ∧ P p)
  have ent (i : I) (x : V) : x ∈ L i ↔ Entry B a b d x (Q i) ∧ P x := by simp [L]
  have group : Islands.Groups G L Q := by
    constructor
    · intro i
      obtain ⟨p,q,t,hp,hq,ht,pq,pt,qt⟩ := size _ i.property
      have tri : ({p,q,t} : Finset V) ⊆ L i := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact (ent i _).mpr hp
        · exact (ent i _).mpr hq
        · exact (ent i _).mpr ht
      have n : ({p,q,t} : Finset V).card = 3 := by simp [pq,pt,qt]
      exact n ▸ Finset.card_le_card tri
    · intro i x hx y hy z hz
      exact small _ _ _ ((ent _ _).mp hx).2 ((ent _ _).mp hy).2 ((ent _ _).mp hz).2
    · intro i hi
      exact m.g.bright ((ent _ _).mp hi).1 (quiet _ i.property)
    · intro i x h
      exact (adjBool_eq_true G _ _).mp ((ent i x).mp h).1.2.2
    · intro i j n x hi hj
      rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
      · exact n (Subtype.ext (hi.symm.trans hj))
      · exact m.g.bright ((ent j x).mp hj).1 (hi.symm ▸ quiet (Q i) i.property)
      · exact m.g.bright ((ent i x).mp hi).1 (hj.symm ▸ quiet (Q j) j.property)
      · exact n (Subtype.ext (m.distinct ((ent _ _).mp hi).1 ((ent _ _).mp hj).1))
    · intro i j n x hi y hj
      exact cross _ _ _ _ ((ent _ _).mp hi).2 ((ent _ _).mp hj).2
        ((ent _ _).mp hi).1 ((ent _ _).mp hj).1 (fun e => n (Subtype.ext e))
  obtain ⟨cap,v,hv,s,hs,R⟩ := group.openVisit ⟨w,cw⟩
  have ps (x) : x ∈ Finset.univ.biUnion L ↔ P x := by
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      exact ((ent _ _).mp v).2
    · intro k
      obtain ⟨t,u,e⟩ := port x k
      exact Finset.mem_biUnion.mpr ⟨⟨t,u⟩,Finset.mem_univ _,(ent _ _).mpr ⟨e,k⟩⟩
  have reg (x) : x ∈ Islands.Groups.region L Q ↔ C x ∨ P x := by
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      rcases Finset.mem_insert.mp v with h|h
      · exact .inl (h.symm ▸ i.property)
      · exact .inr ((ent _ _).mp h).2
    · rintro (k|k)
      · exact Finset.mem_biUnion.mpr ⟨⟨x,k⟩,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
      obtain ⟨i,u,e⟩ := port x k
      exact Finset.mem_biUnion.mpr ⟨⟨i,u⟩,Finset.mem_univ _,
        Finset.mem_insert_of_mem ((ent _ _).mpr ⟨e,k⟩)⟩
  exact ⟨s,(ps _).mp hs,_,_,v,reg,ps,fun x k => (reg x).mpr (.inr ((ps _).mp k)),cap,hv,hs,R⟩

theorem byStar (g : Ground (adjBool G)) {P : V → Prop} (edge : adjBool G p q = true)
    (h : ∀ x, P x → adjBool G x p = true ∧ Apart (adjBool G) x q) : Bound2 G P := by
  intro x y z i j k xy xz yz
  by_contra fail
  simp only [not_or] at fail
  exact g.noStar ⟨offAdj xy fail.1,offAdj xz fail.2.1,(h _ i).2,offAdj yz fail.2.2,
      (h _ j).2,(h _ k).2⟩ (g.flip (h _ i).1) (g.flip (h _ j).1) (g.flip (h _ k).1) edge

#print axioms buildRoom
end Wow199.Last
