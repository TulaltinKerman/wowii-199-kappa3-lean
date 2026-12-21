import SplitSets
open SimpleGraph
namespace Islands.Groups
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
  {G : SimpleGraph V} {L : I → Finset V} {isle : I → V}

theorem openVisit (g : Groups G L isle) (i : I) :
    (region L isle).card + 2 ≤ 2 * (Finset.univ.biUnion L).card ∧
    ∃ p ∈ Finset.univ.biUnion L, ∃ r ∈ Finset.univ.biUnion L, Route G (region L isle) p r := by
  constructor
  · let J : Finset I := Finset.univ
    have sub : region L isle ⊆ J.image isle ∪ J.biUnion L := by
      intro x hx
      obtain ⟨j,hj,k⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_insert.mp k with rfl|k
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,k⟩)
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have size : (J.image isle).card ≤ J.card := Finset.card_image_le
    have n : 0 < J.card := Finset.card_pos.mpr ⟨i,Finset.mem_univ _⟩
    have w := g.mass J
    change (region L isle).card + 2 ≤ 2 * (J.biUnion L).card
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (g.size i))
  let J := Finset.univ.erase i
  obtain ⟨b,hb,P⟩ := g.visit hp
  obtain ⟨k,_,r,hr,Q⟩ := g.extendGroups P (Finset.Subset.refl _) hb J (by simp [J])
  refine ⟨p,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩,r,
     Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hr⟩,?_⟩
  have un : (Finset.univ : Finset I) = insert i J := (Finset.insert_erase (Finset.mem_univ i)).symm
  unfold region
  rw [un, Finset.biUnion_insert]
  exact Q
end Islands.Groups

namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def Solid (B : V → V → Bool) (c a b d : V) (o : Bool) :=
  ∀ p q, Side B c a b d o q → Entry B a b d p q → B p c = o

namespace SplitPair
variable [Fintype V] [DecidableEq V] (m : SplitPair (adjBool G) c a b d)
include m

theorem visitSide (o : Bool) (solid : Solid (adjBool G) c a b d o) :
    ∃ H P : Finset V, (∀ x, x ∈ H ↔ Land (adjBool G) c a b d o x) ∧
      (∀ x, x ∈ P ↔ Token (adjBool G) c a b d o x) ∧
      H.card + 2 ≤ 2 * P.card ∧
      ∃ p ∈ P, ∃ r ∈ P, Islands.Route G H p r := by
  classical
  let B := adjBool G
  let I := {q : V // Side B c a b d o q}
  let Q : I → V := fun u => u.val
  let L : I → Finset V := fun i => Finset.univ.filter (fun p => Entry B a b d p (Q i))
  have ent (i : I) (x : V) : x ∈ L i ↔ Entry B a b d x (Q i) := by simp [L]
  have col (i : I) (x : V) (h : x ∈ L i) : Col B c a b d o x (Q i) :=
    ⟨i.property,(ent _ _).mp h,solid x _ i.property ((ent _ _).mp h)⟩
  have group : Islands.Groups G L Q := by
    constructor
    · intro i
      obtain ⟨p,q,t,hp,hq,ht,pq,pt,qt⟩ := m.g.three m.f i.property.1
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
      exact m.small (col _ _ hx) (col _ _ hy) (col _ _ hz)
        (offAdj xy k.1) (offAdj xz k.2.1) (offAdj yz k.2.2)
    · intro i hi
      exact m.g.bright ((ent _ _).mp hi) i.property.1
    · intro i x h
      exact (adjBool_eq_true G _ _).mp ((ent i x).mp h).2.2
    · intro i j n x hi hj
      rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
      · exact n (Subtype.ext (hi.symm.trans hj))
      · exact m.g.bright ((ent j x).mp hj) (hi.symm ▸ i.property.1)
      · exact m.g.bright ((ent i x).mp hi) (hj.symm ▸ j.property.1)
      · exact n (Subtype.ext (m.distinct ((ent _ _).mp hi) ((ent _ _).mp hj)))
    · intro i j n x hi y hj
      exact (adjBool_eq_true G _ _).mp
        (m.equalColor ((ent _ _).mp hi) ((ent _ _).mp hj) (fun e => n (Subtype.ext e))
          ((col _ _ hi).2.2.trans (col _ _ hj).2.2.symm))
  obtain ⟨q,sq⟩ := m.bothSides o
  refine ⟨Islands.Groups.region L Q,Finset.univ.biUnion L,?_,?_,group.openVisit ⟨q,sq⟩⟩
  · intro x
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      rcases Finset.mem_insert.mp v with h|h
      · exact .inl (h.symm ▸ i.property)
      · exact .inr ⟨Q i,col _ _ h⟩
    · rintro (h|⟨t,s,e,_⟩)
      · exact Finset.mem_biUnion.mpr ⟨⟨x,h⟩,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨t,s⟩,Finset.mem_univ _,
          Finset.mem_insert_of_mem ((ent _ _).mpr e)⟩
  · intro x
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      exact ⟨Q i,col _ _ v⟩
    · rintro ⟨t,s,e,_⟩
      exact Finset.mem_biUnion.mpr ⟨⟨t,s⟩,Finset.mem_univ _,(ent _ _).mpr e⟩

#print axioms visitSide
end SplitPair
end Wow199.Isle
