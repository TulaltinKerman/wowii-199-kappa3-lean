import Islands.Application
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000

theorem Route.peel (h : Route G S a b) (n : 2 ≤ S.card) :
    ∃ T x, S = insert a T ∧ a ∉ T ∧ G.Adj a x ∧ Route G T x b := by
  obtain ⟨x,A,T,cov,sep,F,ax,Q⟩ := h.splitAt h.start (h.ends_ne n)
  have eq : A = {a} := by
    obtain ⟨p,hp,e⟩ := F
    have eq := (Walk.isPath_iff_nil.mp hp).eq_nil
    ext i; rw [← e,eq]; simp
  subst A
  refine ⟨T,x,?_,sep a (by simp),ax,Q⟩
  grind

/-- Split at a genuine port-port edge. The suffix retains the stated capacity. -/
theorem Route.slot (h : Route G S a b) (P : Finset V) (t : Nat) (pos : 0 < t)
    (cap : S.card + t + (if a ∈ P then 1 else 0) ≤ 2 * (S ∩ P).card) :
    ∃ A C u v, A ∪ C = S ∧ (∀ x ∈ A, x ∉ C) ∧ Route G A a u ∧ Route G C v b ∧
      u ∈ P ∧ v ∈ P ∧ G.Adj u v ∧ C.card + t ≤ 2 * (C ∩ P).card := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    have n : 2 ≤ S.card := by
      have sub : (S ∩ P).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      by_cases f : a ∈ P
      · rw [if_pos f] at cap
        omega
      · have s : S ∩ P ⊂ S := Finset.ssubset_iff.mpr ⟨a,by simp [f],by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|k
          · exact h.start
          · exact (Finset.mem_inter.mp k).1⟩
        have gt := Finset.card_lt_card s
        omega
    obtain ⟨T,x,eq,na,ax,Q⟩ := h.peel n
    have st : T ⊂ S := eq.symm ▸ Finset.ssubset_insert na
    have cs : S.card = T.card + 1 := by rw [eq,Finset.card_insert_of_notMem na]
    have lim : S.card + t + (if a ∈ P then 1 else 0) ≤ 2 * (S ∩ P).card := cap
    have rstep (small : T.card + t + (if x ∈ P then 1 else 0) ≤ 2 * (T ∩ P).card) :
        ∃ A C u v, A ∪ C = S ∧ (∀ x ∈ A, x ∉ C) ∧ Route G A a u ∧ Route G C v b ∧
          u ∈ P ∧ v ∈ P ∧ G.Adj u v ∧ C.card + t ≤ 2 * (C ∩ P).card := by
      obtain ⟨A,C,u,v,g,s,F,R,h1,h2,e,l⟩ := ih T st Q small
      exact ⟨{a} ∪ A,C,u,v,by grind,by grind,(Route.single G a).join F ax (by grind),R,h1,h2,e,l⟩
    by_cases pa : a ∈ P
    · have ci : (S ∩ P).card = (T ∩ P).card + 1 := by
        have e : S ∩ P = insert a (T ∩ P) := by grind
        rw [e,Finset.card_insert_of_notMem (by simp [na])]
      rw [if_pos pa] at lim
      by_cases px : x ∈ P
      · exact ⟨{a},T,a,x,by grind,by grind,.single G _,Q,pa,px,ax,by omega⟩
      · apply rstep
        rw [if_neg px]
        omega
    · have ci : S ∩ P = T ∩ P := by grind
      rw [ci,if_neg pa] at lim
      apply rstep
      split <;> omega

#print axioms Route.slot
end Islands

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000


theorem Route.insertOne (h : Route G S a b) (E : Route G T x y)
    (link : ∀ u ∈ P, ∀ v ∈ T, G.Adj u v) (sep : ∀ v ∈ S, v ∉ T)
    (cap : S.card + 2 ≤ 2 * (S ∩ P).card) :
    Route G (S ∪ T) a b := by
  obtain ⟨A,C,u,v,cov,ac,F,R,pu,pv,_⟩ := h.slot P 1 (by decide) (by split <;> omega)
  have e := F.join E (link u pu _ E.start) (by grind)
  have f := e.join R (link v pv _ E.finish).symm (by grind)
  have eq : A ∪ T ∪ C = S ∪ T := by grind
  exact eq ▸ f

theorem Route.insertPair (h : Route G S a b) (α2 : AlphaTwo G T)
    (link : ∀ u ∈ P, ∀ v ∈ T, G.Adj u v) (sep : ∀ v ∈ S, v ∉ T)
    (cap : S.card + 3 ≤ 2 * (S ∩ P).card) :
    Route G (S ∪ T) a b := by
  by_cases many : 1 < T.card
  · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
    obtain ⟨M,N,x,y,z,E,D,mn,tot⟩ := twoPaths α2 hi hj ne
    obtain ⟨A,C,u,v,cov,ac,F,R,pu,pv,_,large⟩ := h.slot P 2 (by decide) (by split <;> omega)
    subst S
    subst T
    have e := F.join E (link u pu _ hi)
      (fun i ni mi => sep i (Finset.mem_union_left _ ni) (Finset.mem_union_left _ mi))
    have suffix := R.insertOne D (P := P) (fun j hj k hk => link j hj k (Finset.mem_union_right _ hk))
      (fun i ni mi => sep i (Finset.mem_union_right _ ni) (Finset.mem_union_right _ mi)) large
    have f := e.join suffix (link v pv _ (Finset.mem_union_left _ E.finish)).symm (by
      intro j h1 h2
      rcases Finset.mem_union.mp h1 with ja|jm <;> rcases Finset.mem_union.mp h2 with jc|jn
      · exact ac j ja jc
      · exact sep _ (Finset.mem_union_left _ ja) (Finset.mem_union_right _ jn)
      · exact sep _ (Finset.mem_union_right _ jc) (Finset.mem_union_left _ jm)
      · exact mn j jm jn)
    have eq : A ∪ M ∪ (C ∪ N) = A ∪ C ∪ (M ∪ N) := by grind
    exact eq ▸ f
  by_cases nil : T = ∅
  · simpa [nil] using h
  have one := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nil)
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  exact h.insertOne (.single _ _) link sep (by omega)

structure Spacious (G : SimpleGraph V) (H P : Finset V) : Prop extends Joinable G H P where
  extra : H.card + 3 ≤ 2 * P.card

namespace Spacious
variable (j : Spacious G H P) (small : AlphaTwo G U)
  (link : ∀ u ∈ P, ∀ v ∈ U, G.Adj u v) (sep : ∀ v ∈ H, v ∉ U)
include j small link sep

theorem fill (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) (sub : W ⊆ U) :
    Route G (H ∪ W) p q := by
  have h := j.path p hp q hq ne
  have s : AlphaTwo G W := fun _ a _ b _ c => small _ (sub a) _ (sub b) _ (sub c)
  exact h.insertPair s (P := P) (fun i hi v hv => link i hi v (sub hv))
    (fun v hv e => sep _ hv (sub e)) (by rw [Finset.inter_eq_right.mpr j.inside]; exact j.extra)

theorem fromLeft (ha : a ∈ U) (hb : b ∈ P) : Route G (H ∪ U) a b := by
  obtain ⟨p,hp,ne⟩ := Finset.exists_mem_ne j.size b
  have r := j.fill small link sep hp hb ne (Finset.erase_subset a U)
  have h := (Route.single G a).join r (link p hp a ha).symm (by grind)
  have eq : {a} ∪ (H ∪ U.erase a) = H ∪ U := by grind
  exact eq ▸ h

theorem both (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) : Route G (H ∪ U) a b := by
  obtain ⟨p,hp,q,hq,n⟩ := Finset.one_lt_card.mp j.size
  have r := j.fill small link sep hp hq n
    (show (U.erase a).erase b ⊆ U from fun i hi =>
       (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2)
  have h := (Route.single G a).join r (link p hp a ha).symm (by grind)
  have k := h.join (.single _ b) (link q hq b hb) (by grind)
  have eq : {a} ∪ (H ∪ (U.erase a).erase b) ∪ {b} = H ∪ U := by grind
  exact eq ▸ k

theorem augment : Joinable G (H ∪ U) (P ∪ U) := by
  have inside := j.inside
  refine ⟨fun i h => ?_,j.size.trans (Finset.card_le_card Finset.subset_union_left),?_,?_⟩
  · rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_left _ (inside h)
    · exact Finset.mem_union_right _ h
  · intro i hi z hz iz
    rcases Finset.mem_union.mp hi with hi|hi
    · exact Finset.mem_union_left _ (j.port i hi z (fun h => hz (Finset.mem_union_left _ h)) iz)
    · exact Finset.mem_union_right _ hi
  · intro i hi k hk ne
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hk with hk|hk
    · exact j.fill small link sep hi hk ne (Finset.Subset.refl _)
    · exact (j.fromLeft small link sep hk hi).rev
    · exact j.fromLeft small link sep hi hk
    · exact j.both small link sep hi hk ne
#print axioms augment
end Spacious
end Islands

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000

namespace Groups
variable {I : Type*} [DecidableEq I] {L : I → Finset V} {isle : I → V}
  (g : Groups G L isle)
include g

theorem mass (J : Finset I) : 3 * J.card ≤ (J.biUnion L).card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have h : Disjoint (L i) (J.biUnion L) := by
      rw [Finset.disjoint_left]
      intro x hx he
      obtain ⟨j,hj,k⟩ := Finset.mem_biUnion.mp he
      have n : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact g.sep i j n x (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem k)
    rw [Finset.card_insert_of_notMem hi,Finset.biUnion_insert,Finset.card_union_of_disjoint h]
    have n := g.size i
    omega

theorem spacious [Fintype I] [Nontrivial I]
    (internal : ∀ i x, G.Adj (isle i) x → x ∈ region L isle) :
    Spacious G (region L isle) (Finset.univ.biUnion L) := by
  refine ⟨g.joinable internal,?_⟩
  let J : Finset I := Finset.univ
  have sub : region L isle ⊆ J.image isle ∪ J.biUnion L := by
    intro x hx
    obtain ⟨i,hi,k⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp k with rfl|k
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,k⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have size : (J.image isle).card ≤ J.card := Finset.card_image_le
  have n : 1 < J.card := by simpa [J] using Fintype.one_lt_card (α := I)
  have w := g.mass J
  change (region L isle).card + 3 ≤ 2 * (J.biUnion L).card
  omega

theorem padded [Fintype I] [Nontrivial I] [Fintype V]
    (internal : ∀ i x, G.Adj (isle i) x → x ∈ region L isle)
    (small : AlphaTwo G U) (link : ∀ x ∈ Finset.univ.biUnion L, ∀ y ∈ U, G.Adj x y)
    (sep : ∀ x ∈ region L isle, x ∉ U)
    (rob : Robust G) (ext : (G.induce ((↑(region L isle ∪ U) : Set V)ᶜ)).Preconnected)
    (width : OutsideSmall G (region L isle ∪ U)) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  let T := region L isle ∪ U
  have arms : OutsideParts G T (Tᶜ) ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,by simp,?_,?_⟩
    · have eq : (↑(Tᶜ) : Set V) = (↑T : Set V)ᶜ := by ext; simp
      rw [eq]; exact ext
    · intro x y
      exact (Finset.notMem_empty _ x.property).elim
  exact glue rob ((g.spacious internal).augment small link sep) arms width
#print axioms padded
end Groups
end Islands
