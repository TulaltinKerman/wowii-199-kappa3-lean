import PortSpur
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000

variable {D : Finset V}

theorem cliqueRoute (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) (hv : x ∈ D) :
    ∃ y, Route G D y x := by
  suffices claim : ∀ T : Finset V, T ⊆ D → x ∉ T → ∃ y, Route G (insert x T) y x by
    simpa [Finset.insert_erase hv] using claim (D.erase x) (Finset.erase_subset _ _) (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ _ => ⟨x,.single G x⟩
  | @insert i T hi ih =>
    intro sub nx
    obtain ⟨y,r⟩ := ih (by grind) (by grind)
    have hy := r.start
    have p := (Route.single G i).join r (cl i (by grind) y (by grind) (by grind)) (by grind)
    exact ⟨i,(show {i} ∪ insert x T = insert x (insert i T) by grind) ▸ p⟩

theorem Corridor.crown (m : Corridor G H P U) (rob : Robust G)
    (hd : ∀ x ∈ H, x ∉ D) (ud : ∀ x ∈ U, x ∉ D)
    (cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y)
    (near : ∀ y, y ∉ D → Touch G D y → y ∈ U)
    (ha : a ∈ U) (hit : ∀ x ∈ D, G.Adj a x) :
    Joinable G (H ∪ U ∪ D) (P ∪ U) := by
  have aug := m.j.augment m.small m.link m.sep
  by_cases n : D.Nonempty
  swap
  · simpa [Finset.not_nonempty_iff_eq_empty.mp n] using aug
  have inside := aug.inside
  refine ⟨fun x hx => Finset.mem_union_left _ (inside hx),aug.size,?_,?_⟩
  · intro x hx y hy e
    simp only [Finset.mem_union,not_or] at hy
    rcases Finset.mem_union.mp hx with k|k
    · exact aug.port x k y (by simp [hy.1.1,hy.1.2]) e
    · exact (hy.1.2 (near y hy.2 ⟨x,k,e.symm⟩)).elim
  · intro i hi j hj ij
    obtain ⟨p,hp,_⟩ := Finset.one_lt_card.mp m.j.size
    have ph := m.j.inside hp
    have choose (l) : ∃ b, b ≠ a ∧ b ≠ l ∧ b ∈ U ∧ Touch G D b := by
      obtain ⟨v,nv,e,r,t⟩ := rob.boundary n (hd p ph) (fun g => m.sep _ ph (near p (hd _ ph) g)) a l
      exact ⟨v,e,r,near v nv t,t⟩
    obtain ⟨b,nb,ne,hb,x,hx,bx⟩ := choose (if i = a then j else i)
    obtain ⟨y,r⟩ := cliqueRoute cl hx
    have W := (Route.single G a).join r (hit _ r.start) (by have := ud a ha;grind)
    have Z := W.join (.single G b) bx.symm (by have := ud b hb;grind)
    have eq : {a} ∪ D ∪ {b} = insert a (insert b D) := by grind
    rw [eq] at Z
    exact m.withSpur hd ud hi hj ij ha hb Z (by split at ne <;> grind)

theorem twoParts [Fintype V] (hb : b ∉ H) (hd : d ∉ H)
    (dom : ∀ x ∉ H, x = b ∨ x = d ∨ G.Adj x b ∨ G.Adj x d) :
    ∃ A C, OutsideParts G H A C := by
  obtain ⟨A,ab,sep,conn,closed⟩ := componentOutside G hb
  let C := (H ∪ A)ᶜ
  have c (x : V) : x ∈ C ↔ x ∉ H ∧ x ∉ A := by simp [C]
  have none (x) (xa : x ∈ A) (y) (yc : y ∈ C) (e : G.Adj x y) : False :=
    ((c y).mp yc).1 (closed _ ((c y).mp yc).2 ⟨x,xa,e.symm⟩)
  refine ⟨A,C,?_,sep,fun x h => ((c x).mp h).1,
    fun x h f => ((c x).mp f).2 h,none,conn.preconnected,?_⟩
  · intro x h
    rw [c x]; tauto
  · have step (x : C) : d ∈ C ∧ (x.val = d ∨ G.Adj x.val d) := by
      have k := (c _).mp x.property
      rcases dom x.val k.1 with eq|eq|e|e
      · exact False.elim (k.2 (eq.symm ▸ ab))
      · exact ⟨eq ▸ x.property,.inl eq⟩
      · exact False.elim (none b ab _ x.property e.symm)
      · exact ⟨(c d).mpr ⟨hd,fun h => none d h _ x.property e.symm⟩,.inr e⟩
    have reach (x : C) (h : d ∈ C) : (G.induce (C : Set V)).Reachable x ⟨d,h⟩ := by
      rcases (step x).2 with eq|e
      · have z : x = ⟨d,h⟩ := Subtype.ext eq
        rw [z]
      · exact (show (G.induce (C : Set V)).Adj x ⟨d,h⟩ from e).reachable
    intro x y
    exact (reach x (step x).1).trans (reach y (step x).1).symm

namespace Groups
variable {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I] {L : I → Finset V} {isle : I → V}

theorem corridor (g : Groups G L isle) (internal : ∀ i x, G.Adj (isle i) x → x ∈ region L isle)
    (small : AlphaTwo G U) (link : ∀ x ∈ Finset.univ.biUnion L, ∀ y ∈ U, G.Adj x y)
    (sep : ∀ x ∈ region L isle, x ∉ U) :
    Corridor G (region L isle) (Finset.univ.biUnion L) U := by
  refine ⟨g.spacious internal,?_,small,link,sep⟩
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
  change (region L isle).card + 4 ≤ 2 * (J.biUnion L).card
  omega


end Groups
#print axioms Corridor.crown
#print axioms twoParts
end Islands
