import BatchFill
open SimpleGraph
namespace Islands
variable {I V : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  {L : I → Finset V} {q : I → V} {F : I → Finset V}
  {p r a b x y z w : V} {i j k u : I} {A D W U : Finset V}
set_option maxHeartbeats 2500000
variable {H P : Finset V}
namespace Room
variable (fresh : ∀ x ∈ U, ∀ b : V, ∃ p ∈ P, p ≠ b ∧ G.Adj p x)
  (fill : ∀ {p q : V} {W : Finset V}, p ∈ P → q ∈ P → p ≠ q → W ⊆ U → Route G (H ∪ W) p q)
variable (dis : ∀ v ∈ H, v ∉ U)
include fresh fill dis
theorem fromLeft (ha : a ∈ U) (hb : b ∈ P) : Route G (H ∪ U) a b := by
  obtain ⟨p,hp,ne,pa⟩ := fresh _ ha b
  have r := fill hp hb ne (Finset.erase_subset a U)
  have h := (Route.single G a).join r (pa).symm (by grind)
  have eq : {a} ∪ (H ∪ U.erase a) = H ∪ U := by grind
  exact eq ▸ h

theorem both (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) : Route G (H ∪ U) a b := by
  obtain ⟨p,hp,_,pa⟩ := fresh _ ha a
  obtain ⟨q,hq,n,qb⟩ := fresh _ hb p
  have r := fill hp hq n.symm
    (show (U.erase a).erase b ⊆ U from fun i hi =>
       (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2)
  have h := (Route.single G a).join r (pa).symm (by grind)
  have k := h.join (.single _ b) (qb) (by grind)
  have eq : {a} ∪ (H ∪ (U.erase a).erase b) ∪ {b} = H ∪ U := by grind
  exact eq ▸ k

theorem augment (j : Joinable G H P) : Joinable G (H ∪ U) (P ∪ U) := by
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
    · exact fill hi hk ne (Finset.Subset.refl _)
    · exact (fromLeft fresh fill dis hk hi).rev
    · exact fromLeft fresh fill dis hi hk
    · exact both fresh fill dis hi hk ne
#print axioms augment

end Room

theorem Groups.largeJoin [Fintype I] [Nontrivial I] (g : Groups G L q)
    (internal : ∀ i x, G.Adj (q i) x → x ∈ region L q)
    (small : AlphaTwo G U) (wide : Choices G L U)
    (sep : ∀ v ∈ region L q, v ∉ U) :
    Joinable G (region L q ∪ U) (Finset.univ.biUnion L ∪ U) := by
  apply Room.augment _ _ sep (g.joinable internal)
  · intro x hx b
    let i : I := Classical.arbitrary I
    obtain ⟨k,_,_,h⟩ := wide.self x hx i i
    obtain ⟨p,hp,n⟩ := Finset.exists_mem_ne (show 1 < (L k).card from
      lt_of_lt_of_le (by decide : 1 < 3) (g.size k)) b
    exact ⟨p,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hp⟩,n,(h p hp).1⟩
  · intro p r W hp hr ne sub
    obtain ⟨i,_,ip⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,_,jr⟩ := Finset.mem_biUnion.mp hr
    exact g.absorb small wide sep ip jr ne sub

#print axioms Groups.largeJoin
end Islands
