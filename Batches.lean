import PortSpace
open SimpleGraph
namespace Islands
variable {I V : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  {L : I → Finset V} {q : I → V} {F : I → Finset V}
  {p r a b x y z w : V} {i j k u : I} {A D W U : Finset V}
set_option maxHeartbeats 2500000
open Groups

/-- A group can carry extra vertices if its tour still starts at any requested
port and ends at a port. Keep the first group intact for same-group endpoints. -/
structure Batches (G : SimpleGraph V) (L : I → Finset V) (q : I → V) (F : I → Finset V) : Prop where
  g : Groups G L q
  sep : ∀ i j, i ≠ j → ∀ x ∈ F i, x ∉ F j
  visit : ∀ {p i}, p ∈ L i → ∃ b ∈ L i, Route G (F i) p b
namespace Batches
variable (m : Batches G L q F)
include m in
theorem extendGroups {A : Finset V} {b : V}
    (P : Route G A p b) (ha : A ⊆ F i) (hb : b ∈ L i)
    (J : Finset I) (hi : i ∉ J) :
    ∃ k, (if J = ∅ then k = i else k ∈ J) ∧
      ∃ z ∈ L k, Route G (A ∪ J.biUnion F) p z := by
  induction J using Finset.induction_on with
  | empty => exact ⟨i, by simp,b,hb,by simpa using P⟩
  | @insert j J hj ih =>
    obtain ⟨k,hk,z,hz,Q⟩ := ih (by grind)
    have hki : k = i ∨ k ∈ J := by split at hk <;> tauto
    obtain ⟨a,had,c,hc,_⟩ := Finset.one_lt_card.mp
      (lt_of_lt_of_le (by decide : 1 < 3) (m.g.size j))
    obtain ⟨w, hw, W⟩ := m.visit had
    have sep : ∀ x ∈ A ∪ J.biUnion F, x ∉ F j := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact m.sep i j (by grind) x (ha h)
      · obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp h
        exact m.sep t j (by grind) x xt
    refine ⟨j,by simp,w,hw,?_⟩
    rw [Finset.biUnion_insert, Finset.union_comm (F j), ← Finset.union_assoc]
    exact Q.join W (m.g.cross k j (by grind) z hz a had) sep

variable [Fintype I]


include m in
theorem different (hp : p ∈ L i) (hr : r ∈ L j) (ne : i ≠ j) :
    Route G (Finset.univ.biUnion F) p r := by
  let J := (Finset.univ.erase i).erase j
  obtain ⟨b,hb,P⟩ := m.visit hp
  obtain ⟨k,hk,z,hz,Q⟩ := m.extendGroups P (by exact Finset.Subset.refl _) hb J (by simp [J])
  have k' : k = i ∨ k ∈ J := by split at hk <;> tauto
  have hj : j ∉ J := by simp [J]
  obtain ⟨w,hw,W⟩ := m.visit hr
  have sep : ∀ x ∈ F i ∪ J.biUnion F, x ∉ F j := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact m.sep i j ne x h
    · obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp h
      exact m.sep t j (by grind) x xt
  have un : (Finset.univ : Finset I) = insert i (insert j J) := by ext; simp [J]; tauto
  rw [un, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_comm (F j),
    ← Finset.union_assoc]
  exact Q.join W.rev (m.g.cross k j (by grind) z hz w hw) sep

include m in
/-- Leave r aside, route through the remainder of its group, and return
from the last other group. This needs no edge between p and r. -/
theorem same [Nontrivial I] (hp : p ∈ L i) (hr : r ∈ L i) (ne : p ≠ r) (clear : F i = block L q i) :
    Route G (Finset.univ.biUnion F) p r := by
  let E := (L i).erase r
  have sub : E ⊆ L i := Finset.erase_subset _ _
  have he : 1 < E.card := by
    have h := m.g.size i
    unfold E
    rw [Finset.card_erase_of_mem hr]
    omega
  obtain ⟨t,ht,nt⟩ := Finset.exists_mem_ne he p
  have hα : AlphaTwo G E := fun a ha b hb c hc =>
    m.g.small i a (sub ha) b (sub hb) c (sub hc)
  obtain ⟨b,hb,P⟩ := oneIsland hα (fun h => m.g.outside i (sub h))
    (fun x h => m.g.spoke i x (sub h)) (Finset.mem_erase.mpr ⟨ne,hp⟩) ht nt.symm
  let J := Finset.univ.erase i
  have hi : i ∉ J := by simp [J]
  have jn : J ≠ ∅ := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact Finset.nonempty_iff_ne_empty.mp ⟨j,by simp [J,hj]⟩
  have ha : insert (q i) E ⊆ F i := by rw [clear]; exact Finset.insert_subset_insert _ sub
  obtain ⟨k,hk,z,hz,Q⟩ := m.extendGroups P ha (sub hb) J hi
  simp only [jn, ↓reduceIte] at hk
  have no : r ∉ J.biUnion F := by
    intro h
    obtain ⟨j,hj,hjt⟩ := Finset.mem_biUnion.mp h
    exact m.sep j i (by grind) r hjt (by simp [clear,block,hr])
  have nqr : q i ≠ r := fun eq => m.g.outside i (eq.symm ▸ hr)
  have Z := Q.join (.single G r) (m.g.cross k i (by grind) z hz r hr)
    (by unfold E; grind)
  have un : (Finset.univ : Finset I) = insert i J := by ext; simp [J]
  rw [un, Finset.biUnion_insert]
  have eq : insert (q i) E ∪ J.biUnion F ∪ {r} =
      F i ∪ J.biUnion F := by
    rw [clear]
    unfold E block
    ext; grind
  exact eq ▸ Z

include m in
theorem prescribed [Nontrivial I] (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r)
    (clear : F i = block L q i) :
    Route G (Finset.univ.biUnion F) p r := by
  by_cases h : i = j
  · subst j; exact m.same hp hr ne clear
  exact m.different hp hr h


#print axioms prescribed
end Batches
end Islands
