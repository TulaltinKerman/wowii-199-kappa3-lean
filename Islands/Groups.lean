import Islands.Pair

open SimpleGraph
namespace Islands
variable {I V : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  {L : I → Finset V} {q : I → V}

def block (L : I → Finset V) (q : I → V) (i : I) := insert (q i) (L i)

/-- Disjoint islands with fully joined entrance groups. No constraints are imposed
on vertices outside the union, or on extra edges incident to an island. -/
structure Groups (G : SimpleGraph V) (L : I → Finset V) (q : I → V) : Prop where
  size : ∀ i, 3 ≤ (L i).card
  small : ∀ i, AlphaTwo G (L i)
  outside : ∀ i, q i ∉ L i
  spoke : ∀ i, ∀ x ∈ L i, G.Adj x (q i)
  sep : ∀ i j, i ≠ j → ∀ x ∈ block L q i, x ∉ block L q j
  cross : ∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, G.Adj x y

namespace Groups
variable (g : Groups G L q) {p r : V} {i j : I}

omit [DecidableEq I] in
include g in
theorem visit (hp : p ∈ L i) : ∃ b ∈ L i, Route G (block L q i) p b := by
  obtain ⟨t,ht,ne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 3) (g.size i)) p
  exact oneIsland (g.small i) (g.outside i) (g.spoke i) hp ht ne.symm

include g in
theorem extendGroups {A : Finset V} {b : V}
    (P : Route G A p b) (ha : A ⊆ block L q i) (hb : b ∈ L i)
    (J : Finset I) (hi : i ∉ J) :
    ∃ k, (if J = ∅ then k = i else k ∈ J) ∧
      ∃ z ∈ L k, Route G (A ∪ J.biUnion (block L q)) p z := by
  induction J using Finset.induction_on with
  | empty => exact ⟨i, by simp,b,hb,by simpa using P⟩
  | @insert j J hj ih =>
    obtain ⟨k,hk,z,hz,Q⟩ := ih (by grind)
    have hki : k = i ∨ k ∈ J := by split at hk <;> tauto
    obtain ⟨a,had,c,hc,_⟩ := Finset.one_lt_card.mp
      (lt_of_lt_of_le (by decide : 1 < 3) (g.size j))
    obtain ⟨w, hw, W⟩ := g.visit had
    have sep : ∀ x ∈ A ∪ J.biUnion (block L q), x ∉ block L q j := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact g.sep i j (by grind) x (ha h)
      · obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp h
        exact g.sep t j (by grind) x xt
    refine ⟨j,by simp,w,hw,?_⟩
    rw [Finset.biUnion_insert, Finset.union_comm (block L q j), ← Finset.union_assoc]
    exact Q.join W (g.cross k j (by grind) z hz a had) sep

variable [Fintype I]
def region (L : I → Finset V) (q : I → V) := Finset.univ.biUnion (block L q)

include g in
theorem different (hp : p ∈ L i) (hr : r ∈ L j) (ne : i ≠ j) :
    Route G (region L q) p r := by
  let J := (Finset.univ.erase i).erase j
  obtain ⟨b,hb,P⟩ := g.visit hp
  obtain ⟨k,hk,z,hz,Q⟩ := g.extendGroups P (by exact Finset.Subset.refl _) hb J (by simp [J])
  have k' : k = i ∨ k ∈ J := by split at hk <;> tauto
  have hj : j ∉ J := by simp [J]
  obtain ⟨w,hw,W⟩ := g.visit hr
  have sep : ∀ x ∈ block L q i ∪ J.biUnion (block L q), x ∉ block L q j := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact g.sep i j ne x h
    · obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp h
      exact g.sep t j (by grind) x xt
  have un : (Finset.univ : Finset I) = insert i (insert j J) := by ext; simp [J]; tauto
  unfold region
  rw [un, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_comm (block L q j),
    ← Finset.union_assoc]
  exact Q.join W.rev (g.cross k j (by grind) z hz w hw) sep

include g in
/-- Leave r aside, route through the remainder of its group, and return
from the last other group. This needs no edge between p and r. -/
theorem same [Nontrivial I] (hp : p ∈ L i) (hr : r ∈ L i) (ne : p ≠ r) :
    Route G (region L q) p r := by
  let E := (L i).erase r
  have sub : E ⊆ L i := Finset.erase_subset _ _
  have he : 1 < E.card := by
    have h := g.size i
    unfold E
    rw [Finset.card_erase_of_mem hr]
    omega
  obtain ⟨t,ht,nt⟩ := Finset.exists_mem_ne he p
  have hα : AlphaTwo G E := fun a ha b hb c hc =>
    g.small i a (sub ha) b (sub hb) c (sub hc)
  obtain ⟨b,hb,P⟩ := oneIsland hα (fun h => g.outside i (sub h))
    (fun x h => g.spoke i x (sub h)) (Finset.mem_erase.mpr ⟨ne,hp⟩) ht nt.symm
  let J := Finset.univ.erase i
  have hi : i ∉ J := by simp [J]
  have jn : J ≠ ∅ := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact Finset.nonempty_iff_ne_empty.mp ⟨j,by simp [J,hj]⟩
  have ha : insert (q i) E ⊆ block L q i := Finset.insert_subset_insert _ sub
  obtain ⟨k,hk,z,hz,Q⟩ := g.extendGroups P ha (sub hb) J hi
  simp only [jn, ↓reduceIte] at hk
  have no : r ∉ J.biUnion (block L q) := by
    intro h
    obtain ⟨j,hj,hjt⟩ := Finset.mem_biUnion.mp h
    exact g.sep j i (by grind) r hjt (by simp [block,hr])
  have nqr : q i ≠ r := fun eq => g.outside i (eq.symm ▸ hr)
  have Z := Q.join (.single G r) (g.cross k i (by grind) z hz r hr)
    (by unfold E; grind)
  have un : (Finset.univ : Finset I) = insert i J := by ext; simp [J]
  unfold region
  rw [un, Finset.biUnion_insert]
  have eq : insert (q i) E ∪ J.biUnion (block L q) ∪ {r} =
      block L q i ∪ J.biUnion (block L q) := by
    unfold E block
    ext; grind
  exact eq ▸ Z

include g in
theorem prescribed [Nontrivial I] (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r) :
    Route G (region L q) p r := by
  by_cases h : i = j
  · subst j; exact g.same hp hr ne
  exact g.different hp hr h

include g in
theorem spanning [Nontrivial I] [Fintype V] (all : region L q = Finset.univ)
    (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r) :
    ∃ P : G.Walk p r, P.IsHamiltonian := by
  have h := g.prescribed hp hr ne
  rw [all] at h
  exact h.hamilton
end Groups
end Islands

