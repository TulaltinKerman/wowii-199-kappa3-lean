import Islands.Route

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {L : Finset V} {p t q : V}

/-- Every three distinct entrances in L span an edge. -/
def AlphaTwo (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Two nonempty disjoint paths cover L, with p an endpoint.
When the new vertex sees neither free end, join the old paths and start afresh. -/
theorem twoPaths (α2 : AlphaTwo G L) (hp : p ∈ L) (ht : t ∈ L) (ne : p ≠ t) :
    ∃ (A B : Finset V) (a b c : V), Route G A p a ∧ Route G B b c ∧
      (∀ x ∈ A, x ∉ B) ∧ A ∪ B = L := by
  suffices aux : ∀ E : Finset V, E ⊆ L → p ∉ E → t ∉ E →
      ∃ (A B : Finset V) (a b c : V), Route G A p a ∧ Route G B b c ∧
        (∀ x ∈ A, x ∉ B) ∧ A ∪ B = insert p (insert t E) by
    have h : insert p (insert t ((L.erase p).erase t)) = L := by ext; grind
    simpa only [h] using aux ((L.erase p).erase t) (by grind) (by simp) (by simp)
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨{p},{t},p,t,t,.single G p,.single G t,by grind,by ext; grind⟩
  | @insert z E hz ih =>
    intro hsub hzp hzt
    obtain ⟨A,B,a,b,c,P,Q,sep,cov⟩ := ih (by grind) (by grind) (by grind)
    clear ih
    have cv (x : V) : x ∈ A ∨ x ∈ B ↔ x = p ∨ x = t ∨ x ∈ E := by
      rw [← Finset.mem_union, cov]; simp
    have ha := P.finish
    have hc := Q.finish
    have hzL : z ∈ L := hsub (by simp)
    have hA : z ∉ A := by grind
    have hB : z ∉ B := by grind
    rcases α2 a (by grind) c (by grind) z hzL (by grind) (by grind) (by grind) with e|e|e
    · exact ⟨A ∪ B,{z},b,z,z,P.join Q.rev e sep,.single G z,by grind,by ext; grind⟩
    · exact ⟨A ∪ {z},B,z,b,c,P.join (.single G z) e (by grind),Q,by grind,by ext; grind⟩
    · exact ⟨A,B ∪ {z},a,b,z,P,Q.join (.single G z) e (by grind),by grind,by ext; grind⟩

/-- Traverse one island and all of its entrances, starting at any chosen entrance. -/
theorem oneIsland (α2 : AlphaTwo G L) (hq : q ∉ L) (spoke : ∀ x ∈ L, G.Adj x q)
    (hp : p ∈ L) (ht : t ∈ L) (ne : p ≠ t) :
    ∃ r ∈ L, Route G (insert q L) p r := by
  obtain ⟨A,B,a,b,c,P,Q,sep,cov⟩ := twoPaths α2 hp ht ne
  have cv (x : V) : x ∈ A ∨ x ∈ B ↔ x ∈ L := by rw [← Finset.mem_union, cov]
  have ha := P.finish
  have hb := Q.start
  have hc := Q.finish
  have M := P.join (.single G q) (spoke a (by grind)) (by grind)
  have N := M.join Q (spoke b (by grind)).symm (by grind)
  have eq : A ∪ {q} ∪ B = insert q L := by ext; grind
  exact ⟨c, by grind, eq ▸ N⟩
end Islands

