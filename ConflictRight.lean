import ConflictLeft
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

namespace Deck
variable (m : Deck (adjBool G) a b d c p q r t)

theorem combine (O : V → Prop) (reserve : ∀ i, O i → Switch (m.Z i))
    (R : Run G (m.rightSide O) x y) (cx : G.Adj c x) : Traceable G := by
  obtain ⟨v,L⟩ := m.leftPath O
  have sep : ∀ i, m.leftSide O i → m.rightSide O i → False := by
    intro i h k
    have l : m.lhs i → m.Z i = .R := by
      rintro ⟨_,e,_⟩; exact (m.qq _).mp e.1
    have f := reserve i
    unfold leftSide keep Switch at h
    unfold rightSide SideB rhs at k
    unfold Switch at f
    grind
  apply (L.join R cx sep).trace
  intro i
  unfold leftSide keep Switch rightSide SideB rhs
  cases m.Z i <;> simp <;> tauto

def lower (x : V) := m.Z x = .M ∨ SideB (m.Z x)

theorem lowerEdge (i : m.lower x) (j : m.Z y = .D) : G.Adj x y := by
  apply (adjBool_eq_true G _ _).mp
  rcases i with i|i
  · exact m.edgeMD (m.byTag i) (m.byTag j) (by grind)
  · exact m.Bcontact (m.tag x) i (m.byTag j)

theorem lowerSmall : Bound2 G m.lower := by
  apply byStar m.g m.j.2.2
  intro i h
  obtain ⟨_,_,_,_,_,hr,_,ht⟩ := m.marks
  refine ⟨(adjBool_eq_true G _ _).mpr (m.lowerEdge h hr),?_,?_⟩
  · unfold lower SideB at h;grind
  · rcases h with k|k
    · exact m.Mt (m.byTag k)
    apply Bool.eq_false_iff.mpr
    intro it
    have n : ¬ Quiet (adjBool G) a b d i := fun v => by
      have := (m.qq i).mp v
      unfold SideB at k;grind
    have w := (m.pp i).mp ⟨t,m.g.offGate m.j.1 n it⟩
    unfold SideB at k
    unfold Switch at w
    grind

theorem dSmall : Bound2 G (fun x => m.Z x = .D) := by
  apply byStar m.g m.f.ca
  intro i k
  obtain ⟨u,e,_⟩ := m.bdEntry (m.byTag k)
  exact ⟨m.pos _ _ e,fun n => Bool.eq_false_iff.mp e.1.1.2 (n ▸ e.2.2),m.Da (m.byTag k)⟩

theorem rightRoom (big : TripleIn (adjBool G) a b d (fun x => m.Z x = .D) t) :
    ∃ s, m.Z s = .D ∧ Room G (fun x => m.rhs x ∨ m.Z x = .D) (fun x => m.Z x = .D) s := by
  have quiet (i) (k : m.rhs i) : Quiet (adjBool G) a b d i := (m.qq _).mpr k.1
  refine buildRoom m.toDocks m.rhs _ t m.there quiet ?_ ?_ m.dSmall ?_
  · intro i h
    obtain ⟨u,e,_⟩ := m.bdEntry (m.byTag h)
    exact ⟨u,m.notLeft e h,e⟩
  · intro i k
    by_cases n : i = t
    · exact n.symm ▸ big
    exact tripleOfPure m.toDocks _ (quiet i k) (fun _ e => m.rightSize k (.inl n) e)
  · intro i j u v h k e f n
    apply (adjBool_eq_true G _ _).mp
    cases l : adjBool G i j
    · exact ((m.pair e f n).antiCommon l (by simp : b ∈ [a,b,d])
        (m.Db (m.byTag h)) (m.Db (m.byTag k)) ((m.pos _ _ e).trans (m.pos _ _ f).symm)).elim
    · rfl

theorem bigPath (big : TripleIn (adjBool G) a b d (fun x => m.Z x = .D) t) :
    Traceable G := by
  obtain ⟨s,hs,room⟩ := m.rightRoom big
  have hb : m.lower b := .inr (.inl (m.atb (m.tag b) rfl))
  have W := room.add m.lowerSmall hb (fun _ _ i j => (m.lowerEdge j i).symm)
    (by unfold lower SideB rhs;grind)
  have cl : CliqueSet G (fun x => m.Z x = .B0) :=
    fun _ _ i j n => (adjBool_eq_true G _ _).mp (m.edgeB0B0 (m.byTag i) (m.byTag j) n)
  obtain ⟨y,F⟩ := W.prepend cl (fun _ h => (adjBool_eq_true G _ _).mp (m.B0b (m.byTag h)))
    (by unfold lower SideB rhs;grind)
  obtain ⟨u,e,_⟩ := m.bdEntry (m.byTag hs)
  have cs := ((adjBool_eq_true G _ _).mp (m.pos _ _ e)).symm
  refine m.combine (y:=y) (fun _ => False) (fun _ h => h.elim) ?_ cs
  exact F.rev.change (by intro v; unfold lower rightSide;tauto)

#print axioms combine
#print axioms bigPath
end Deck
end Wow199.Last
