import ConflictGroups
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

namespace Deck
variable (m : Deck (adjBool G) a b d c p q r t)
def keep (O : V → Prop) (x : V) := m.Z x = .U ∨ (Switch (m.Z x) ∧ ¬ O x)
def leftSide (O : V → Prop) (x : V) :=
  m.lhs x ∨ m.Z x = .A ∨ m.Z x = .A0 ∨ m.Z x = .S ∨ m.keep O x
def rightSide (O : V → Prop) (x : V) :=
  m.rhs x ∨ m.Z x = .D ∨ m.Z x = .M ∨ SideB (m.Z x) ∨ m.Z x = .B0 ∨ O x

variable (O : V → Prop)

theorem smallKeep : Bound2 G (m.keep O) := by
  apply byStar m.g m.i.2.2
  intro i h
  have e : m.Z i ≠ .R := by unfold keep Switch at h;grind
  refine ⟨?_,fun z => e ((m.qq _).mp (z.symm ▸ m.i.1)),?_⟩
  · rcases h with u|⟨u|u,_⟩
    · exact m.Up (m.byTag u)
    · exact m.Flp (m.byTag u)
    · exact m.Frp (m.byTag u)
  · rcases h with u|⟨u|u,_⟩
    · exact m.Uq (m.byTag u)
    · exact m.Flq (m.byTag u)
    · exact m.Frq (m.byTag u)

theorem clAS : CliqueSet G (fun i => m.Z i = .A ∨ m.Z i = .S) := by
  intro i j h k n
  apply (adjBool_eq_true G _ _).mp
  rcases h with h|h <;> rcases k with k|k
  · exact m.edgeAA (m.byTag h) (m.byTag k) n
  · exact m.edgeAS (m.byTag h) (m.byTag k) n
  · exact m.g.flip (m.edgeAS (m.byTag k) (m.byTag h) n.symm)
  · exact m.edgeSS (m.byTag h) (m.byTag k) n

theorem topLink (h : m.Z x = .A ∨ m.Z x = .S) (k : m.keep O y) : G.Adj x y := by
  have n : y ≠ x := by unfold keep Switch at k;grind
  apply SimpleGraph.Adj.symm
  apply (adjBool_eq_true G _ _).mp
  rcases k with i|⟨i|i,_⟩ <;> rcases h with j|j
  · exact m.edgeUA (m.byTag i) (m.byTag j) n
  · exact m.edgeUS (m.byTag i) (m.byTag j) n
  · exact m.edgeFlA (m.byTag i) (m.byTag j) n
  · exact m.edgeFlS (m.byTag i) (m.byTag j) n
  · exact m.edgeFrA (m.byTag i) (m.byTag j) n
  · exact m.edgeFrS (m.byTag i) (m.byTag j) n

theorem leftRoom (off : ¬ m.mixed) :
    ∃ s, m.Z s = .S ∧ Room G (fun x => m.lhs x ∨ m.Z x = .S) (fun x => m.Z x = .S) s := by
  have quiet (i) (h : m.lhs i) : Quiet (adjBool G) a b d i := by
    obtain ⟨_,e,_⟩ := h; exact e.1
  have hit {x y} (i : m.Z x = .S) (j : m.Z y = .S) (n : x ≠ y) : G.Adj x y :=
    m.clAS x y (.inr i) (.inr j) n
  refine buildRoom m.toDocks m.lhs _ q m.here quiet ?_ ?_ ?_ ?_
  · intro x k
    obtain ⟨i,e⟩ := (m.port (m.byTag k)).mpr rfl
    exact ⟨i,⟨x,e,k⟩,e⟩
  · intro i k
    exact tripleOfPure m.toDocks _ (quiet _ k) (fun _ e => (m.leftIff off e).mp k)
  · exact fun _ _ _ h k _ n _ _ => .inl (hit h k n)
  · intro x y i j h k e f n
    exact hit h k (fun eq => n (m.distinct (eq ▸ e) f))

theorem leftPath : ∃ x, Run G (m.leftSide O) x c := by
  obtain ⟨ha,_,_,hc,hp,_,hq,_⟩ := m.marks
  have ck : m.keep O c := .inl hc
  have lr (i) (l : m.lhs i) : m.Z i = .R := by
    obtain ⟨_,e,_⟩ := l; exact (m.qq _).mp e.1
  by_cases mix : m.mixed
  · have room := cliqueRoom m.clAS (.inr hp) (.inl ha) (by grind : p ≠ a)
    have W := room.add (m.smallKeep O) ck (fun _ _ h k => m.topLink O h k)
      (by unfold keep Switch;grind)
    have L := (Run.singleton G q).join W.rev ((adjBool_eq_true G _ _).mp m.i.2.2).symm
      (by unfold keep Switch;grind)
    refine ⟨q,L.change ?_⟩
    intro i
    have same : m.lhs i ↔ i = q := ⟨m.leftQ mix,fun l => l.symm ▸ m.here⟩
    have na := m.noA0 (x:=i) mix
    unfold leftSide
    tauto
  obtain ⟨s,hs,room⟩ := m.leftRoom mix
  have W := room.add (m.smallKeep O) ck (fun _ _ h k => m.topLink O (.inr h) k)
    (by intro i h k; have := lr i; unfold keep Switch at k;grind)
  have cl : CliqueSet G (fun x => m.Z x = .A) := fun _ _ i j =>
    m.clAS _ _ (.inl i) (.inl j)
  obtain ⟨z,F⟩ := Run.clique cl ha
  have e := m.clAS _ _ (.inl F.last) (.inr hs) (by have := F.last;grind)
  have L := F.join W.rev e (by intro i h k;have := lr i; unfold keep Switch at k;grind)
  have first : CliqueSet G (fun x => m.Z x = .A0) :=
    fun _ _ i j n => (adjBool_eq_true G _ _).mp (m.edgeA0A0 (m.byTag i) (m.byTag j) n)
  obtain ⟨y,Q⟩ := L.prepend first (fun _ h => (adjBool_eq_true G _ _).mp (m.A0a (m.byTag h)))
    (by intro i h k;have := lr i; unfold keep Switch at k;grind)
  exact ⟨y,Q.change (by intro i;unfold leftSide;tauto)⟩

#print axioms leftPath
end Deck
end Wow199.Last
